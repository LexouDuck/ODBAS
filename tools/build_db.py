#!/usr/bin/env python3
"""Builds the SQLite database from data/, proofs/ and the results of tools/check.py.

	tools/build_db.py public/odbas.db

Also writes TODO.md: the claims that contradict a proof or each other, and what needs confirming.
The same input always gives the same file, byte for byte.
"""
from __future__ import annotations

import json
import re
import sqlite3
import subprocess
import sys
from collections import Counter, defaultdict
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path

from catalogue import KINDS, PARTIAL, ROOT, Catalogue, DataError, load, makes_sense, parse_literal, part, part_of, pascal, read_toml, see_also, snake, variables

BUILD = ROOT / "build"
LANGUAGES = ("lean", "rocq", "agda")
Fact = tuple[str, str]  # (algebra, property)
SIGN = {True: "holds", False: "fails"}


# ------------------------------------------------------------------ deduction

@dataclass
class RuleRow:
	id: int
	kind: str
	origin: str
	text: str
	clauses: list[list[tuple[str, bool]]]  # each: at least one of these literals is true
	properties: list[tuple[str, str]]      # (property key, role)
	proof: dict | None = None


def all_rules(catalogue: Catalogue, proved: dict[str, dict]) -> list[RuleRow]:
	rows: list[RuleRow] = []

	def key(kind: str, prop: str) -> str:
		target, _, slug = part(kind, prop)
		return f"{target}/{slug}"

	for full, entry in catalogue.properties.items():
		kind, prop = full.split("/")
		for field, sign, value in (("all_of", " ∧ ", True), ("any_of", " ∨ ", False)):
			if field not in entry:
				continue
			parts = [parse_literal(x) for x in entry[field]]
			# all_of: p ⇒ each part, and all the parts ⇒ p. any_of is the same, negated.
			clauses = [[(prop, not value), (part, truth is value)] for part, truth in parts]
			clauses.append([(prop, value)] + [(part, truth is not value) for part, truth in parts])
			text = f"{prop} = " + (sign.join(entry[field]).replace("!", "¬") or "always")
			roles = [(full, "conclusion")] + [(key(kind, part), "premise") for part, _ in parts]
			rows.append(RuleRow(len(rows) + 1, kind, "definition", text, clauses, roles))
	for kind, rules in catalogue.rules.items():
		for rule in rules:
			clause = [(p, not v) for p, v in rule.premises] + [rule.conclusion]
			roles = [(key(kind, p), "premise") for p, _ in rule.premises] + [(key(kind, rule.conclusion[0]), "conclusion")]
			rows.append(RuleRow(len(rows) + 1, kind, "theorem", rule.text, [clause], roles, proved.get(f"rules.{snake(kind)}.{rule.id}")))
	return rows


class Deduction:
	def __init__(self, catalogue: Catalogue, rules: list[RuleRow]):
		self.truth: dict[Fact, bool] = {}
		self.why: dict[Fact, tuple[RuleRow, list[Fact]]] = {}
		self.clauses: list[tuple[RuleRow, str, list[tuple[Fact, bool]]]] = []
		self.using: dict[Fact, list[int]] = defaultdict(list)
		self.families = {key for key in catalogue.algebras if catalogue.parameters(key)}
		by_kind = defaultdict(list)
		for rule in rules:
			by_kind[rule.kind].append(rule)
		# the functions and binary operations of each algebra
		self.operations = {key: [f"{o.split('/')[0]}/{entry['structure']}/{o.split('/')[1]}" for o in entry["operations"]
			if not o.startswith("endorelation/")] for key, entry in catalogue.algebras.items()}
		for algebra, entry in catalogue.algebras.items():
			def about(prop: str) -> Fact:
				kind, positions, slug = part(entry["kind"], prop)
				return (part_of(entry, kind, positions) if positions else algebra), slug
			for rule in by_kind[entry["kind"]]:
				for clause in rule.clauses:
					literals = [(about(p), v) for p, v in clause]
					if not all(makes_sense(catalogue, *fact) for fact, _ in literals):
						continue
					for fact, _ in literals:
						self.using[fact].append(len(self.clauses))
					self.clauses.append((rule, algebra, literals))

	def applies(self, rule: RuleRow, algebra: str) -> bool:
		"""The theorems are about total operations, so they say nothing of partial ones."""
		return rule.origin == "definition" or all(self.truth.get((o, "closed")) for o in self.operations[algebra])

	def follows(self, algebra: str, premises: list[Fact], conclusion: bool) -> bool:
		"""About 𝔽ₚ, "holds" means for every p but "fails" only means for some p. So nothing
		follows from two failures, which may be about different p, and only a failure from one."""
		if algebra not in self.families:
			return True
		failures = sum(not self.truth[fact] for fact in premises)
		return failures == 0 or (failures == 1 and not conclusion)

	def learn(self, facts: dict[Fact, bool]) -> list[tuple[RuleRow, str, list[Fact]]]:
		"""Adds facts and all that follows. Returns the rules they break."""
		broken = {}
		self.truth.update(facts)
		# breadth first, so that every derivation is a shortest one
		pending = list(range(len(self.clauses)))
		while pending:
			learned: dict[Fact, bool] = {}
			for index in pending:
				rule, algebra, literals = self.clauses[index]
				open_literals = []
				for fact, value in literals:
					known = self.truth.get(fact)
					if known is value:
						break
					if known is None:
						open_literals.append((fact, value))
				else:
					if len(open_literals) > 1 or not self.applies(rule, algebra):
						continue
					others = [f for f, _ in literals if not open_literals or f != open_literals[0][0]]
					if not open_literals:
						if self.follows(algebra, others, False):
							broken.setdefault((rule.id, algebra), (rule, algebra, others))
					elif open_literals[0][0] not in learned:
						fact, value = open_literals[0]
						if not self.follows(algebra, others, value):
							continue
						learned[fact] = value
						self.why[fact] = (rule, others)
			self.truth.update(learned)
			pending = sorted({i for fact in learned for i in self.using[fact]}
				| (set(range(len(self.clauses))) if any(p == "closed" for _, p in learned) else set()))
		return list(broken.values())


# ------------------------------------------------------------------ inputs

def git(*arguments: str) -> str:
	done = subprocess.run(["git", "-c", "core.quotePath=false", *arguments], cwd=ROOT, capture_output=True, text=True)
	return done.stdout if done.returncode == 0 else ""


def commit_dates() -> dict[str, tuple[str, str]]:
	"""path -> when the file was written and last changed. Empty without the full history."""
	if git("rev-parse", "--is-shallow-repository").strip() != "false":
		return {}
	dates: dict[str, tuple[str, str]] = {}
	now: dict[str, str] = {}  # the name that a file had then -> the one it has now
	date = ""
	for line in git("log", "--format=@%as", "--name-status", "-M").split("\n"):
		status, *names = line.split("\t")
		if line.startswith("@"):
			date = line[1:]
		elif names and status != "D":
			path = now.pop(names[-1], names[-1])
			if status.startswith("R"):
				now[names[0]] = path
			if status != "R100":  # moving a file does not change it
				dates[path] = (date, dates.get(path, (date, date))[1])
	return dates


def line_dates(path: str) -> list[str]:
	"""When each line of a file was last changed; empty for a line that is not committed."""
	dates, date, committed = [], "", True
	for line in git("blame", "--line-porcelain", "--", path).split("\n"):
		if line.startswith("author-mail "):
			committed = line != "author-mail <not.committed.yet>"
		elif line.startswith("author-time "):
			date = datetime.fromtimestamp(int(line.split()[1]), timezone.utc).date().isoformat() if committed else ""
		elif line.startswith("\t"):
			dates.append(date)
	return dates


def read_checked() -> tuple[list[dict], dict[str, dict]]:
	proofs, rules = [], {}
	for path in sorted((BUILD / "proofs").glob("*.json")):
		result = json.loads(path.read_text(encoding="utf-8"))
		for proof in result["proofs"]:
			proofs.append(proof | {"language": path.stem, "state": "checked" if proof["trusted"] else "incomplete"})
		rules |= {rule["name"]: rule for rule in result["rules"]}
	return proofs, rules


def read_definitions() -> list[tuple[str, str, list[dict]]]:
	"""(language, algebra, what its operations are), as tools/check.py found them."""
	return [(path.stem, algebra, found) for path in sorted((BUILD / "proofs").glob("*.json"))
		for algebra, found in json.loads(path.read_text(encoding="utf-8")).get("definitions", {}).items()]


def read_written(catalogue: Catalogue) -> list[dict]:
	"""proofs/math: one file per algebra, one section "## property: holds" per proof."""
	proofs, keys = [], {snake(key): key for key in catalogue.algebras}
	top = ROOT / "proofs" / "math"
	for path in sorted(top.rglob("*.md")):
		where = path.relative_to(ROOT).as_posix()
		key = keys.get(path.relative_to(top).with_suffix("").as_posix())
		if key is None:
			raise DataError(f"{where}: no algebra has that name")
		lines = path.read_text(encoding="utf-8").rstrip().split("\n")
		starts = [i for i, line in enumerate(lines) if line.startswith("## ")] + [len(lines)]
		for start, end in zip(starts, starts[1:]):
			head = re.fullmatch(r"## ([a-z0-9-]+): (holds|fails)", lines[start])
			if not head or f"{key.split('/')[0]}/{head[1]}" not in catalogue.properties:
				raise DataError(f"{where}:{start + 1}: expected “## property: holds” or “fails”, found {lines[start]!r}")
			proofs.append({"algebra": key, "property": head[1], "verdict": head[2], "language": "math", "state": "written", "path": where,
				"line": start + 1, "end_line": end, "source": "\n".join(l for l in lines[start + 1:end] if l != "```").strip()})
	return proofs


def formal_definitions(catalogue: Catalogue) -> list[tuple[str, str, str, str, bool]]:
	"""(property, language, source, path, partial), cut out of the shared definition files.
	`partial` tells the ones for operations that are not defined everywhere."""
	patterns = {
		"lean": (r"((?:/--(?:(?!-/).)*-/\n)?^abbrev {name}\b.*?)(?=\n\n|\nabbrev|\n/--|\Z)", "proofs/lean/Odbas/{kind}.lean"),
		"rocq": (r"(^Definition {name}\b.*?\.)$", "proofs/rocq/{kind}.v"),
		"agda": (r"^  ({name} : .*?)(?=\n\n|\Z)", "proofs/agda/{kind}.agda")}
	found = []
	for key in catalogue.properties:
		kind, prop = key.split("/")
		names = [(language, pascal(kind), False) for language in patterns]
		if kind == "unary":
			names.append(("lean", "Analysis", False))
		if pascal(kind) in PARTIAL:
			names.append(("lean", PARTIAL[pascal(kind)], True))
		for language, name, partial in names:
			pattern, path = patterns[language]
			path = path.format(kind=name)
			file = ROOT / path
			if file.exists():
				match = re.search(pattern.format(name=pascal(prop)), file.read_text(encoding="utf-8"), re.M | re.S)
				if match:
					source = re.sub(r"^  ", "", match[1], flags=re.M) if language == "agda" else match[1]
					found.append((key, language, source, path, partial))
	return found


# ------------------------------------------------------------------ the database

def build(target: Path) -> None:
	catalogue = load()
	checked, proved_rules = read_checked()
	written = read_written(catalogue)
	rules = all_rules(catalogue, proved_rules)

	# 1. What the provers accepted, and what follows from it.
	facts: dict[Fact, bool] = {}
	for proof in checked:
		if proof["state"] != "checked":
			continue
		fact, value = (proof["algebra"], proof["property"]), proof["verdict"] == "holds"
		if facts.setdefault(fact, value) is not value:
			raise DataError(f"{fact[0]}: {fact[1]} is both proved and refuted (see {proof['path']})")
	deduction = Deduction(catalogue, rules)
	broken = deduction.learn(facts)
	if broken:
		rule, algebra, _ = broken[0]
		raise DataError(f"{algebra}: the proofs contradict the rule {rule.text!r}. Do all languages define the properties alike?")
	certain = dict(deduction.truth)

	# 2. The claims that do not contradict it, and what follows from those.
	conflicts = []
	claims = {(c.algebra, c.property): c for c in catalogue.claims}
	accepted: dict[Fact, bool] = {}
	for fact, claim in claims.items():
		if claim.status not in ("holds", "fails", "partial"):
			continue
		value = claim.status == "holds"
		if fact not in certain:
			accepted[fact] = value
		elif certain[fact] is not value:
			how = "a checked proof" if fact in facts else f"the rule “{deduction.why[fact][0].text}”, from checked proofs"
			conflicts.append((fact, "disproved", claim, None, f"It {SIGN[certain[fact]]}, by {how}."))
	for rule, algebra, involved in deduction.learn(accepted):
		names = ", ".join(f"{p} {SIGN[deduction.truth[(a, p)]]}" + (f" on {a}" if a != algebra else "") for a, p in involved)
		fact = next((f for f in involved if f in accepted and f in claims), involved[0])
		conflicts.append((fact, "inconsistent", claims.get(fact), rule, f"These cannot all be true: {names}."))

	assertions = {}
	for fact, value in deduction.truth.items():
		evidence = "proved" if fact in facts else "derived" if fact in certain else "claimed" if fact in accepted else "inferred"
		claim = claims.get(fact)
		agrees = claim is not None and claim.status in ("holds", "fails", "partial") and (claim.status == "holds") is value
		status = "partial" if agrees and claim.status == "partial" else SIGN[value]
		assertions[fact] = (status, evidence, claim.detail if agrees else None)
	for fact, claim in claims.items():
		if fact not in assertions:
			assertions[fact] = (claim.status, "claimed", claim.detail)
	for algebra, entry in catalogue.algebras.items():
		for key in catalogue.properties:
			kind, prop = key.split("/")
			if kind == entry["kind"] and not makes_sense(catalogue, algebra, prop):
				assertions[(algebra, prop)] = ("not-applicable", "claimed", None)

	target.parent.mkdir(parents=True, exist_ok=True)
	target.unlink(missing_ok=True)
	db = sqlite3.connect(target)
	db.executescript((ROOT / "tools" / "schema.sql").read_text(encoding="utf-8"))
	insert = lambda table, row: db.execute(
		f"INSERT INTO {table} ({', '.join(row)}) VALUES ({', '.join('?' * len(row))})", [v if v != "" else None for v in row.values()])
	common = lambda entry, *names: {name: entry.get(name) for name in names}

	structure_id, operation_id, property_id, algebra_id = {}, {}, {}, {}
	def aliases(column: str, number: int, entry: dict) -> None:
		for field, kind in (("aliases", "name"), ("notations", "notation"), ("parameters", "parameter")):
			for value in entry.get(field, []):
				insert("alias", {column: number, "type": kind, "value": value})
	for number, (slug, entry) in enumerate(catalogue.structures.items(), 1):
		structure_id[slug] = number
		insert("structure", {"id": number, "slug": slug, "kind": entry.get("kind", "set"),
			"elements": " ".join(entry.get("elements", [])),
			**common(entry, "symbol", "name", "description", "cardinality", "cardinality_class", "wikipedia", "mathworld")})
		aliases("structure_id", number, entry)
	for number, (key, entry) in enumerate(catalogue.operations.items(), 1):
		operation_id[key] = number
		kind, slug = key.split("/")
		insert("operation", {"id": number, "kind": kind, "slug": slug,
			**common(entry, "symbol", "name", "description", "wikipedia", "mathworld")})
		aliases("operation_id", number, entry)
	for number, (key, entry) in enumerate(catalogue.properties.items(), 1):
		property_id[key] = number
		kind, slug = key.split("/")
		insert("property", {"id": number, "kind": kind, "slug": slug, "composite": int("all_of" in entry or "any_of" in entry),
			"variables": variables(entry), "context": ", ".join(f"{name} is {meaning}" for name, meaning in entry.get("where", {}).items()),
			"requires": " & ".join(entry.get("requires", [])),
			**common(entry, "name", "description", "definition", "wikipedia", "mathworld", "note")})
		aliases("property_id", number, entry)
	links = see_also(catalogue, read_toml("see_also.toml"))
	for kind, name, numbers in (("structure", "structures", structure_id), ("operation", "operations", operation_id), ("property", "properties", property_id)):
		for key, others in links[name].items():
			for position, other in enumerate(others, 1):
				insert("see_also", {"type": kind, "id": numbers[key], "position": position, "other_id": numbers[other]})
	order = {kind: i for i, kind in enumerate(KINDS)}
	ranked = sorted(catalogue.algebras, key=lambda k: (order[k.split("/")[0]], structure_id[k.split("/")[1]]))
	for number, key in enumerate(ranked, 1):
		entry = catalogue.algebras[key]
		algebra_id[key] = number
		signs = [catalogue.operations[o]["symbol"] for o in entry["operations"]]
		insert("algebra", {"id": number, "slug": key, "kind": entry["kind"], "structure_id": structure_id[entry["structure"]],
			"symbol": f"({', '.join([catalogue.structures[entry['structure']]['symbol'], *signs])})", "cayley_table": "\n".join(entry.get("cayley_table", [])),
			"parameters": ", ".join(catalogue.parameters(key)),
			**common(entry, "truth_table", "note")})
		for position, operation in enumerate(entry["operations"], 1):
			insert("algebra_operation", {"algebra_id": number, "position": position, "operation_id": operation_id[operation]})
		for language in LANGUAGES:
			if language in entry:
				insert("algebra_expression", {"algebra_id": number, "language": language, "expression": entry[language]})
	definition_id: dict[tuple, int] = {}
	for language, algebra, found in read_definitions():
		for position, definition in enumerate(found, 1) if algebra in algebra_id else ():
			same = (language, definition["name"], definition["source"])
			if same not in definition_id:
				definition_id[same] = len(definition_id) + 1
				insert("definition", {"id": definition_id[same], "language": language,
					**common(definition, "name", "source", "library", "path", "line", "end_line")})
			insert("algebra_definition", {"algebra_id": algebra_id[algebra], "position": 100 * LANGUAGES.index(language) + position,
				"definition_id": definition_id[same], "used": int(definition["used"])})
	for key, language, source, path, partial in formal_definitions(catalogue):
		insert("property_definition", {"property_id": property_id[key], "language": language, "source": source, "path": path, "partial": int(partial)})
	for rule in rules:
		proof = rule.proof or {}
		insert("rule", {"id": rule.id, "kind": rule.kind, "origin": rule.origin, "text": rule.text, **common(proof, "path", "line", "source")})
		for key, role in dict.fromkeys(rule.properties):
			insert("rule_property", {"property_id": property_id[key], "rule_id": rule.id, "role": role})

	ids = lambda fact: (algebra_id[fact[0]], property_id[f"{fact[0].split('/')[0]}/{fact[1]}"])
	for fact in sorted(assertions, key=ids):
		status, evidence, detail = assertions[fact]
		a, p = ids(fact)
		insert("assertion", {"algebra_id": a, "property_id": p, "status": status, "evidence": evidence, "detail": detail})
	explained = [f for f in assertions if assertions[f][1] in ("derived", "inferred")]
	for fact in sorted(explained, key=ids):
		rule, premises = deduction.why[fact]
		a, p = ids(fact)
		insert("derivation", {"algebra_id": a, "property_id": p, "rule_id": rule.id})
	for fact in sorted(explained, key=ids):
		a, p = ids(fact)
		for premise in deduction.why[fact][1]:
			b, q = ids(premise)
			insert("derivation_premise", {"algebra_id": a, "property_id": p, "premise_algebra_id": b, "premise_property_id": q})

	dates = commit_dates()
	lines: dict[str, list[str]] = {}
	numbers = {}
	proofs = sorted([*checked, *written], key=lambda p: ids((p["algebra"], p["property"])))
	for number, proof in enumerate(proofs, 1):
		a, p = ids((proof["algebra"], proof["property"]))
		created, updated = dates.get(proof["path"], (None, None))
		if updated and proof.get("line"):
			# other proofs in the same file have dates of their own
			if proof["path"] not in lines:
				lines[proof["path"]] = line_dates(proof["path"])
			updated = max(lines[proof["path"]][proof["line"] - 1:proof["end_line"]], default=None)
		if proof["language"] == "lean" and "name" in proof:
			numbers[proof["name"]] = number
		insert("proof", {"id": number, "algebra_id": a, "property_id": p, "axioms": " ".join(proof.get("axioms", [])),
			"created": created, "updated": updated,
			**common(proof, "language", "state", "verdict", "statement", "path", "line", "end_line")})
		insert("proof_source", {"proof_id": number, "source": proof["source"]})
	for proof in proofs:
		for used in proof.get("uses", []):
			if used in numbers and proof["name"] in numbers:
				insert("proof_use", {"proof_id": numbers[proof["name"]], "uses_id": numbers[used]})

	possible = sum(1 for a in catalogue.algebras for p in catalogue.properties if p.split("/")[0] == a.split("/")[0])
	evidence = Counter(e for _, e, _ in assertions.values())
	counts = {"structures": len(structure_id), "operations": len(operation_id), "properties": len(property_id), "algebras": len(algebra_id),
		"assertions": len(assertions), "questions": possible,
		**{name: evidence[name] for name in ("proved", "derived", "claimed", "inferred")}}
	for key, value in {"commit": git("rev-parse", "HEAD").strip(), **counts}.items():
		db.execute("INSERT INTO meta VALUES (?, ?)", (key, str(value)))
	db.commit()
	db.execute("ANALYZE")
	db.commit()
	db.execute("VACUUM")
	if db.execute("PRAGMA foreign_key_check").fetchall():
		raise DataError("the database has dangling references")
	db.close()

	print(f"{target}: {target.stat().st_size / 1e6:.1f} MB")
	print(", ".join(f"{value} {name}" for name, value in counts.items()))
	missing = {"lean", "rocq", "agda"} - {p["language"] for p in checked}
	if missing:
		# without them, fewer claims are known to be wrong
		print(f"warning: no checked {', '.join(sorted(missing))} proofs; run `make proofs` first. TODO.md is left as it was.", file=sys.stderr)
	else:
		conflicts.sort(key=lambda c: (c[1], ids(c[0])))
		(ROOT / "TODO.md").write_text(todo_list(catalogue, conflicts), encoding="utf-8")
	print(f"{len(conflicts)} cells to correct" + (": see TODO.md" if conflicts and not missing else ""))


def todo_list(catalogue: Catalogue, conflicts: list) -> str:
	lines = ["# To do", "", "What is wrong or doubtful in the data. This file is written by `make db`: do not edit it, but what it is about.", ""]

	def table(title: str, about: str, head: list[str], rows: list[list[str]]) -> None:
		if rows:
			escape = lambda text: text.replace("|", "\\|").replace("\n", " ")
			lines.extend([f"## {title}", "", about, "", f"| {' | '.join(head)} |", "|---" * len(head) + "|",
				*(f"| {' | '.join(map(escape, row))} |" for row in rows), ""])

	for title, kind in (("Contradicted by a proof", "disproved"), ("Contradicting each other", "inconsistent")):
		table(title, "Cells of `data/tables/` that cannot be right.", ["Algebra", "Property", "Cell", "Why"],
			[[algebra, prop, claim.raw if claim else "", explanation + (f" ({rule.text})" if rule else "")]
				for (algebra, prop), found, claim, rule, explanation in conflicts if found == kind])
	for file, entries in (("structures", catalogue.structures), ("operations", catalogue.operations), ("properties", catalogue.properties)):
		table(f"To confirm: {file}", f"The `todo` fields of `data/{file}.toml`.", ["Entry", "", "Question"],
			[[f"`{key}`", entry.get("symbol", entry["name"]), entry["todo"]] for key, entry in entries.items() if "todo" in entry])
	return "\n".join(lines)


if __name__ == "__main__":
	try:
		build(Path(sys.argv[1] if len(sys.argv) > 1 else ROOT / "public" / "odbas.db").resolve())
	except DataError as error:
		sys.exit(f"error: {error}")
