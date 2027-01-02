#!/usr/bin/env python3
"""Builds the SQLite database from data/, proofs/ and the results of tools/check.py.

	tools/build_db.py public/odbas.db

Also writes build/facts.db.gz, the same without the proofs, and TODO.md: what needs confirming.
The same input always gives the same file, byte for byte.
"""
from __future__ import annotations

import gzip
import json
import re
import shutil
import sqlite3
import subprocess
import sys
from collections import Counter, defaultdict
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path

import definitions
import similar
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
	slug: str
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
			rows.append(RuleRow(len(rows) + 1, kind, "definition", prop, text, clauses, roles))
	for kind, rules in catalogue.rules.items():
		for rule in rules:
			clause = [(p, not v) for p, v in rule.premises] + [rule.conclusion]
			roles = [(key(kind, p), "premise") for p, _ in rule.premises] + [(key(kind, rule.conclusion[0]), "conclusion")]
			rows.append(RuleRow(len(rows) + 1, kind, "theorem", rule.id.replace("_", "-"), rule.text, [clause], roles, proved.get(f"rules.{snake(kind)}.{rule.id}")))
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


def read_elements() -> dict[Fact, str | None]:
	"""What the only element is, that a property is about: see tools/elements.py. None, if it is not seen."""
	path = BUILD / "proofs" / "lean.json"
	found = json.loads(path.read_text(encoding="utf-8")).get("elements", []) if path.exists() else []
	return {(x["algebra"], x["property"]): x["element"] for x in found}


def both_elements(definition: str, details: list[str | None], commutative: bool) -> str | None:
	"""For (∃!(x ∈ S), x ○ a = b) ∧ (∃!(y ∈ S), a ○ y = b): x = b · a⁻¹, y = a⁻¹ · b. When ○ is
	commutative, they are the same."""
	names = re.findall(r"∃![(](\w+)", definition)
	if None in details or not names or len(names) != len(details):
		return None
	return details[0] if commutative or len(set(details)) == 1 else ", ".join(f"{name} = {detail}" for name, detail in zip(names, details))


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


NEAR_MISSES = ("except", "not-unique", "where-defined")


def formal_definitions(catalogue: Catalogue) -> list[tuple[str, str, str, str, bool, str]]:
	"""(property, language, source, path, partial, near miss), cut out of the shared definition files.
	`partial` tells the ones for operations that are not defined everywhere, and the last one is about
	what can still be said when the property fails, if it is not empty."""
	patterns = {
		"rocq": (r"(^Definition {name}\b.*?\.)$", "proofs/rocq/{kind}.v"),
		"agda": (r"^  ({name} : .*?)(?=\n\n|\Z)", "proofs/agda/{kind}.agda")}
	lean = definitions.of_properties()
	found = []
	for key in catalogue.properties:
		kind, prop = key.split("/")
		for near_miss in ("", *NEAR_MISSES):
			for name, partial in ((pascal(kind), False), (PARTIAL.get(pascal(kind)), True)):
				source, path = lean.get(".".join(["Odbas", str(name), *([pascal(near_miss)] if near_miss else []), pascal(prop)]), ("", ""))
				if source:
					found.append((key, "lean", source, path, partial, near_miss))
		for language, (pattern, path) in patterns.items():
			path = path.format(kind=pascal(kind))
			match = (ROOT / path).exists() and re.search(pattern.format(name=pascal(prop)), (ROOT / path).read_text(encoding="utf-8"), re.M | re.S)
			if match:
				source = re.sub(r"^  ", "", match[1], flags=re.M) if language == "agda" else match[1]
				found.append((key, language, source, path, False, ""))
	return found


# ------------------------------------------------------------------ between "holds" and "fails"

class Grades:
	"""The status of each fact, once it is known whether it is true. What fails can still hold but
	for one element, or wherever the operation is defined."""

	def __init__(self, catalogue: Catalogue, deduction: Deduction, rules: list[RuleRow], near: dict[Fact, tuple[str, str | None]]):
		self.catalogue, self.truth, self.near = catalogue, deduction.truth, near
		self.definitions = {(rule.kind, rule.text.split(" = ")[0]): rule for rule in rules if rule.origin == "definition"}
		self.families = deduction.families
		self.known: dict[Fact, tuple[str | None, str | None]] = {}
		self.why: dict[Fact, tuple[RuleRow, list[Fact]]] = {}
		for (algebra, prop), (_, detail) in near.items():
			name = f"{algebra} {prop}"
			if self.truth.get((algebra, prop)) is not False:
				raise DataError(f"{name}: there is a proof of a near miss, which also needs one that the property fails")
			structure = catalogue.structures[catalogue.algebras[algebra]["structure"]]
			if (detail or "").startswith("except") and structure.get("cardinality_class") == "finite" and algebra not in self.families:
				raise DataError(f"{name}: on a small set, a single exception is no near miss")

	def everywhere(self, algebra: str) -> bool:
		return self.truth.get((algebra, "closed")) is not False

	def of(self, fact: Fact) -> tuple[str | None, str | None]:
		"""The status, and what is left aside."""
		if fact not in self.known:
			self.known[fact] = self.near.get(fact) or self.deduced(fact)
		return self.known[fact]

	def deduced(self, fact: Fact) -> tuple[str | None, str | None]:
		algebra, prop = fact
		value = self.truth.get(fact)
		if value is None:
			return None, None
		entry = self.catalogue.algebras[algebra]
		definition = self.catalogue.properties[f"{entry['kind']}/{prop}"]
		literals = [parse_literal(x) for x in definition.get("all_of", definition.get("any_of", []))]
		if value and self.everywhere(algebra) or not literals:
			if value:
				return "holds" if self.everywhere(algebra) or definition.get("defined") or "all_of" in definition else "where-defined", None
			return "fails", None
		parts, facts = [], []
		for literal, positive in literals:
			kind, positions, slug = part(entry["kind"], literal)
			facts.append((part_of(entry, kind, positions) if positions else algebra, slug))
			if positive:
				parts.append(self.of(facts[-1]))
			else:
				# of a family, a property may only fail for some n
				parts.append(("holds" if self.truth.get(facts[-1]) is False and algebra not in self.families else "fails", None))
		statuses = {status for status, _ in parts}
		aside = {detail for status, detail in parts if status == "nearly"}
		found = SIGN[value], None
		if "any_of" in definition:
			best = next((p for name in ("holds", "where-defined", "nearly") for p in parts if p[0] == name), found)
			found = best if not value or best[0] != "holds" else found
		elif not statuses & {"fails", None}:
			if aside:
				# the same element must be left aside each time, and "not unique" is no such thing
				found = ("nearly", next(iter(aside))) if len(aside) == 1 and "not unique" not in aside else found
			elif "where-defined" in statuses:
				found = "where-defined", None
		if found[0] != SIGN[value]:
			self.why[fact] = self.definitions[entry["kind"], prop], facts
		return found


# ------------------------------------------------------------------ the database

def build(target: Path) -> None:
	catalogue = load()
	checked, proved_rules = read_checked()
	written = read_written(catalogue)
	rules = all_rules(catalogue, proved_rules)

	# 1. What the provers accepted, and what follows from it.
	facts: dict[Fact, bool] = {}
	near: dict[Fact, tuple[str, str | None]] = {}
	for proof in checked:
		if proof["state"] != "checked":
			continue
		if proof["verdict"] not in SIGN.values():
			near[proof["algebra"], proof["property"]] = proof["verdict"], proof.get("detail")
			continue
		fact, value = (proof["algebra"], proof["property"]), proof["verdict"] == "holds"
		if facts.setdefault(fact, value) is not value:
			raise DataError(f"{fact[0]}: {fact[1]} is both proved and refuted (see {proof['path']})")
	deduction = Deduction(catalogue, rules)
	broken = deduction.learn(facts)
	if broken:
		rule, algebra, _ = broken[0]
		raise DataError(f"{algebra}: the proofs contradict the rule {rule.text!r}. Do all languages define the properties alike?")
	# 2. How true or false that is.
	grades = Grades(catalogue, deduction, rules, near)
	assertions: dict[Fact, tuple] = {}
	found = read_elements()
	wanted = [fact for fact, element in found.items() if not element]
	for fact in deduction.truth:
		status, detail = grades.of(fact)
		if status in ("holds", "where-defined"):
			if found.get(fact) and catalogue.remarks.get(fact) == found[fact]:
				raise DataError(f"data/remarks.toml: {' '.join(fact)}: the proof already says “{found[fact]}”")
			found[fact] = catalogue.remarks.get(fact) or found.get(fact)
		evidence = "proved" if fact in near or fact in facts and fact not in grades.why else "derived"
		assertions[fact] = (status, evidence, detail or catalogue.remarks.get(fact) or found.get(fact))
		if fact in catalogue.remarks and detail:
			raise DataError(f"data/remarks.toml: {' '.join(fact)}: the proof already says “{detail}”")
	for (algebra, prop), (status, evidence, detail) in assertions.items():
		entry = catalogue.properties[f"{algebra.split('/')[0]}/{prop}"]
		if status in ("holds", "where-defined") and not detail and "all_of" in entry and "∃!" in entry.get("definition", ""):
			parts = [found.get((algebra, slug)) for slug in entry["all_of"]]
			assertions[algebra, prop] = status, evidence, both_elements(entry["definition"], parts, deduction.truth.get((algebra, "commutative")) is True)
	for algebra, prop in sorted(fact for fact in wanted if not assertions[fact][2] and fact[0].split("/")[1] != "empty"):
		print(f"{algebra}: what is the only element, for {prop}? It is not seen in the proof: data/remarks.toml can say it")
	# Before `make proofs`, nothing is proved at all, and that is no mistake in the remarks.
	if (BUILD / "proofs" / "lean.json").exists():
		for algebra, prop in sorted(catalogue.remarks.keys() - assertions.keys()):
			raise DataError(f"data/remarks.toml: nothing is proved about {algebra} being {prop}")
	for fact, problem in catalogue.open.items():
		if fact in assertions:
			raise DataError(f"data/open.toml: {' '.join(fact)} is not an open problem: there is a proof")
		assertions[fact] = ("open", None, problem)
	for algebra, entry in catalogue.algebras.items():
		for key in catalogue.properties:
			kind, prop = key.split("/")
			if kind == entry["kind"] and not makes_sense(catalogue, algebra, prop):
				assertions[(algebra, prop)] = ("not-applicable", None, None)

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
			**common(entry, "grouping", "symbol", "name", "description", "cardinality", "cardinality_class", "wikipedia", "mathworld")})
		aliases("structure_id", number, entry)
	for number, (key, entry) in enumerate(catalogue.operations.items(), 1):
		operation_id[key] = number
		kind, slug = key.split("/")
		insert("operation", {"id": number, "kind": kind, "slug": slug,
			**common(entry, "grouping", "symbol", "name", "description", "wikipedia", "mathworld")})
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
	ranked = sorted(catalogue.algebras, key=lambda k: (order[k.split("/")[0]], structure_id[k.split("/")[1]], [operation_id[o] for o in catalogue.algebras[k]["operations"]]))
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
	for key, language, source, path, partial, near_miss in formal_definitions(catalogue):
		db.execute("INSERT INTO property_definition VALUES (?, ?, ?, ?, ?, ?)", (property_id[key], language, source, path, int(partial), near_miss))
	explained = [f for f in assertions if assertions[f][1] == "derived"]
	why = deduction.why | grades.why
	uses = Counter(why[fact][0].id for fact in explained)
	for rule in rules:
		proof = rule.proof or {}
		insert("rule", {"id": rule.id, "kind": rule.kind, "slug": rule.slug, "origin": rule.origin, "text": rule.text, "uses": uses[rule.id], **common(proof, "path", "line", "source")})
		for key, role in dict.fromkeys(rule.properties):
			insert("rule_property", {"property_id": property_id[key], "rule_id": rule.id, "role": role})

	ids = lambda fact: (algebra_id[fact[0]], property_id[f"{fact[0].split('/')[0]}/{fact[1]}"])
	for fact in sorted(assertions, key=ids):
		status, evidence, detail = assertions[fact]
		a, p = ids(fact)
		insert("assertion", {"algebra_id": a, "property_id": p, "status": status, "evidence": evidence, "detail": detail})
	for fact in sorted(explained, key=ids):
		rule, premises = why[fact]
		a, p = ids(fact)
		insert("derivation", {"algebra_id": a, "property_id": p, "rule_id": rule.id})
	for fact in sorted(explained, key=ids):
		a, p = ids(fact)
		for premise in why[fact][1]:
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
	theorems: dict[tuple, int] = {}
	for number, proof in enumerate(proofs, 1):
		for position, theorem in enumerate(proof.get("theorems", []), 1):
			place = (theorem["path"], theorem["name"])
			if place not in theorems:
				theorems[place] = len(theorems) + 1
				insert("theorem", {"id": theorems[place], "language": proof["language"], **common(theorem, "name", "source", "library", "path", "line", "end_line")})
			insert("proof_theorem", {"proof_id": number, "position": position, "theorem_id": theorems[place]})
	for proof in proofs:
		for used in proof.get("uses", []):
			if used in numbers and proof["name"] in numbers:
				insert("proof_use", {"proof_id": numbers[proof["name"]], "uses_id": numbers[used]})

	db.executemany("INSERT INTO similar VALUES (?, ?, ?, ?, ?, ?, ?, ?)", list(similar.rows(db)))

	possible = sum(1 for a in catalogue.algebras for p in catalogue.properties if p.split("/")[0] == a.split("/")[0])
	evidence = Counter(e for _, e, _ in assertions.values())
	statuses = Counter(s for s, _, _ in assertions.values())
	counts = {"structures": len(structure_id), "operations": len(operation_id), "properties": len(property_id), "algebras": len(algebra_id),
		"assertions": len(assertions) - statuses["not-applicable"],
		**{name: evidence[name] for name in ("proved", "derived")}, "questions": possible - statuses["not-applicable"]}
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
		print(f"warning: no checked {', '.join(sorted(missing))} proofs; run `make proofs` first", file=sys.stderr)
	(ROOT / "TODO.md").write_text(todo_list(catalogue), encoding="utf-8")


# How the facts are proved: most of the database, and only for the page of a fact.
PROOFS = ("proof_theorem", "theorem", "proof_use", "proof_source", "proof", "derivation_premise", "derivation")


def build_facts(source: Path, target: Path) -> None:
	"""The same database without the proofs, compressed, for the site to fetch in one go."""
	target.parent.mkdir(parents=True, exist_ok=True)
	copy = target.with_suffix("")
	shutil.copyfile(source, copy)
	db = sqlite3.connect(copy)
	for table in PROOFS:
		db.execute(f"DROP TABLE {table}")
	db.commit()
	db.execute("VACUUM")
	db.close()
	target.write_bytes(gzip.compress(copy.read_bytes(), 9, mtime=0))
	copy.unlink()
	print(f"{target}: {target.stat().st_size / 1e6:.1f} MB")


def todo_list(catalogue: Catalogue) -> str:
	lines = ["# To do", "", "What is doubtful in the data. This file is written by `make db`: do not edit it, but what it is about.", ""]
	escape = lambda text: text.replace("|", "\\|").replace("\n", " ")
	for file, entries in (("structures", catalogue.structures), ("operations", catalogue.operations), ("properties", catalogue.properties)):
		rows = [[f"`{key}`", entry.get("symbol", entry["name"]), entry["todo"]] for key, entry in entries.items() if "todo" in entry]
		if rows:
			lines.extend([f"## To confirm: {file}", "", f"The `todo` fields of `data/{file}.toml`.", "", "| Entry |  | Question |", "|---|---|---|",
				*(f"| {' | '.join(map(escape, row))} |" for row in rows), ""])
	return "\n".join(lines)


if __name__ == "__main__":
	try:
		database = Path(sys.argv[1] if len(sys.argv) > 1 else ROOT / "public" / "odbas.db").resolve()
		build(database)
		build_facts(database, BUILD / "facts.db.gz")
	except DataError as error:
		sys.exit(f"error: {error}")
