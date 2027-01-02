#!/usr/bin/env python3
"""Has every formal proof checked by its prover, against the statement the catalogue expects.

	tools/check.py lean rocq agda     writes build/proofs/<language>.json
	tools/check.py --available        the provers that are installed

A file proofs/<language>/…/<kind>/<structure>/<operation> holds theorems named after
properties. For each one, the prover is asked whether it proves "Property expression", or its
negation, where the expression comes from data/algebras.toml. So the verdict stored in the
database is never typed by hand, and a proof about the wrong operation is an error.
"""
from __future__ import annotations

import itertools
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

import definitions
import elements
from catalogue import ALWAYS, PARTIAL, ROOT, Catalogue, DataError, load, only_name, parse_literal, part, pascal, snake

PROOFS = ROOT / "proofs"
BUILD = ROOT / "build" / "proofs"
PROVERS = {"lean": "lake", "rocq": "coqc", "agda": "agda"}
AGDA_STDLIB = os.environ.get("AGDA_STDLIB", "/usr/share/agda-stdlib")

# What a theorem with such an ending says of a property that fails, and the verdict that it is.
NEAR_MISSES = {"except": "nearly", "not-unique": "nearly", "where-defined": "where-defined"}

# In ordinary notation, when Lean has a name of its own for an exception.
NAMES = {"Set.univ": "X", "Odbas.SymmetricInterval.diagonal": "√(1/2)"}

# A proof that rests on any other axiom (sorry, admit, native_decide…) does not count.
AXIOMS = {
	"lean": {"propext", "Classical.choice", "Quot.sound"},
	"rocq": {"functional_extensionality_dep", "classic", "sig_forall_dec", "sig_not_dec"},
	"agda": set(),  # --safe forbids them all
}


def run(command: list[str], cwd: Path) -> tuple[int, str]:
	done = subprocess.run(command, cwd=cwd, capture_output=True, text=True)
	return done.returncode, done.stdout + done.stderr


def proof_files(catalogue: Catalogue, language: str, top: Path, extension: str, errors: list[str]) -> dict[str, Path]:
	"""algebra -> file. The path of a file says what it is about."""
	files = {}
	keys = {snake(key): key for key in catalogue.algebras}
	for path in sorted(top.rglob(f"*{extension}")):
		where = path.relative_to(top).with_suffix("").as_posix()
		if where.count("/") != 2:
			continue  # shared definitions, rules
		key = keys.get(snake(where))
		if key is None:
			errors.append(f"{path.relative_to(ROOT)}: no algebra is called {where}")
		elif language not in catalogue.algebras[key]:
			errors.append(f'{path.relative_to(ROOT)}: give ["{key}"] a {language} expression in data/algebras.toml')
		else:
			files[key] = path
	return files


def property_names(catalogue: Catalogue, key: str) -> dict[str, str]:
	kind = key.split("/")[0]
	return {snake(p.split("/")[1]): p.split("/")[1] for p in catalogue.properties if p.startswith(kind + "/")}


def near_miss(name: str, names: dict[str, str]) -> tuple[str, str] | None:
	"""The property that a theorem is named after, and the sort of near miss, if it is about one:
	right_cancellative, or right_cancellative_except."""
	if name in names:
		return names[name], ""
	return next(((names[start], sort) for sort in NEAR_MISSES if (start := name.removesuffix("_" + snake(sort))) != name and start in names), None)


def excerpt(path: Path, first: int, last: int) -> str:
	return "\n".join(path.read_text(encoding="utf-8").split("\n")[first - 1:last]).rstrip()


# ------------------------------------------------------------------ Lean

LEAN_VARIABLES = {
	"endorelation": ("(x : S → S → Prop)", "x"), "unary": ("(x : S → S)", "x"),
	"binary": ("(x : S → S → S)", "x"), "nary": ("(x : List S → S)", "x"), "pair": ("(x y : S → S → S)", "x y"),
	"operation-order": ("(x : S → S → S) (r : S → S → Prop)", "x r"),
	"pair-order": ("(x y : S → S → S) (r : S → S → Prop)", "x y r")}


def lean_literal(kind: str, literal: tuple[str, bool]) -> str:
	prop, value = literal
	arguments = LEAN_VARIABLES[kind][1]
	kind, positions, prop = part(kind, prop)
	if positions:
		arguments = " ".join(arguments.split()[i] for i in positions)
	return f"{'' if value else '¬ '}Odbas.{pascal(kind)}.{pascal(prop)} {arguments}"


def lean_classes(body: str) -> str:
	"""What S needs for a rule between these properties to be true. The rules are only applied to the
	`structures` of each property, which must all be like that."""
	has = lambda *names: re.search(rf"\.Unary\.({'|'.join(names)})\b", body)
	order = has("Increasing", "Decreasing", "Monotonic", "Subadditive", "Superadditive", "Extensive")
	if has("Differentiable", "ContinuouslyDifferentiable", "Smooth", "Analytic"):
		return "[NontriviallyNormedField S] "
	if has("VerticallyAsymptotic", "HorizontallyAsymptotic", "ObliquelyAsymptotic"):
		return "[PseudoMetricSpace S] [Odbas.Directions S] " + ("[Semiring S] [Nontrivial S] " if has("ObliquelyAsymptotic") else "")
	if has("UniformlyContinuous", "Lipschitz", "Isometry"):
		return "[MetricSpace S] "
	if has("Exponential", "Logarithmic"):
		return "[NonUnitalNonAssocSemiring S] [IsCancelAdd S] "
	if has("Extensive") and not has("Even", "Odd"):
		return "[Preorder S] "
	if has("StrictlyIncreasing") and has("EventuallyPeriodic"):
		return "[LinearOrder S] "
	if has("Convex", "Concave"):
		return "[Field S] [LinearOrder S] [IsStrictOrderedRing S] "
	if has("Even", "Odd", "Periodic", "Additive", "Multiplicative", "Subadditive", "Superadditive"):
		numbers = "[CommRing S] [IsDomain S] " if has("Even", "Odd") else "[CommSemiring S] [IsCancelAdd S] "
		return numbers + ("[LinearOrder S] [IsStrictOrderedRing S] [ExistsAddOfLE S] [Archimedean S] " if order else "[CharZero S] ")
	if has("Continuous"):
		return "[TopologicalSpace S] "
	if has("StrictlyIncreasing", "StrictlyDecreasing") and has("Injective"):
		return "[LinearOrder S] "
	return ("[LE S] " if order else "") + ("[LT S] " if has("StrictlyIncreasing", "StrictlyDecreasing", "StrictlyMonotonic") else "")


def lean_quantified(kind: str, body: str) -> str:
	classes = lean_classes(body)
	return f"∀ {{S : Type}} {LEAN_VARIABLES[kind][0]} {classes}, {body}".replace(" ,", ",")


def lean_kind(catalogue: Catalogue, key: str) -> str:
	"""Which Lean definitions its properties have."""
	kind = pascal(key.split("/")[0])
	return PARTIAL[kind] if catalogue.algebras[key].get("partial") else kind


def lean_question(catalogue: Catalogue, key: str, prop: str) -> str:
	"""What a proof about this algebra may state. With parameters, a property holds if it does
	for all their values, and otherwise fails."""
	algebra = catalogue.algebras[key]
	kind = lean_kind(catalogue, key)
	statement = f"Odbas.{kind}.{pascal(prop)} {algebra['lean']}"
	parameters = catalogue.lean_parameters(key)
	if not parameters:
		return f"{statement} fails ¬ {statement}"
	return f"∀ {parameters}, {statement} fails (∀ {parameters}, ¬ {statement}), (¬ ∀ {parameters}, {statement})"


def lean_near_miss(catalogue: Catalogue, key: str, prop: str, sort: str) -> str:
	"""The same for what can still be said of a property that fails: see proofs/lean/Odbas/NearMisses.lean."""
	expression = f"{pascal(prop)} {catalogue.algebras[key]['lean']}"
	kind = lean_kind(catalogue, key)
	parameters = catalogue.lean_parameters(key)
	over = f"∀ {parameters}, " if parameters else ""
	if sort != "except":
		return f"{over}Odbas.{kind}.{pascal(sort)}.{expression}"
	# some properties are never said to hold for all elements but one, as that would say nothing
	questions = [f"{over}Odbas.{kind}.Except.{expression} _"] if f"Odbas.{kind}.Except.{pascal(prop)}" in definitions.of_properties() else []
	if parameters:
		# or: for all n but one, for all sets X but the empty one
		name, sort_of_name = re.match(r"[(]([^ :]+)[^:]*: ([^)]+)[)]", parameters).groups()
		besides = f"[Nonempty {name}], " if sort_of_name == "Type" else f"{name} ≠ _ → "
		questions.append(f"∀ {parameters}{' ' if sort_of_name == 'Type' else ', '}{besides}Odbas.{kind}.{expression}")
	return " fails ".join(questions)


def fetch_mathlib(top: Path) -> None:
	"""Downloads the compiled files of the parts of Mathlib that are used, unless they are there."""
	sources = [p for folder in ("Odbas", "Proofs") for p in (top / folder).rglob("*.lean")]
	modules = sorted({m for p in sources for m in re.findall(r"^import (Mathlib\S*)", p.read_text(encoding="utf-8"), re.M)})
	compiled = top / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean"
	if all((compiled / (m.replace(".", "/") + ".olean")).exists() for m in modules):
		return
	print("lean: downloading the compiled files of Mathlib")
	code, log = run(["lake", "exe", "cache", "get", *modules], top)
	if code:
		print(f"{log}\nwarning: could not download Mathlib. Lean will compile it instead, which takes an hour or more.", file=sys.stderr)


def check_lean(catalogue: Catalogue, errors: list[str]) -> dict:
	top = PROOFS / "lean"
	files = proof_files(catalogue, "lean", top / "Proofs", ".lean", errors)
	fetch_mathlib(top)
	# The warnings would be printed again for each file that imports the one they are about, which is far too many.
	code, log = run(["lake", "build", "--log-level=error"], top)
	if code:
		errors.append("Lean refuses the proofs:\n" + "\n".join(line for line in log.split("\n")
			if not line.startswith(("✔", "⚠", "trace:")) and "use with the module system" not in line))
		return {"proofs": [], "rules": []}

	modules = [".".join(p.relative_to(top).with_suffix("").parts) for p in sorted((top / "Proofs").rglob("*.lean"))]
	scratch = BUILD / "Check.lean"
	head = "import Odbas\nimport Odbas.Export\n" + "\n".join(f"import {m}" for m in modules) + "\n"
	scratch.write_text(head + "#odbas_list\n", encoding="utf-8")
	theorems = lean_output(scratch, errors)[0]["theorems"]

	lines, subject = [head], {}
	namespaces = {snake(key).replace("/", "."): key for key in files}
	rules = {f"rules.{snake(kind)}.{rule.id}": (kind, rule) for kind, all_rules in catalogue.rules.items() for rule in all_rules}
	only = {}
	for full, entry in catalogue.properties.items():
		kind, prop = full.split("/")
		for condition in entry.get("only_when", []):
			premise = "" if condition == ALWAYS else lean_literal(kind, parse_literal(condition)) + " → "
			only[f"rules.{snake(kind)}.{only_name(prop, condition)}"] = \
				f"{elements.steps(entry)} : {lean_quantified(kind, premise + lean_literal(kind, (prop, True)))}"
	for name in theorems:
		namespace, _, last = name.rpartition(".")
		if last == "congr_simp":  # Lean makes these by itself, for `simp`
			continue
		if name in only:
			lines.append(f"#odbas_only {name} {only[name]}")
			continue
		if name in rules:
			kind, rule = rules[name]
			body = " → ".join(lean_literal(kind, x) for x in (*rule.premises, rule.conclusion))
			lines.append(f"#odbas_check {name} : {lean_quantified(kind, body)}")
		elif namespace in namespaces and (about := near_miss(last, property_names(catalogue, namespaces[namespace]))):
			key = namespaces[namespace]
			question = lean_near_miss(catalogue, key, *about) if about[1] else lean_question(catalogue, key, about[0])
			lines.append(f"#odbas_check {name} : {question}")
			subject[name] = (key, *about)
		else:
			errors.append(f"Lean: {name} is named after no property or rule. Mark helper lemmas `private`.")
	for name in rules.keys() - set(theorems):
		errors.append(f"data/rules.toml: {rules[name][1].text!r} has no proof {name}")
	for name in only.keys() - set(theorems):
		errors.append(f"data/properties.toml: an only_when has no proof {name}")
	# all_of / any_of must say the same as the Lean definitions
	defined = "\n".join(p.read_text(encoding="utf-8") for p in (top / "Odbas").glob("*.lean"))
	for key, entry in catalogue.properties.items():
		kind, prop = key.split("/")
		for field, sign in (("all_of", " ∧ "), ("any_of", " ∨ ")):
			if entry.get(field) and re.search(rf"^abbrev {pascal(prop)}\b", defined, re.M) and kind in LEAN_VARIABLES:
				body = f"{lean_literal(kind, (prop, True))} ↔ ({sign.join(lean_literal(kind, parse_literal(x)) for x in entry[field])})"
				lines.append(f"example : {lean_quantified(kind, body)} := by intros; first | exact Iff.rfl | grind")
	for key in files:
		parameters = catalogue.lean_parameters(key)
		lines.append(f'#odbas_define "{key}" : {f"fun {parameters} => " if parameters else ""}'
			f"Odbas.Export.{lean_kind(catalogue, key)} {catalogue.algebras[key]['lean']}")
	for key, algebra in catalogue.algebras.items():
		if "truth_table" in algebra:
			count = 1 if algebra["kind"] == "unary" else 2
			for values, result in zip(itertools.product(("true", "false"), repeat=count), algebra["truth_table"], strict=True):
				lines.append(f"example : {algebra['lean']} {' '.join(values)} = {'true' if result == 'T' else 'false'} := by decide")
		if "cayley_table" in algebra:
			structure = catalogue.structures[algebra["structure"]]
			relation = algebra["kind"] == "endorelation"
			# « » for names such as 0 and 1
			element = lambda word: f"{structure['lean_elements']}«{word}»"
			say = lambda word: {"T": "True", "F": "False"}[word] if relation else element(word)
			if algebra["kind"] == "unary":
				for a, result in zip(structure["elements"], algebra["cayley_table"][0].split(), strict=True):
					lines.append(f"example : {algebra['lean']} {element(a)} = {element(result)} := by decide")
				continue
			for a, row in zip(structure["elements"], algebra["cayley_table"], strict=True):
				for b, result in zip(structure["elements"], row.split(), strict=True):
					lines.append(f"example : {algebra['lean']} {element(a)} {element(b)} {'↔' if relation else '='} {say(result)} := by decide")
	scratch.write_text("\n".join(lines) + "\n", encoding="utf-8")

	proofs, proved_rules, operations = [], [], {}
	libraries = definitions.LeanLibraries()
	for found in lean_output(scratch, errors):
		if "definitions" in found:
			# + and × on ℚ_[p] come from the same lines
			known = {d["source"]: d for d in reversed(list(map(libraries.definition, found["definitions"]))) if d}
			operations[found["algebra"]] = list(reversed(known.values()))
			continue
		path = top / (found["module"].replace(".", "/") + ".lean")
		found |= {"path": path.relative_to(ROOT).as_posix(), "source": excerpt(path, found["line"], found["end_line"])}
		if found["name"] in only:
			if found["verdict"] != "only" or set(found["axioms"]) - AXIOMS["lean"]:
				errors.append(f"{found['path']}:{found['line']}: {found['name']} does not prove that the element is the only one")
		elif found["name"] in rules:
			if found["verdict"] != "holds" or set(found["axioms"]) - AXIOMS["lean"]:
				errors.append(f"{found['path']}:{found['line']}: {found['name']} does not prove the rule {rules[found['name']][1].text!r}")
			proved_rules.append(found)
		else:
			found["algebra"], found["property"], sort = subject[found["name"]]
			if sort and found["verdict"] in ("holds", "fails"):
				found["verdict"] = NEAR_MISSES[sort]
				# 0 among the numbers from 0 to 1 is ⟨0, …⟩, with a proof that it is one of them
				exception = re.sub(r"^⟨(.+?), .*⟩$", r"\1", found["exception"] or "")
				ends = elements.ENDS.get(found["algebra"].split("/")[1], {})
				found["detail"] = f"except {NAMES.get(exception) or ends.get(exception, exception)}" if sort == "except" else "not unique" if sort == "not-unique" else None
			proofs.append(found)
		found["theorems"] = libraries.theorems(found)
	return {"proofs": proofs, "rules": proved_rules, "definitions": operations,
		"elements": [] if errors else lean_elements(catalogue, head, scratch, proofs, proved_rules, errors)}


def lean_elements(catalogue: Catalogue, head: str, scratch: Path, proofs: list[dict], rules: list[dict], errors: list[str]) -> list[dict]:
	"""What the only element is, wherever it can be seen in a proof that there is exactly one."""
	terms = elements.Terms(catalogue, proofs, rules)
	lines, known = [head], {}
	for algebra, prop in terms.facts():
		known[algebra, prop] = None
		parameters = catalogue.lean_parameters(algebra)
		if term := terms.of((algebra, prop)):
			steps = elements.steps(catalogue.properties[f"{algebra.split('/')[0]}/{prop}"])
			question = lean_question(catalogue, algebra, prop).split(" fails ")[0]
			lines.append(f'#odbas_element "{algebra}" "{prop}" {steps} : {question} := {f"fun {parameters} => " if parameters else ""}{term}')
	scratch.write_text("\n".join(lines) + "\n", encoding="utf-8")
	known |= {(found["algebra"], found["property"]): found["element"] for found in lean_output(scratch, errors)}
	return [{"algebra": algebra, "property": prop, "element": text and elements.ordinary(catalogue, algebra, text), "lean": text}
		for (algebra, prop), text in known.items()]


def lean_output(scratch: Path, errors: list[str]) -> list[dict]:
	code, log = run(["lake", "env", "lean", str(scratch)], PROOFS / "lean")
	if code:
		errors.append("Lean: definitions and catalogue disagree:\n" + "\n".join(line for line in log.split("\n") if not line.startswith("ODBAS ")))
	return [json.loads(line[6:]) for line in log.split("\n") if line.startswith("ODBAS ")]


# ------------------------------------------------------------------ Rocq

def check_rocq(catalogue: Catalogue, errors: list[str]) -> dict:
	top = PROOFS / "rocq"
	files = proof_files(catalogue, "rocq", top, ".v", errors)
	shared = [p for p in sorted(top.rglob("*.v")) if p not in files.values() and p.parent == top]
	for path in (*shared, *files.values()):
		code, log = run(["coqc", "-q", "-R", ".", "Odbas", str(path.relative_to(top))], top)
		if code:
			errors.append(f"Rocq refuses {path.relative_to(ROOT)}:\n{log}")
			return {"proofs": [], "rules": []}

	lines, proofs = [f"From Odbas Require Import {' '.join(p.stem for p in shared)}.", "From Coq Require Import Arith ZArith Reals."], {}
	for key, path in files.items():
		text = path.read_text(encoding="utf-8")
		module = "Odbas." + ".".join(path.relative_to(top).with_suffix("").parts)
		lines.append(f"Require {module}.")
		names = property_names(catalogue, key)
		# a Theorem is named after a property; helpers are Lemmas
		for match in re.finditer(r"^Theorem (\w+)(.*?)(?:Qed|Defined|Admitted)\.", text, re.M | re.S):
			name = f"{module}.{match[1]}"
			first = text[:match.start()].count("\n") + 1
			if match[1] not in names:
				errors.append(f"{path.relative_to(ROOT)}:{first}: {match[1]} is no {key.split('/')[0]} property. Make helpers a Lemma.")
				continue
			goal = f"{pascal(key.split('/')[0])}.{pascal(names[match[1]])} {catalogue.algebras[key]['rocq']}"
			lines += [
				"Goal True.",
				f'first [ assert ({goal}) by exact {name}; idtac "ODBAS {name} holds"',
				f'      | assert (~ {goal}) by exact {name}; idtac "ODBAS {name} fails"',
				f'      | idtac "ODBAS {name} mismatch" ].',
				"Abort.",
				f"Print Assumptions {name}."]
			proofs[name] = {"name": name, "algebra": key, "property": names[match[1]], "path": path.relative_to(ROOT).as_posix(),
				"line": first, "end_line": first + match[0].count("\n"), "source": match[0],
				"statement": match[2].split("\n")[0].strip(" :."), "uses": []}
	scratch = BUILD / "Check.v"
	scratch.write_text("\n".join(lines) + "\n", encoding="utf-8")
	code, log = run(["coqc", "-q", "-R", ".", "Odbas", str(scratch)], top)
	if code:
		errors.append(f"Rocq: {log}")
		return {"proofs": [], "rules": []}
	for part in log.split("ODBAS ")[1:]:
		name, verdict = part.split()[:2]
		proofs[name] |= {"verdict": verdict, "axioms": re.findall(r"^([\w.]+)\s*:", part.partition("Axioms:")[2], re.M)}
	operations = {}
	for key in [key for key, algebra in catalogue.algebras.items() if "rocq" in algebra]:
		scratch.write_text(f"{lines[0]}\nPrint {catalogue.algebras[key]['rocq']}.\n", encoding="utf-8")
		code, log = run(["coqc", "-q", "-R", ".", "Odbas", str(scratch)], top)
		if not code:
			# "Nat.add = …", then its type, which is said already, and remarks after a blank line
			source = re.split(r"\n\s+: |\n\n", log.strip())[0]
			operations[key] = [{"name": catalogue.algebras[key]["rocq"], "used": False, "source": source}]
	return {"proofs": list(proofs.values()), "rules": [], "definitions": operations}


# ------------------------------------------------------------------ Agda

def check_agda(catalogue: Catalogue, errors: list[str]) -> dict:
	top = PROOFS / "agda"
	files = proof_files(catalogue, "agda", top, ".agda", errors)
	proofs, lines = [], ["{-# OPTIONS --safe #-}", "module Check where", "open import Relation.Nullary using (¬_)", "import Binary",
		"open import Data.Nat using (ℕ; _+_; _*_)", "open import Data.Bool using (Bool; _∧_; _∨_)"]
	for key, path in files.items():
		text = path.read_text(encoding="utf-8")
		module = ".".join(path.relative_to(top).with_suffix("").parts)
		lines.append(f"import {module}")
		names = {name.replace("_", "-"): slug for name, slug in property_names(catalogue, key).items()}
		# a definition runs from its signature to the next blank line
		for match in re.finditer(r"^([a-z][\w-]*) : (.*)\n(?:.+\n?)*", text, re.M):
			first = text[:match.start()].count("\n") + 1
			if match[1] not in names:
				continue
			# Read the verdict off the signature; Agda then confirms or refuses it.
			verdict = "fails" if match[2].startswith("¬") else "holds"
			goal = f"{pascal(key.split('/')[0])}.{pascal(names[match[1]])} {catalogue.algebras[key]['agda']}"
			lines += [f"_ : {'¬ ' if verdict == 'fails' else ''}{goal}", f"_ = {module}.{match[1]}"]
			proofs.append({"name": f"{module}.{match[1]}", "algebra": key, "property": names[match[1]], "verdict": verdict,
				"path": path.relative_to(ROOT).as_posix(), "line": first, "end_line": first + match[0].rstrip().count("\n"),
				"source": match[0].rstrip(), "statement": match[2], "axioms": [], "uses": []})
	# Agda stores compiled files next to the sources, which a system folder does not allow.
	library = ROOT / "build" / "agda-stdlib"
	if not library.exists():
		if not Path(AGDA_STDLIB).is_dir():
			errors.append(f"Agda: no standard library in {AGDA_STDLIB}. Set AGDA_STDLIB to its src folder.")
			return {"proofs": [], "rules": []}
		shutil.copytree(AGDA_STDLIB, library)
	scratch = BUILD / "Check.agda"
	scratch.write_text("\n".join(lines) + "\n", encoding="utf-8")
	code, log = run(["agda", "--no-libraries", "-i", str(top), "-i", str(BUILD), "-i", str(library), str(scratch)], top)
	if code:
		errors.append(f"Agda refuses the proofs, or they do not prove what their name says:\n" + "\n".join(log.rstrip().split("\n")[-12:]))
		return {"proofs": [], "rules": []}
	built_in = Path(run(["agda", "--print-agda-dir"], top)[1].strip()) / "lib" / "prim" / "Agda" / "Builtin"
	operations = {}
	for key in [key for key, algebra in catalogue.algebras.items() if "agda" in algebra]:
		name = catalogue.algebras[key]["agda"]
		for path in (built_in / "Nat.agda", library / "Data" / "Nat" / "Base.agda", library / "Data" / "Bool" / "Base.agda"):
			found = path.exists() and re.search(rf"^{re.escape(name)} : .*\n(?:.+\n?)*", path.read_text(encoding="utf-8"), re.M)
			if found and key.split("/")[1] in path.as_posix().lower():
				source = re.sub(r"\n?\{-#.*?#-\}", "", found[0].rstrip())
				operations[key] = [{"name": name, "used": False, "source": source}]
				break
	return {"proofs": proofs, "rules": [], "definitions": operations}


def main() -> int:
	available = [language for language, command in PROVERS.items() if shutil.which(command)]
	if sys.argv[1:] == ["--available"]:
		print(*available)
		return 0
	catalogue = load()
	BUILD.mkdir(parents=True, exist_ok=True)
	failed = False
	for language in sys.argv[1:]:
		if language not in available:
			sys.exit(f"{language}: {PROVERS.get(language, 'its prover')} is not installed")
		errors: list[str] = []
		result = {"lean": check_lean, "rocq": check_rocq, "agda": check_agda}[language](catalogue, errors)
		for proof in result["proofs"]:
			proof["trusted"] = not set(a.split(".")[-1] if language == "rocq" else a for a in proof["axioms"]) - AXIOMS[language]
			if proof["verdict"] not in ("holds", "fails", *NEAR_MISSES.values()):
				errors.append(f"{proof['path']}:{proof['line']}: {proof['name']} is not a proof about {proof['algebra']}: "
					f"expected “{proof['property']}” or its negation, found “{proof['statement']}”")
			elif not proof["trusted"]:
				print(f"{proof['path']}:{proof['line']}: {proof['name']} is incomplete (it uses {', '.join(proof['axioms'])})")
		for error in errors:
			print(f"error: {error}", file=sys.stderr)
		failed |= bool(errors)
		if not errors:
			result["proofs"].sort(key=lambda p: (p["path"], p["line"]))
			(BUILD / f"{language}.json").write_text(json.dumps(result, ensure_ascii=False, indent=1), encoding="utf-8")
			extra = f", {len(result['rules'])} rules" if result["rules"] else ""
			print(f"{language}: {len(result['proofs'])} proofs checked{extra}")
		else:
			(BUILD / f"{language}.json").unlink(missing_ok=True)
	return int(failed)


if __name__ == "__main__":
	try:
		sys.exit(main())
	except DataError as error:
		sys.exit(f"error: {error}")
