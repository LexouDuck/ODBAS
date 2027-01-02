"""What the only element is, for the properties that are about exactly one: 0, for (ℤ, +) being unital.
Lean finds it in the proofs, and here it is put in ordinary notation.

For a property that is derived, the proofs of what it follows from are put together by the rules, which
have proofs too."""
from __future__ import annotations

import re

from build_db import Deduction, Fact, all_rules
from catalogue import ALWAYS, Catalogue, parse_literal, part, part_of

UNIQUE = "∃!"


def steps(entry: dict) -> int:
	"""How many elements come before it in the Lean definition: ∃ e, … ∧ ∀ a, ∃ b, a + b = e has e."""
	return 0 if entry["definition"].startswith(UNIQUE) else len(entry.get("where", {}))


def has_element(catalogue: Catalogue, truth: dict[Fact, bool], fact: Fact) -> bool:
	"""Whether the property holds for exactly one element, or for one that depends on a and b."""
	algebra, prop = fact
	entry = catalogue.algebras[algebra]
	definition = catalogue.properties[f"{entry['kind']}/{prop}"]
	if not truth.get(fact):
		return False
	if definition.get("definition", "").startswith(UNIQUE):
		return True
	# the theorems are about operations that are defined everywhere
	return not entry.get("partial") and any(condition == ALWAYS or truth.get(about(entry, algebra, condition))
		for condition in definition.get("only_when", []))


def about(entry: dict, algebra: str, prop: str) -> Fact:
	kind, positions, slug = part(entry["kind"], prop)
	return (part_of(entry, kind, positions) if positions else algebra), slug


class Terms:
	"""The proofs of facts, as Lean terms."""

	def __init__(self, catalogue: Catalogue, proofs: list[dict], rules: list[dict]):
		self.catalogue = catalogue
		self.names = {((p["algebra"], p["property"]), p["verdict"] == "holds"): p["name"] for p in proofs if p["verdict"] in ("holds", "fails")}
		self.deduction = Deduction(catalogue, all_rules(catalogue, {rule["name"]: rule for rule in rules}))
		self.deduction.learn({fact: value for fact, value in self.names})

	def facts(self) -> list[Fact]:
		return sorted(fact for fact in self.deduction.truth if has_element(self.catalogue, self.deduction.truth, fact))

	def of(self, fact: Fact) -> str | None:
		"""Nothing, when it does not follow in a simple way."""
		algebra, _ = fact
		value = self.deduction.truth[fact]
		if (fact, value) in self.names:
			values = re.findall(r"\(([^:]+):", self.catalogue.lean_parameters(algebra))
			return f"({' '.join((self.names[fact, value], *' '.join(values).split()))})"
		rule, premises = self.deduction.why[fact]
		terms = [self.of(premise) for premise in premises]
		if None in terms or any(premise[0] != algebra for premise in premises):
			return None
		if rule.origin == "theorem":
			used = rule.clauses[0][-1] == (fact[1], value)  # and not the other way round
			if not used or not rule.proof:
				return None
			# the operation is implicit in the rules for lists
			return f"({rule.proof['name']} {'' if rule.kind == 'nary' else '_ '}{' '.join(terms)})"
		whole, *parts = rule.text.replace("¬", "!").partition(" = ")[::2]
		parts = [parse_literal(x) for x in parts[0].split(" ∧ ")]
		if fact[1] == whole:
			return f"⟨{', '.join(terms)}⟩" if value and len(terms) == len(parts) else None
		if premises == [(algebra, whole)] and (fact[1], value) in parts:
			place = parts.index((fact[1], value))
			return f"{terms[0]}{'.2' * place}{'.1' if place < len(parts) - 1 else ''}"
		return None


# In ordinary notation, when Lean has a name of its own.
NAMES = {
	"true": "T", "false": "F", "()": "∗", "[]": "ε", "Set.univ": "X",
	"Odbas.Table.unit": "no column, one row", "Odbas.Table.blank ∅": "no column, no row"}
ENDS = {
	"interval-01": {"⊥": "0", "⊤": "1"}, "divisors": {"⊥": "1", "⊤": "n"}, "partition": {"⊥": "{{x} | x ∈ X}", "⊤": "{X}"},
	"finite-cofinite": {"⊥": "∅", "⊤": "ℕ"}, "open-sets": {"⊥": "∅", "⊤": "ℝ"},
	"bits": {"⊥": "0…0", "⊤": "1…1", "Odbas.Bits.all false": "0…0", "Odbas.Bits.all true": "1…1"}}
# Those where ⊔ and ⊓ are ∪ and ∩.
SETS = ("finite-cofinite", "open-sets")


def ordinary(catalogue: Catalogue, algebra: str, text: str) -> str | None:
	"""`b + -a` is written b − a. Nothing, for what does not say more than the definition does."""
	if "List.foldr" in text:
		return None
	kind, structure, operation = algebra.split("/")
	symbol = catalogue.operations.get(f"{kind}/{operation}", {}).get("symbol")  # a pair has two
	entry = catalogue.structures[structure]
	if name := NAMES.get(text) or ENDS.get(structure, {}).get(text):
		return name
	if "lean_elements" in entry:
		text = re.sub(re.escape(entry["lean_elements"]) + r"«?(\w+)»?", r"\1", text)
	# a number with a proof that it is in the set
	text = re.sub(r"⟨([^⟨⟩]*), ⋯⟩", r"\1", text.replace("↑", ""))
	text = re.sub(r"^(\S+)\.add (\S+)$", r"\1 + \2", text)
	text = re.sub(r"^(\w)\.neg$", r"-\1", text)
	text = re.sub(r"(?<!\w)\((-?\w)\)", r"\1", text)
	text = re.sub(r"^(\w)\.not$", r"¬\1", text)
	# the operation itself, which does not depend on the order
	if re.fullmatch(r"symmDiff \w \w|\w\.xor \w|Odbas\.Bits\.each \S+ \w \w|(\w) \\ (\w) ∪ \2 \\ \1", text):
		return f"a {symbol} b"
	if structure in SETS:
		text = text.replace("⊔", "∪").replace("⊓", "∩")
	text = re.sub(r"^(\w)\.(gcd|lcm) (\w)$", r"\2(\1, \3)", text).replace("⊔", "∨").replace("⊓", "∧")
	text = re.sub(r"^\((\w+ [-+] \w+)\)$", r"\1", text)
	text = re.sub(r"\b2 \* (\w)\b", r"2\1", text)
	text = re.sub(r"^-(\w) \+ (\w)$", r"\2 - \1", text)
	text = text.replace(" + -", " - ").replace("-", "−").replace(" / ", " ÷ ")
	# * is the operation itself in a group, whatever its symbol is
	return text.replace("*", symbol if kind == "binary" and operation == "op" else "×")
