"""Reads data/: what exists, and what is worth saying about it. Not what is true, which is for proofs.

Everything that needs to know what exists (the database builder, the proof checkers,
the scaffolder) goes through `load()`, which also refuses inconsistent data.
"""
from __future__ import annotations

import re
import tomllib
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data"

# What the operations of an algebra of each kind are: (ℤ, +, ×, ≤) has two binary operations
# and a relation.
KINDS = {
	"endorelation": ("endorelation",), "unary": ("unary",), "binary": ("binary",), "nary": ("nary",),
	"pair": ("binary", "binary"),
	"operation-order": ("binary", "endorelation"),
	"pair-order": ("binary", "binary", "endorelation"),
}
SLUG = re.compile(r"[a-z0-9]+(-[a-z0-9]+)*")
# the Lean definitions for operations that are not defined everywhere
PARTIAL = {"Unary": "PartialUnary", "Binary": "Partial", "Nary": "PartialNary"}


class DataError(Exception):
	"""Something in data/ needs fixing by hand."""


@dataclass(frozen=True)
class Rule:
	"""A clause: when every literal of `premises` is true, so is `conclusion`.
	A literal is (property, truth value); property is "slug", or "1.slug" when it is about
	the first operation only, "12.slug" when it is about the first two: see part()."""
	id: str
	premises: tuple[tuple[str, bool], ...]
	conclusion: tuple[str, bool]
	text: str


@dataclass
class Catalogue:
	structures: dict[str, dict]
	operations: dict[str, dict]     # "kind/slug"
	properties: dict[str, dict]     # "kind/slug"
	algebras: dict[str, dict]       # "kind/structure/operation"
	rules: dict[str, list[Rule]]    # by kind
	remarks: dict[tuple[str, str], str] = field(default_factory=dict)  # (algebra, property) -> text
	open: dict[tuple[str, str], str] = field(default_factory=dict)     # the same, for unsolved problems

	def parameters(self, algebra: str) -> list[str]:
		"""The values that an algebra depends on: those of its structure, then its own."""
		entry = self.algebras[algebra]
		return self.structures[entry["structure"]].get("parameters", []) + entry.get("parameters", [])

	def lean_parameters(self, algebra: str) -> str:
		entry = self.algebras[algebra]
		return " ".join(x["lean_parameters"] for x in (self.structures[entry["structure"]], entry) if "lean_parameters" in x)


def pascal(slug: str) -> str:
	return "".join(word.capitalize() for word in slug.split("-"))


def snake(slug: str) -> str:
	return slug.replace("-", "_")


def part(kind: str, prop: str) -> tuple[str, tuple[int, ...] | None, str]:
	"""What "2.monoid" is about, in an algebra of this kind: the kind of the smaller algebra, the
	operations that it is made of (or None, for all of them), and the property."""
	numbers, dot, slug = prop.partition(".")
	if not dot:
		return kind, None, prop
	positions = tuple(int(n) - 1 for n in numbers)
	signature = tuple(KINDS[kind][i] for i in positions if i < len(KINDS[kind]))
	target = next((k for k, s in KINDS.items() if s == signature and len(signature) == len(positions)), None)
	if target is None:
		raise DataError(f"{prop!r}: {numbers} does not stand for operations of the {kind} kind")
	return target, positions, slug


def part_of(algebra: dict, kind: str, positions: tuple[int, ...] | None) -> str:
	"""The name of that smaller algebra."""
	names = [o.split("/")[1] for i, o in enumerate(algebra["operations"]) if positions is None or i in positions]
	return f"{kind}/{algebra['structure']}/{'-'.join(names)}"


def parse_literal(text: str) -> tuple[str, bool]:
	text = text.strip()
	return (text[1:].strip(), False) if text.startswith("!") else (text, True)


def rule_name(text: str) -> str:
	"""The name of the theorem that proves a rule."""
	def name(literal: str) -> str:
		prop, value = parse_literal(literal)
		numbers, dot, slug = prop.partition(".")
		if dot:
			prop = "-".join([("first", "second", "third")[int(n) - 1] for n in numbers] + [slug])
		return ("" if value else "not_") + snake(prop)
	premises, conclusion = text.split("=>")
	return "_and_".join(map(name, premises.split("&"))) + "_imp_" + name(conclusion)


# In `only_when`, of a property that is about a single element whatever the operation is.
ALWAYS = "always"


def only_name(prop: str, condition: str) -> str:
	"""The name of the theorem that two elements are the same, when `condition` holds."""
	return rule_name(f"{condition} => x")[:-1] + f"only_{snake(prop)}" if condition != ALWAYS else f"only_{snake(prop)}"


def variables(entry: dict) -> str:
	"""The variables that a definition leaves free, "a, b, c": it is about all their values."""
	definition = entry.get("definition", "")
	if "variables" in entry:
		return entry["variables"]
	if re.search(r"[a-z]{4,}", definition):
		return ""  # made of the names of other properties
	bound = {"f", *entry.get("where", {})}
	for names in re.findall(r"[∀∃]!?\(([^∈⊆]+)[∈⊆]|lim_\{(.)", definition):
		bound |= {name.strip() for name in "".join(names).split(",")}
	# a letter alone, or with an exponent: the a of "aⁿ", but not of "aₙ" or "lim"
	letters = re.findall(r"(?<!\w)[a-z](?!['’]|(?!ⁿ)\w)", definition)
	return ", ".join(sorted(set(letters) - bound))


def read_toml(name: str) -> dict:
	try:
		return tomllib.loads((DATA / name).read_text(encoding="utf-8"))
	except tomllib.TOMLDecodeError as error:
		raise DataError(f"data/{name}: {error}") from None


def flatten(tree: dict, file: str) -> dict[str, dict]:
	for kind in tree:
		if kind not in KINDS:
			raise DataError(f"data/{file}: unknown kind {kind!r}")
	return {f"{kind}/{slug}": entry for kind, entries in tree.items() for slug, entry in entries.items()}


def load() -> Catalogue:
	structures = read_toml("structures.toml")
	operations = flatten(read_toml("operations.toml"), "operations.toml")
	properties = flatten(read_toml("properties.toml"), "properties.toml")
	for key in [*structures, *operations, *properties]:
		if not SLUG.fullmatch(key.split("/")[-1]):
			raise DataError(f"{key!r}: a slug is made of a-z, 0-9 and single hyphens")

	groups = read_toml("groups.toml")
	structures = in_groups(structures, groups["structures"], "structures")
	operations = in_groups(operations, [[f"{kind}/{slug}" for slug in group] for kind, found in groups["operations"].items() for group in found], "operations")

	algebras: dict[str, dict] = {}
	catalogue = Catalogue(structures, operations, properties, algebras, {})
	for key, entry in read_toml("algebras.toml").items():
		add_algebra(catalogue, key, entry, "data/algebras.toml")

	for kind in KINDS:
		catalogue.rules[kind] = [
			parse_rule(catalogue, kind, text) for text in read_toml("rules.toml").get(kind, [])]
	for file, facts in (("remarks.toml", catalogue.remarks), ("open.toml", catalogue.open)):
		for key, entries in read_toml(file).items():
			for prop, text in entries.items():
				facts[check_fact(catalogue, key, prop, file)] = text
	for key, prop in properties.items():
		for structure in prop.get("structures", []):
			if structure not in structures:
				raise DataError(f"properties.toml: {key}: unknown structure {structure!r}")
		for name in ("all_of", "any_of", "requires"):
			for literal in prop.get(name, []):
				check_literal(catalogue, key.split("/")[0], parse_literal(literal)[0], f"properties.toml: {key}")
		known = {rule.text for rule in catalogue.rules[key.split("/")[0]]}
		for text in prop.get("only_when", []):
			if text != ALWAYS:
				check_literal(catalogue, key.split("/")[0], text, f"properties.toml: {key}")
		for needed in prop.get("requires", []):
			# otherwise it could be said to hold where what it requires fails
			if f"{key.split('/')[1]} => {needed}" not in known:
				raise DataError(f"properties.toml: {key} requires {needed}, so rules.toml needs that rule, with its proof")
	return catalogue


def in_groups(entries: dict[str, dict], groups: list[list[str]], what: str) -> dict[str, dict]:
	"""The entries in the order of data/groups.toml, each with the number of its group."""
	number = {key: i for i, group in enumerate(groups, 1) for key in group}
	if len(number) < sum(map(len, groups)):
		raise DataError(f"data/groups.toml: some of the {what} are there twice")
	if unknown := [*(number.keys() - entries.keys())]:
		raise DataError(f"data/groups.toml: nothing among the {what} is called {', '.join(sorted(unknown))}")
	if missing := [key for key in entries if key not in number]:
		raise DataError(f"data/groups.toml: put {', '.join(missing)} in one of the groups of {what}")
	return {key: entries[key] | {"grouping": i} for key, i in number.items()}


def makes_sense(catalogue: Catalogue, algebra: str, prop: str) -> bool:
	"""Whether the structure has what the property is about, such as −x for "even"."""
	structures = catalogue.properties[f"{algebra.split('/')[0]}/{prop}"].get("structures")
	return structures is None or algebra.split("/")[1] in structures


def check_fact(catalogue: Catalogue, algebra: str, prop: str, file: str) -> tuple[str, str]:
	if algebra not in catalogue.algebras or f"{algebra.split('/')[0]}/{prop}" not in catalogue.properties:
		raise DataError(f"data/{file}: nothing is called {algebra} {prop}")
	return algebra, prop


def see_also(catalogue: Catalogue, groups: dict[str, list[list[str]]]) -> dict[str, dict[str, list[str]]]:
	"""What each structure, operation and property is alike, from the groups of data/see_also.toml
	and from having the same slug as something of another kind."""
	links = {}
	for name, entries in (("structures", catalogue.structures), ("operations", catalogue.operations), ("properties", catalogue.properties)):
		links[name] = found = {key: [] for key in entries}
		same_slug: dict[str, list[str]] = {}
		if name != "structures":
			for key in entries:
				same_slug.setdefault(key.split("/")[1], []).append(key)
		for group in [*groups.get(name, []), *same_slug.values()]:
			for key in group:
				if key not in entries:
					raise DataError(f"data/see_also.toml: {name} has no {key!r}")
				found[key] += [other for other in group if other != key and other not in found[key]]
		for key, others in found.items():
			others.sort(key=lambda other: other.split("/")[0] != key.split("/")[0] and name != "structures")  # the same kind first
	return links


def add_algebra(catalogue: Catalogue, key: str, entry: dict, where: str) -> None:
	parts = key.split("/")
	if len(parts) != 3 or parts[0] not in KINDS:
		raise DataError(f"{where}: {key!r} is not kind/structure/operation")
	kind, structure, operation = parts
	names = entry.get("operations", [operation])
	if len(names) != len(KINDS[kind]) or "-".join(names) != operation:
		raise DataError(f"{where}: {key!r} needs a list of {len(KINDS[kind])} operations, joined in its name")
	if structure not in catalogue.structures:
		raise DataError(f"{where}: unknown structure {structure!r}")
	keys = [f"{sort}/{name}" for sort, name in zip(KINDS[kind], names)]
	for name in keys:
		if name not in catalogue.operations:
			raise DataError(f"{where}: unknown operation {name!r}")
	known = catalogue.algebras.setdefault(key, {"kind": kind, "structure": structure, "operations": keys})
	known.update({k: v for k, v in entry.items() if k != "operations"})
	if "lean_parameters" in entry and not entry.get("parameters"):
		raise DataError(f"{where}: {key!r} has lean_parameters, so it also needs parameters, to say it in ordinary words")
	# its parts exist as algebras in their own right: of (ℤ, +, ×, ≤), (ℤ, +), (ℤ, +, ×) and (ℤ, +, ≤)
	parts = {"pair": ("1", "2"), "operation-order": ("1", "2"), "pair-order": ("12", "13")}
	for numbers in parts.get(kind, ()):
		target, positions, _ = part(kind, f"{numbers}.")
		add_algebra(catalogue, part_of(known, target, positions), {"operations": [names[i] for i in positions]}, where)


def check_literal(catalogue: Catalogue, kind: str, prop: str, where: str) -> None:
	target, _, prop = part(kind, prop)
	if f"{target}/{prop}" not in catalogue.properties:
		raise DataError(f"data/{where}: unknown {target} property {prop!r}")


def parse_rule(catalogue: Catalogue, kind: str, text: str) -> Rule:
	if text.count("=>") != 1:
		raise DataError(f"data/rules.toml: {text!r} is not of the form a & b => c")
	left, right = text.split("=>")
	premises = tuple(parse_literal(x) for x in left.split("&"))
	conclusion = parse_literal(right)
	for prop, _ in (*premises, conclusion):
		check_literal(catalogue, kind, prop, f"rules.toml: {text!r}")
	return Rule(rule_name(text), premises, conclusion, text)


if __name__ == "__main__":
	c = load()
	print(f"{len(c.structures)} structures, {len(c.operations)} operations, {len(c.properties)} properties, "
		f"{len(c.algebras)} algebras, {sum(map(len, c.rules.values()))} rules")
