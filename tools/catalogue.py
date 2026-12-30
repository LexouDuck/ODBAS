"""Reads data/: the catalogue (*.toml) and the claims (tables/*.tsv).

Everything that needs to know what exists (the database builder, the proof checkers,
the scaffolder) goes through `load()`, which also refuses inconsistent data.
"""
from __future__ import annotations

import re
import tomllib
import unicodedata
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
PARTIAL = {"Unary": "PartialUnary", "Binary": "Partial"}
STATUS = {"o": "holds", "x": "fails", "~": "partial", "?": "unknown", "-": "not-applicable"}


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
class Claim:
	algebra: str
	property: str
	status: str
	detail: str
	raw: str


@dataclass
class Catalogue:
	structures: dict[str, dict]
	operations: dict[str, dict]     # "kind/slug"
	properties: dict[str, dict]     # "kind/slug"
	algebras: dict[str, dict]       # "kind/structure/operation"
	rules: dict[str, list[Rule]]    # by kind
	claims: list[Claim] = field(default_factory=list)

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


def symbol(text: str) -> str:
	"""The tables write 𝑚𝑜𝑑 in mathematical italics; the catalogue writes mod."""
	return "".join(unicodedata.normalize("NFKC", c) if 0x1D400 <= ord(c) <= 0x1D7FF else c for c in text.strip())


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

	algebras: dict[str, dict] = {}
	catalogue = Catalogue(structures, operations, properties, algebras, {})
	read_tables(catalogue)
	for key, entry in read_toml("algebras.toml").items():
		add_algebra(catalogue, key, entry, "data/algebras.toml")

	for kind in KINDS:
		catalogue.rules[kind] = [
			parse_rule(catalogue, kind, text) for text in read_toml("rules.toml").get(kind, [])]
	for claim in catalogue.claims:
		if not makes_sense(catalogue, claim.algebra, claim.property) and claim.status != "not-applicable":
			raise DataError(f"data/tables: {claim.algebra} cannot be {claim.property}: see the `structures` of this property")
	for key, prop in properties.items():
		for structure in prop.get("structures", []):
			if structure not in structures:
				raise DataError(f"properties.toml: {key}: unknown structure {structure!r}")
		for name in ("all_of", "any_of", "requires"):
			for literal in prop.get(name, []):
				check_literal(catalogue, key.split("/")[0], parse_literal(literal)[0], f"properties.toml: {key}")
		known = {rule.text for rule in catalogue.rules[key.split("/")[0]]}
		for needed in prop.get("requires", []):
			# otherwise it could be said to hold where what it requires fails
			if f"{key.split('/')[1]} => {needed}" not in known:
				raise DataError(f"properties.toml: {key} requires {needed}, so rules.toml needs that rule, with its proof")
	return catalogue


def makes_sense(catalogue: Catalogue, algebra: str, prop: str) -> bool:
	"""Whether the structure has what the property is about, such as −x for "even"."""
	structures = catalogue.properties[f"{algebra.split('/')[0]}/{prop}"].get("structures")
	return structures is None or algebra.split("/")[1] in structures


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


def read_tables(catalogue: Catalogue) -> None:
	"""The wide tables: one row per property, one column per algebra. A cell starts with a
	marker (see STATUS); whatever follows says where, or gives the witness."""
	by_symbol = {s["symbol"]: slug for slug, s in catalogue.structures.items()}
	by_symbol.update({a: slug for slug, s in catalogue.structures.items() for a in s.get("table_symbols", [])})
	for kind in ("endorelation", "unary", "binary", "nary"):
		path = DATA / "tables" / f"{kind}.tsv"
		if not path.exists():
			continue
		where = f"data/tables/{kind}.tsv"
		rows = [line.split("\t") for line in path.read_text(encoding="utf-8").rstrip("\n").split("\n")]
		names = {p["name"]: key for key, p in catalogue.properties.items() if key.startswith(kind + "/")}

		columns: dict[int, str] = {}
		for i in range(2, max(map(len, rows))):
			set_symbol = rows[0][i].strip() if i < len(rows[0]) else ""
			op_symbol = rows[1][i].strip() if i < len(rows[1]) else ""
			if not set_symbol:
				if op_symbol:
					raise DataError(f"{where}: column {i + 1} has the operation {op_symbol} but no structure")
				continue
			structure = by_symbol.get(set_symbol)
			if structure is None:
				raise DataError(f"{where}: column {i + 1}: no structure has the symbol {set_symbol!r}")
			operation = find_operation(catalogue, kind, structure, symbol(op_symbol) or "∅", f"{where}: column {i + 1}")
			key = f"{kind}/{structure}/{operation}"
			if key in columns.values():
				raise DataError(f"{where}: column {i + 1} repeats {key}")
			columns[i] = key
			add_algebra(catalogue, key, {}, where)

		for number, row in enumerate(rows[2:], 3):
			if not row[0].strip():
				continue
			name = row[0].rstrip("? ").split("|")[0].strip()
			if name not in names:
				raise DataError(f"{where}: line {number}: no {kind} property is named {name!r}")
			prop = names[name]
			if "all_of" in catalogue.properties[prop] or "any_of" in catalogue.properties[prop]:
				continue  # computed: these rows are spreadsheet formulas, not data
			for i, key in columns.items():
				raw = row[i].strip() if i < len(row) else ""
				if not raw:
					continue
				if raw[0] not in STATUS:
					raise DataError(f"{where}: line {number}, {key}: a cell starts with one of {' '.join(STATUS)}, not {raw!r}")
				detail = raw[1:].strip().removeprefix(":").strip()
				catalogue.claims.append(Claim(key, prop.split("/")[1], STATUS[raw[0]], detail, raw))


def find_operation(catalogue: Catalogue, kind: str, structure: str, sign: str, where: str) -> str:
	found = [key.split("/")[1] for key, o in catalogue.operations.items()
		if key.startswith(kind + "/") and o["symbol"] == sign and structure in o.get("only_on", [structure])]
	specific = [slug for slug in found if "only_on" in catalogue.operations[f"{kind}/{slug}"]]
	found = specific or found
	if len(found) != 1:
		raise DataError(f"{where}: {len(found)} {kind} operations have the symbol {sign!r} on {structure}: {found}")
	return found[0]


if __name__ == "__main__":
	c = load()
	print(f"{len(c.structures)} structures, {len(c.operations)} operations, {len(c.properties)} properties, "
		f"{len(c.algebras)} algebras, {sum(map(len, c.rules.values()))} rules, {len(c.claims)} claims")
