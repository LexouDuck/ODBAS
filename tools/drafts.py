"""Files the unchecked Lean files of proofs/drafts under the assertion they are about."""
from __future__ import annotations

import re
from pathlib import Path

from catalogue import Catalogue, find_operation, DataError, symbol

KINDS = {"Endorelations": "endorelation", "Operations-Unary": "unary", "Operations-Binary": "binary"}
# file names that differ from the property's slug
NAMES = {
	"1-1": "one-to-one", "1-many": "one-to-many", "many-1": "many-to-one",
	"antisymmetric": "anti-symmetric", "antitransitive": "anti-transitive", "irreflexive": "anti-reflexive",
	"co-reflexive": "coreflexive", "co-transitive": "cotransitive", "symmetry": "symmetric",
	"incomparability-transitive": "transitivity-of-incomparability",
	"absorbent": "absorbant", "left-absorbent": "left-absorbant", "left-absordent": "left-absorbant",
	"right-absorbent": "right-absorbant", "jordan": "jordan-identity",
	"left-autodistibutive": "left-autodistributive", "anticommutative-division": "anticommutative",
	"nilpotent": "periodic",
}


def find(catalogue: Catalogue, top: Path) -> tuple[list[tuple[str, str, Path]], list[Path]]:
	"""(algebra, property, file) for each draft, and the files that fit nowhere."""
	by_symbol = {s["symbol"]: slug for slug, s in catalogue.structures.items()}
	by_symbol["𝔽ₙ"] = "zmod"  # what the drafts called ℤ/nℤ
	found, lost = [], []
	for path in sorted(p for p in top.rglob("*") if p.is_file() and p.suffix != ".md"):
		folder, set_symbol, algebra = path.relative_to(top).parts[:3]
		kind, structure = KINDS.get(folder, ""), by_symbol.get(set_symbol, "")
		sign = re.fullmatch(r".*?\{(.*)\}", algebra)
		name = path.name.removesuffix(".lean").lower().replace("_", "-")
		prop = NAMES.get(name, name)
		try:
			operation = find_operation(catalogue, kind, structure, symbol(sign[1].replace("-", "−")) if sign else "", str(path))
		except DataError:
			operation = ""
		key = f"{kind}/{structure}/{operation}"
		if key in catalogue.algebras and f"{kind}/{prop}" in catalogue.properties:
			found.append((key, prop, path))
		else:
			lost.append(path)
	return found, lost
