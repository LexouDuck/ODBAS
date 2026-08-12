#!/usr/bin/env python3
"""
ODBAS TSV importer.

Parses the four PropertyTable_*.tsv files and produces:
  - csv/*.csv          normalized node & relationship tables (for your own tooling
                       or neo4j LOAD CSV)
  - seed.cypher        self-contained MERGE script (run after schema.cypher)
  - review_needed.tsv  cells whose meaning the parser could not fully determine

Table layout assumed (as in the uploaded files):
  row 0: structure symbols (spanning several columns), col0 = quantifier header
  row 1: operation symbols per column; col0 = 'Property', col1 = 'Formal definition'
  rows 2+: property name (col0, alternatives separated by ' | '),
           formal definition (col1), then one cell per (structure, operation).

Cell grammar:
  'o'          -> holds            'x'  -> fails
  '~'          -> partial          '?'  -> unknown
  '-' / '−'    -> not_applicable
  '<st> : txt' -> status + annotation (witness / counterexample / condition)
  anything else -> status 'conditional', raw text kept, row sent to review file.
  (In the unary table, 'x' inside expressions like 'x = 0' is the VARIABLE x
   from the definition, not a false-marker — hence the conservative fallback.)
"""

import csv
import re
import sys
import unicodedata
from pathlib import Path

import pandas as pd

UPLOADS = Path("/mnt/user-data/uploads")
OUT = Path(__file__).resolve().parent
CSV_DIR = OUT / "csv"
CSV_DIR.mkdir(exist_ok=True)

TABLES = {
    "PropertyTable_Endorelations.tsv":     ("endorelation", 2),
    "PropertyTable_Operations-Unary.tsv":  ("unary",        1),
    "PropertyTable_Operations-Binary.tsv": ("binary",       2),
    "PropertyTable_Operations-N-ary.tsv":  ("n-ary",        None),  # arity parametric
}

# ---------------------------------------------------------------------------
# Curated metadata (extend freely). Unknown symbols fall back to symbol-as-name.
# ---------------------------------------------------------------------------

STRUCTURE_META = {
    "∅":     dict(name="Empty set",        kind="set", cardinality="0"),
    "{∗}":   dict(name="Singleton",        kind="set", cardinality="1"),
    "𝔹":     dict(name="Booleans",         kind="set", cardinality="2"),
    "ℕ":     dict(name="Natural numbers",  kind="set", cardinality="countably inf"),
    "ℤ":     dict(name="Integers",         kind="set", cardinality="countably inf"),
    "ℚ":     dict(name="Rational numbers", kind="set", cardinality="countably inf"),
    "ℝ":     dict(name="Real numbers",     kind="set", cardinality="uncountably inf"),
    "ℂ":     dict(name="Complex numbers",  kind="set", cardinality="uncountably inf"),
    "ℍ":     dict(name="Quaternions",      kind="set", cardinality="uncountably inf"),
    "𝕆":     dict(name="Octonions",        kind="set", cardinality="uncountably inf"),
    "𝕊":     dict(name="Sedenions",        kind="set", cardinality="uncountably inf"),
    "ℕ*":    dict(name="Nonzero natural numbers",  kind="set", cardinality="countably inf"),
    "ℤ*":    dict(name="Nonzero integers",         kind="set", cardinality="countably inf"),
    "ℚ*":    dict(name="Nonzero rational numbers", kind="set", cardinality="countably inf"),
    "ℝ*":    dict(name="Nonzero real numbers",     kind="set", cardinality="uncountably inf"),
    "ℂ*":    dict(name="Nonzero complex numbers",  kind="set", cardinality="uncountably inf"),
    "ℍ*":    dict(name="Nonzero quaternions",      kind="set", cardinality="uncountably inf"),
    "𝕆*":    dict(name="Nonzero octonions",        kind="set", cardinality="uncountably inf"),
    "𝕊*":    dict(name="Nonzero sedenions",        kind="set", cardinality="uncountably inf"),
    "[0;1]":  dict(name="Unit interval [0,1]",      kind="set", cardinality="uncountably inf"),
    "[-1;1]": dict(name="Interval [-1,1]",          kind="set", cardinality="uncountably inf"),
    "𝔽ₚ":    dict(name="Prime field 𝔽ₚ",  kind="set", cardinality=None,
                  description="Finite field of prime order p (parametric family)."),
    "𝔽ₙ":    dict(name="Finite field 𝔽ₙ", kind="set", cardinality=None,
                  description="Finite field / ring of order n — TODO confirm intended meaning."),
    "ℤₚ":    dict(name="p-adic integers",  kind="set", cardinality="uncountably inf"),
    "ℚₚ":    dict(name="p-adic numbers",   kind="set", cardinality="uncountably inf"),
    "Sₙ":    dict(name="Symmetric group Sₙ",   kind="set", cardinality=None),
    "Aₙ":    dict(name="Alternating group Aₙ", kind="set", cardinality=None),
    "Cₙ":    dict(name="Cyclic group Cₙ",      kind="set", cardinality=None),
    "D₂ₙ":   dict(name="Dihedral group D₂ₙ",   kind="set", cardinality=None),
    "Q₄ₙ":   dict(name="Dicyclic group Q₄ₙ",   kind="set", cardinality=None),
    "𝕊¹":    dict(name="Circle group",          kind="set", cardinality="uncountably inf"),
    "Σ₁*":   dict(name="Strings over a 1-letter alphabet", kind="set", cardinality="countably inf"),
    "Σ₂*":   dict(name="Strings over a 2-letter alphabet", kind="set", cardinality="countably inf"),
    "Σ₃*":   dict(name="Strings over a 3-letter alphabet", kind="set", cardinality="countably inf"),
    "Σₙ*":   dict(name="Strings over an n-letter alphabet", kind="set", cardinality="countably inf"),
    "Σ∞*":   dict(name="Strings over an infinite alphabet", kind="set", cardinality=None),
    "ℝⁿ":    dict(name="Real vectors ℝⁿ",   kind="set", cardinality="uncountably inf"),
    "ℝᵐˣⁿ":  dict(name="Real matrices ℝᵐˣⁿ", kind="set", cardinality="uncountably inf"),
    "ℝᵐˣⁿˣᵒ": dict(name="Real order-3 tensors", kind="set", cardinality="uncountably inf"),
    "ℝⁱ¹ˣ···ˣⁱⁿ": dict(name="Real order-n tensors", kind="set", cardinality="uncountably inf"),
}

# Operation names by (kind, symbol); unknown symbols keep the symbol as name.
OPERATION_META = {
    ("binary", "∧"): "Logical AND",   ("binary", "⊼"): "NAND",
    ("binary", "∨"): "Logical OR",    ("binary", "⊽"): "NOR",
    ("binary", "⊻"): "XOR",           ("binary", "⇔"): "Biconditional (XNOR)",
    ("binary", "⇒"): "Implication",   ("binary", "⇐"): "Converse implication",
    ("binary", "⤃"): "Nonimplication",("binary", "⤂"): "Converse nonimplication",
    ("binary", "⊤"): "Constant true", ("binary", "⊥"): "Constant false",
    ("binary", "+"): "Addition",      ("binary", "−"): "Subtraction",
    ("binary", "×"): "Multiplication",("binary", "÷"): "Division",
    ("binary", "^"): "Exponentiation",("binary", "√"): "Root",
    ("binary", "𝑚𝑜𝑑"): "Modulo",     ("binary", "𝑚𝑖𝑛"): "Minimum",
    ("binary", "𝑚𝑎𝑥"): "Maximum",    ("binary", "𝑔𝑐𝑑"): "Greatest common divisor",
    ("binary", "𝑙𝑐𝑚"): "Least common multiple",
    ("binary", "∩"): "Intersection",  ("binary", "∪"): "Union",
    ("binary", "∖"): "Set difference",("binary", "⊔"): "Disjoint union",
    ("binary", "▵"): "Symmetric difference", ("binary", "·"): "Trivial operation",
    ("binary", "∘"): "Composition",   ("binary", "⋅"): "Concatenation / product",
    ("endorelation", "="): "Equality",       ("endorelation", "≠"): "Inequality",
    ("endorelation", "<"): "Less than",      ("endorelation", "≤"): "Less or equal",
    ("endorelation", ">"): "Greater than",   ("endorelation", "≥"): "Greater or equal",
    ("endorelation", "|"): "Divides",        ("endorelation", "∤"): "Does not divide",
    ("unary", "¬…"): "Negation (logical)",   ("unary", "𝑆"): "Successor",
    ("unary", "+…"): "Unary plus",           ("unary", "−…"): "Unary minus",
    ("unary", "|…|"): "Absolute value",      ("unary", "𝑠𝑔𝑛"): "Sign",
    ("unary", "…!"): "Factorial",            ("unary", "²√…"): "Square root",
    ("unary", "³√…"): "Cube root",           ("unary", "1/…"): "Reciprocal",
    ("n-ary", "∑"): "Sum (n-ary)",           ("n-ary", "∏"): "Product (n-ary)",
    ("n-ary", "⋀"): "Conjunction (n-ary)",   ("n-ary", "⋁"): "Disjunction (n-ary)",
    ("n-ary", "⋂"): "Intersection (n-ary)",  ("n-ary", "⋃"): "Union (n-ary)",
    ("n-ary", "∐"): "Disjoint union (n-ary)",
}

DEFAULT_OP_NAME = {
    "endorelation": "Unique relation on ∅",
    "unary":        "Empty function",
    "binary":       "Empty operation",
    "n-ary":        "Empty operation (n-ary)",
}

# Composite properties: name -> the properties they REQUIRE (must exist in the
# same table). Curated, standard definitions — edit/extend as you see fit.
COMPOSITES = {
    "binary": {
        "magma": ["closed"],
        "commutative magma": ["magma", "commutative"],
        "unital magma": ["magma", "unital"],
        "commutative unital magma": ["unital magma", "commutative"],
        "semigroup": ["magma", "associative"],
        "commutative semigroup": ["semigroup", "commutative"],
        "monoid": ["semigroup", "unital"],
        "commutative monoid": ["monoid", "commutative"],
        "group": ["monoid", "inversible"],
        "commutative group": ["group", "commutative"],
        "quasigroup": ["magma", "divisible"],
        "commutative quasigroup": ["quasigroup", "commutative"],
        "associative quasigroup": ["quasigroup", "associative"],
        "commutative-associative quasigroup": ["associative quasigroup", "commutative"],
        "loop": ["quasigroup", "unital"],
        "commutative loop": ["loop", "commutative"],
        "commutative groupoid": ["groupoid", "commutative"],
        # left as structural markers without REQUIRES (definitions vary):
        "partial magma": [], "semigroupoid": [], "small category": [], "groupoid": [],
    },
    "endorelation": {
        "preorder": ["reflexive", "transitive"],
        "equivalence": ["preorder", "symmetric"],
        "tolerance": ["reflexive", "symmetric"],
        "partial order": ["preorder", "anti-symmetric"],
        "strict partial order": ["anti-reflexive", "transitive"],
        "total order": ["partial order", "complete"],
        "well-order": ["total order", "well-founded"],
        "function": ["left-total", "right-unique"],
        "injection": ["function", "left-unique"],
        "surjection": ["function", "right-total"],
        "bijection": ["injection", "surjection"],
        "bounded": ["lower-bounded", "upper-bounded"],
        # markers without curated REQUIRES yet:
        "congruence": [], "strict weak order": [], "weak order": [],
        "semiorder": [], "well-quasi-order": [], "well-partial-order": [],
        "prewellordering": [], "one-to-one": [], "one-to-many": [],
        "many-to-one": [], "many-to-many": [],
    },
    "unary": {"bijective": ["injective", "surjective"],
              "monotonic": ["increasing"],  # placeholder-free? no: monotonic = increasing OR decreasing — remove
              },
    "n-ary": {},
}
# 'monotonic' is a disjunction, not a conjunction — REQUIRES would be wrong:
COMPOSITES["unary"].pop("monotonic")

# Two-sided property IMPLIES its one-sided variants (when both exist in table).
TWO_SIDED = ["unital", "inversible", "cancellative", "absorbant", "zeropotent",
             "unar", "autodistributive", "alternative", "semimedial",
             "anticommutative", "divisible"]

# A few safe theorem-level implications.
EXTRA_IMPLIES = {
    "binary": [("associative", "flexible")],
    "endorelation": [("asymmetric", "anti-reflexive"),
                     ("asymmetric", "anti-symmetric")],
    "unary": [], "n-ary": [],
}

EMBEDS = [("ℕ", "ℤ"), ("ℤ", "ℚ"), ("ℚ", "ℝ"), ("ℝ", "ℂ"), ("ℂ", "ℍ"),
          ("ℍ", "𝕆"), ("𝕆", "𝕊"), ("ℕ*", "ℕ"), ("ℤ*", "ℤ"), ("ℚ*", "ℚ"),
          ("ℝ*", "ℝ"), ("ℂ*", "ℂ"), ("[0;1]", "ℝ"), ("[-1;1]", "ℝ"),
          ("ℤₚ", "ℚₚ"), ("Aₙ", "Sₙ"), ("Cₙ", "Sₙ")]

STATUS = {"o": "holds", "x": "fails", "~": "partial", "?": "unknown"}
CELL_RE = re.compile(r"^([ox~?])\s*[:：]\s*(.+)$")
NA = {"-", "−", "–"}


def slug(text: str) -> str:
    """Stable, collision-free key. ASCII alphanumerics pass through; every other
    character becomes its codepoint (no NFKC — it would fold ℝ into R, colliding
    with the distinct structure 'R')."""
    out = []
    for ch in text.strip():
        if ch.isascii() and ch.isalnum():
            out.append(ch.lower())
        elif ch in " -_|/":
            out.append("-")
        else:
            out.append(f"u{ord(ch):x}")
    s = re.sub(r"-+", "-", "".join(out)).strip("-")
    return s or "blank"


def parse_cell(raw: str):
    v = raw.strip()
    if not v:
        return None
    if v in NA:
        return ("not_applicable", "", False)
    if v in STATUS:
        return (STATUS[v], "", False)
    m = CELL_RE.match(v)
    if m:
        return (STATUS[m.group(1)], m.group(2).strip(), False)
    # e.g. 'x = 0' where x is the bound variable — meaning is conditional
    return ("conditional", v, True)


def main():
    structures, operations, properties = {}, {}, {}
    interpretations, assertions, definitions = {}, [], {}
    review = []
    requires_edges, implies_edges = [], []

    for fname, (kind, arity) in TABLES.items():
        df = pd.read_csv(UPLOADS / fname, sep="\t", header=None, dtype=str)
        r0, r1 = df.iloc[0], df.iloc[1]

        # ---- columns: (structure symbol, operation symbol) --------------------
        cols = []  # (col_index, struct_symbol, op_symbol)
        cur = None
        for c in range(2, df.shape[1]):
            s, op = r0.get(c), r1.get(c)
            if pd.notna(s) and str(s).strip():
                cur = str(s).strip()
            has_data = df.iloc[2:, c].notna().any()
            if (pd.isna(op) or not str(op).strip()) and not has_data:
                continue  # separator column
            if cur is None:
                continue
            op_sym = str(op).strip() if pd.notna(op) and str(op).strip() else None
            cols.append((c, cur, op_sym))

        # ---- register structures / operations / interpretations ---------------
        for c, s_sym, op_sym in cols:
            skey = f"struct-{slug(s_sym)}"
            if skey not in structures:
                meta = STRUCTURE_META.get(s_sym, {})
                structures[skey] = dict(
                    key=skey, symbol=s_sym,
                    name=meta.get("name", s_sym),
                    kind=meta.get("kind", "set"),
                    cardinality=meta.get("cardinality"),
                    description=meta.get("description", ""),
                )
            disp = op_sym or DEFAULT_OP_NAME[kind]
            okey = f"op-{kind}-{slug(disp)}"
            if okey not in operations:
                operations[okey] = dict(
                    key=okey, symbol=op_sym or "",
                    name=OPERATION_META.get((kind, op_sym), disp) if op_sym else DEFAULT_OP_NAME[kind],
                    operation_kind=kind, arity=arity,
                )
            ikey = f"i-{slug(s_sym)}-{kind}-{slug(disp)}"
            interpretations[ikey] = dict(
                key=ikey, structure_key=skey, operation_key=okey,
                name=f"{disp} on {s_sym}", source_table=fname,
            )

        # ---- rows: properties + assertions -------------------------------------
        comp = COMPOSITES[kind]
        prop_key_by_name = {}
        for r in range(2, df.shape[0]):
            raw_name = df.iat[r, 0]
            if pd.isna(raw_name) or not str(raw_name).strip():
                continue
            raw_name = str(raw_name).strip()
            uncertain = raw_name.endswith("?")
            base = raw_name.rstrip("? ").strip()
            names = [n.strip() for n in base.split("|") if n.strip()]
            primary = names[0]
            pkey = f"prop-{kind}-{slug(primary)}"
            prop_key_by_name[primary] = pkey
            formal = df.iat[r, 1]
            formal = str(formal).strip() if pd.notna(formal) else ""
            is_comp = primary in comp
            if pkey not in properties:
                properties[pkey] = dict(
                    key=pkey, name=primary, names=names,
                    operation_kind=kind,
                    property_kind="composite" if is_comp else "axiom",
                    name_uncertain=uncertain, description="",
                )
            if formal and formal not in {"?", "-"}:
                dkey = f"def-{pkey}"
                definitions[dkey] = dict(
                    key=dkey, owner_key=pkey, language="math",
                    definition=formal, name=f"Definition of {primary} ({kind})",
                )

            for c, s_sym, op_sym in cols:
                raw = df.iat[r, c]
                if pd.isna(raw):
                    continue
                parsed = parse_cell(str(raw))
                if parsed is None:
                    continue
                status, annot, needs_review = parsed
                disp = op_sym or DEFAULT_OP_NAME[kind]
                ikey = f"i-{slug(s_sym)}-{kind}-{slug(disp)}"
                akey = f"a-{ikey}-{slug(primary)}"
                assertions.append(dict(
                    key=akey, interpretation_key=ikey, property_key=pkey,
                    status=status, annotation=annot, raw=str(raw).strip(),
                    source_table=fname,
                ))
                if needs_review:
                    review.append((fname, s_sym, disp, primary, str(raw).strip()))

        # ---- curated REQUIRES / IMPLIES edges ----------------------------------
        for comp_name, reqs in comp.items():
            if comp_name not in prop_key_by_name:
                continue
            for req in reqs:
                if req in prop_key_by_name:
                    requires_edges.append((prop_key_by_name[comp_name],
                                           prop_key_by_name[req]))
        for two in TWO_SIDED:
            for side in ("left", "right"):
                a, b = two, f"{side}-{two}"
                if a in prop_key_by_name and b in prop_key_by_name:
                    implies_edges.append((prop_key_by_name[a], prop_key_by_name[b]))
        for a, b in EXTRA_IMPLIES[kind]:
            if a in prop_key_by_name and b in prop_key_by_name:
                implies_edges.append((prop_key_by_name[a], prop_key_by_name[b]))

    # ---- EMBEDS_IN edges ---------------------------------------------------------
    embeds = []
    skeys = {v["symbol"]: k for k, v in structures.items()}
    for a, b in EMBEDS:
        if a in skeys and b in skeys:
            embeds.append((skeys[a], skeys[b]))

    # ================= write CSVs ==================================================
    def write_csv(name, rows, fields):
        with open(CSV_DIR / name, "w", newline="") as f:
            w = csv.DictWriter(f, fieldnames=fields)
            w.writeheader()
            for row in rows:
                w.writerow({k: (";".join(v) if isinstance(v, list) else
                                ("" if v is None else v)) for k, v in row.items()
                            if k in fields})

    write_csv("structures.csv", structures.values(),
              ["key", "symbol", "name", "kind", "cardinality", "description"])
    write_csv("operations.csv", operations.values(),
              ["key", "symbol", "name", "operation_kind", "arity"])
    write_csv("properties.csv", properties.values(),
              ["key", "name", "names", "operation_kind", "property_kind",
               "name_uncertain", "description"])
    write_csv("interpretations.csv", interpretations.values(),
              ["key", "structure_key", "operation_key", "name", "source_table"])
    write_csv("assertions.csv", assertions,
              ["key", "interpretation_key", "property_key", "status",
               "annotation", "raw", "source_table"])
    write_csv("definitions.csv", definitions.values(),
              ["key", "owner_key", "language", "definition", "name"])
    with open(CSV_DIR / "property_requires.csv", "w", newline="") as f:
        w = csv.writer(f); w.writerow(["from_key", "to_key"]); w.writerows(requires_edges)
    with open(CSV_DIR / "property_implies.csv", "w", newline="") as f:
        w = csv.writer(f); w.writerow(["from_key", "to_key"]); w.writerows(implies_edges)
    with open(CSV_DIR / "structure_embeds.csv", "w", newline="") as f:
        w = csv.writer(f); w.writerow(["from_key", "to_key"]); w.writerows(embeds)

    with open(OUT / "review_needed.tsv", "w") as f:
        f.write("table\tstructure\toperation\tproperty\traw_cell\n")
        for row in review:
            f.write("\t".join(row) + "\n")

    # ================= write seed.cypher ===========================================
    def q(s):
        if s is None:
            return "null"
        return "'" + str(s).replace("\\", "\\\\").replace("'", "\\'") + "'"

    def qlist(lst):
        return "[" + ", ".join(q(x) for x in lst) + "]"

    lines = ["// ODBAS seed data — generated by import_tsv.py",
             "// Run AFTER schema.cypher.", ""]

    for s in structures.values():
        lines.append(
            f"MERGE (n:Structure {{key: {q(s['key'])}}}) SET n.name = {q(s['name'])}, "
            f"n.symbol = {q(s['symbol'])}, n.kind = {q(s['kind'])}, "
            f"n.cardinality = {q(s['cardinality'])}, n.description = {q(s['description'])}, "
            f"n.updated = datetime();")
    for o in operations.values():
        arity = o["arity"] if o["arity"] is not None else "null"
        lines.append(
            f"MERGE (n:Operation {{key: {q(o['key'])}}}) SET n.name = {q(o['name'])}, "
            f"n.symbol = {q(o['symbol'])}, n.operation_kind = {q(o['operation_kind'])}, "
            f"n.arity = {arity}, n.updated = datetime();")
    for p in properties.values():
        lines.append(
            f"MERGE (n:Property {{key: {q(p['key'])}}}) SET n.name = {q(p['name'])}, "
            f"n.names = {qlist(p['names'])}, n.operation_kind = {q(p['operation_kind'])}, "
            f"n.property_kind = {q(p['property_kind'])}, "
            f"n.name_uncertain = {'true' if p['name_uncertain'] else 'false'}, "
            f"n.updated = datetime();")
    for d in definitions.values():
        lines.append(
            f"MERGE (n:Definition {{key: {q(d['key'])}}}) SET n.name = {q(d['name'])}, "
            f"n.language = 'math', n.definition = {q(d['definition'])}, n.updated = datetime();")
        lines.append(
            f"MATCH (p:Property {{key: {q(d['owner_key'])}}}), (d:Definition {{key: {q(d['key'])}}}) "
            f"MERGE (p)-[:HAS_DEFINITION]->(d);")
    for i in interpretations.values():
        lines.append(
            f"MERGE (n:Interpretation {{key: {q(i['key'])}}}) SET n.name = {q(i['name'])}, "
            f"n.source_table = {q(i['source_table'])}, n.updated = datetime();")
        lines.append(
            f"MATCH (s:Structure {{key: {q(i['structure_key'])}}}), "
            f"(i:Interpretation {{key: {q(i['key'])}}}) MERGE (s)-[:HAS_OPERATION]->(i);")
        lines.append(
            f"MATCH (i:Interpretation {{key: {q(i['key'])}}}), "
            f"(o:Operation {{key: {q(i['operation_key'])}}}) MERGE (i)-[:OF_OPERATION]->(o);")
    for a in assertions:
        lines.append(
            f"MERGE (n:Assertion {{key: {q(a['key'])}}}) SET n.status = {q(a['status'])}, "
            f"n.annotation = {q(a['annotation'])}, n.raw = {q(a['raw'])}, "
            f"n.source_table = {q(a['source_table'])}, n.updated = datetime();")
        lines.append(
            f"MATCH (a:Assertion {{key: {q(a['key'])}}}), "
            f"(i:Interpretation {{key: {q(a['interpretation_key'])}}}) MERGE (a)-[:ABOUT]->(i);")
        lines.append(
            f"MATCH (a:Assertion {{key: {q(a['key'])}}}), "
            f"(p:Property {{key: {q(a['property_key'])}}}) MERGE (a)-[:ASSERTS]->(p);")
    for x, y in requires_edges:
        lines.append(f"MATCH (a:Property {{key: {q(x)}}}), (b:Property {{key: {q(y)}}}) "
                     f"MERGE (a)-[:REQUIRES]->(b);")
    for x, y in implies_edges:
        lines.append(f"MATCH (a:Property {{key: {q(x)}}}), (b:Property {{key: {q(y)}}}) "
                     f"MERGE (a)-[:IMPLIES]->(b);")
    for x, y in embeds:
        lines.append(f"MATCH (a:Structure {{key: {q(x)}}}), (b:Structure {{key: {q(y)}}}) "
                     f"MERGE (a)-[:EMBEDS_IN]->(b);")

    (OUT / "seed.cypher").write_text("\n".join(lines) + "\n", encoding="utf-8")

    print(f"structures:      {len(structures)}")
    print(f"operations:      {len(operations)}")
    print(f"properties:      {len(properties)}")
    print(f"interpretations: {len(interpretations)}")
    print(f"assertions:      {len(assertions)}")
    print(f"definitions:     {len(definitions)}")
    print(f"REQUIRES edges:  {len(requires_edges)}")
    print(f"IMPLIES edges:   {len(implies_edges)}")
    print(f"EMBEDS edges:    {len(embeds)}")
    print(f"cells needing manual review: {len(review)}")
    from collections import Counter
    print("assertion statuses:", dict(Counter(a['status'] for a in assertions)))


if __name__ == "__main__":
    sys.exit(main())
