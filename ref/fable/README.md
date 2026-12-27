# ODBAS — Online DataBase of Algebraic Structures

Neo4j database generated from the four `PropertyTable_*.tsv` files.

## Contents

| File | Purpose |
|---|---|
| `schema.cypher` | Constraints + indexes. Run first. |
| `seed.cypher` | All data as idempotent `MERGE` statements (safe to re-run). |
| `import_tsv.py` | The TSV parser that generated everything. Re-run after editing your tables. |
| `csv/*.csv` | The same data, normalized — for `neo4j-admin import`, spreadsheets, or other tooling. |
| `review_needed.tsv` | 123 cells whose meaning the parser would not guess (see below). |
| `database-schema.v2.ts` | Revised version of your pseudo-schema with commented changes. |

## Loading into Neo4j

With a running Neo4j 5.x instance (Desktop, Docker, or Aura):

```bash
cypher-shell -u neo4j -p <password> -f schema.cypher
cypher-shell -u neo4j -p <password> -f seed.cypher
```

Docker one-liner for a fresh local instance:

```bash
docker run -d --name odbas -p 7474:7474 -p 7687:7687 \
  -e NEO4J_AUTH=neo4j/odbas-dev-password neo4j:5
docker cp schema.cypher odbas:/tmp/ && docker cp seed.cypher odbas:/tmp/
docker exec odbas cypher-shell -u neo4j -p odbas-dev-password -f /tmp/schema.cypher
docker exec odbas cypher-shell -u neo4j -p odbas-dev-password -f /tmp/seed.cypher
```

## The graph model

```
(Structure)-[:HAS_OPERATION]->(Interpretation)-[:OF_OPERATION]->(Operation)
(Assertion)-[:ABOUT]->(Interpretation)
(Assertion)-[:ASSERTS]->(Property)
(Assertion)-[:PROVED_BY]->(Proof)-[:DEPENDS_ON]->(Proof)
(Property)-[:REQUIRES]->(Property)      composite -> its defining axioms
(Property)-[:IMPLIES]->(Property)       theorem-level implication
(Structure)-[:EMBEDS_IN]->(Structure)   ℕ ↪ ℤ ↪ ℚ ↪ ℝ ↪ ℂ ↪ ℍ ↪ 𝕆 ↪ 𝕊, Aₙ ↪ Sₙ, …
(anything)-[:HAS_DEFINITION]->(Definition)
```

One TSV **column** = one `Interpretation` ("+ on ℕ"). One TSV **cell** = one
`Assertion` with `status` ∈ holds | fails | partial | conditional | unknown |
not_applicable, plus `annotation` (your `o : 1`, `x : a=0` refinements) and
`raw` (the untouched cell, so nothing is ever lost in translation).

Current contents: **45 structures, 134 operations, 164 properties,
408 interpretations, 4 117 assertions, 155 formal definitions**, plus 59
curated `REQUIRES` edges, 25 `IMPLIES` edges and 17 `EMBEDS_IN` edges.

## Example queries

Everything true about (ℕ, +):

```cypher
MATCH (s:Structure {symbol:'ℕ'})-[:HAS_OPERATION]->(i)-[:OF_OPERATION]->(o {symbol:'+'}),
      (a:Assertion)-[:ABOUT]->(i), (a)-[:ASSERTS]->(p)
WHERE a.status = 'holds'
RETURN p.name, a.annotation ORDER BY p.name;
```

Which interpretations are groups? (uses stored composite rows)

```cypher
MATCH (a:Assertion {status:'holds'})-[:ASSERTS]->(:Property {name:'group'}),
      (a)-[:ABOUT]->(i)<-[:HAS_OPERATION]-(s)
RETURN s.symbol, i.name;
```

Cross-check a stored composite against its axioms — the killer feature. This
finds every interpretation claimed to be a monoid where some required axiom is
*not* recorded as holding (data-entry errors and gaps surface immediately):

```cypher
MATCH (comp:Property {name:'monoid'})-[:REQUIRES*1..]->(ax:Property {property_kind:'axiom'}),
      (a:Assertion {status:'holds'})-[:ASSERTS]->(comp), (a)-[:ABOUT]->(i)
WHERE NOT EXISTS {
  MATCH (b:Assertion {status:'holds'})-[:ASSERTS]->(ax), (b)-[:ABOUT]->(i)
}
RETURN i.name, ax.name AS missing_axiom;
```

Where does associativity first break in the Cayley–Dickson chain?

```cypher
MATCH p = (a:Structure)-[:EMBEDS_IN*0..]->(b:Structure {symbol:'𝕊'})
MATCH (a)-[:HAS_OPERATION]->(i)-[:OF_OPERATION]->(:Operation {symbol:'×'}),
      (x:Assertion)-[:ABOUT]->(i), (x)-[:ASSERTS]->(:Property {name:'associative'})
RETURN a.symbol, x.status ORDER BY length(p) DESC;
```

Full-text search:

```cypher
CALL db.index.fulltext.queryNodes('odbas_search', 'cancellative') YIELD node, score
RETURN labels(node), node.name, score LIMIT 10;
```

## Cell grammar the importer understood

| Cell | status | annotation |
|---|---|---|
| `o` / `x` / `~` / `?` / `-` | holds / fails / partial / unknown / not_applicable | |
| `o : 1` | holds | `1` (witness — here the identity element) |
| `x : a=0` | fails | `a=0` (counterexample/condition) |
| `~ : 1/a, a≠0` | partial | `1/a, a≠0` |
| anything else, e.g. `x = 0`, `o ∈ ℤ` | **conditional** | full raw text |

The last row is deliberate caution: in the unary table, `x` in `x = 0` is the
**bound variable** from your definitions (`∃(x ∈ S), f(x) = x`), not a
false-marker — `identity: x ∉ ℤ` presumably means "f(x) = x fails exactly off
ℤ". Rather than guess, the importer stored these 123 cells with
`status: 'conditional'` and listed them in `review_needed.tsv`. If you confirm
the intended semantics (e.g. "these all mean *partial*, condition attached"),
one small change in `parse_cell()` reclassifies them on the next import.

Also flagged for you rather than guessed:

- Structures `𝔻`, `R`, `Oℝ²`, `Hℝ²`, `𝔽ₙ` — I couldn't determine the intended
  meaning from symbol alone, so their nodes carry the symbol as name. Fill in
  `STRUCTURE_META` in `import_tsv.py` and re-run.
- Binary boolean operations `⊢ ⊬ ⊣ ⌿|` — left with symbol-as-name.
- Property names ending in `?` in your tables (`orderable ?`, …) are imported
  with `name_uncertain: true`.

## Curated knowledge added on top of your tables

`REQUIRES` edges for the composite rows use the standard textbook definitions
(semigroup = magma + associative; monoid = semigroup + unital; group = monoid +
inversible; loop = quasigroup + unital; equivalence = preorder + symmetric;
partial order = preorder + antisymmetric; …). `IMPLIES` edges cover the safe
cases: every two-sided property implies its left/right variants, associative ⇒
flexible, asymmetric ⇒ irreflexive and antisymmetric. All of these live in
plainly-labeled dicts at the top of `import_tsv.py` — audit and extend them; a
few composites whose definitions vary in the literature (semiorder,
well-quasi-order, congruence, …) were left without `REQUIRES` on purpose.

## Where your Lean proofs plug in

The schema is ready for them: create `(:Proof {language:'lean', proof: …})`
nodes and link `(:Assertion)-[:PROVED_BY]->(:Proof)`, with
`[:DEPENDS_ON]` edges between proofs. The natural key to join on is the
assertion key, which is deterministic:
`a-i-<structure-slug>-<kind>-<op-slug>-<property-slug>`. If your Lean files
are named or annotated per table cell, a small script can auto-link the whole
corpus; happy to write that one next if you share a sample proof file.
