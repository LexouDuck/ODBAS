// ============================================================================
// ODBAS database schema, v2 — revised from database-schema.ts
// Changes from v1 are marked with  // [CHANGED] / [NEW]  comments.
// This is storage-agnostic pseudo-code; the Neo4j mapping is in schema.cypher.
// ============================================================================

type Structure = {
	id: id;
	created: timestamp;
	updated: timestamp;              // [CHANGED] comment said "date of creation" (copy-paste typo)
	key: string;                     // [NEW] stable, human-assignable unique key (slug) —
	                                 //       ids are DB-internal; keys survive re-imports,
	                                 //       merges, and appear in URLs (odbas.org/structure/<key>)
	name: string;
	names: list[string];
	symbol: string;                  // [NEW] primary math symbol (ℕ, 𝔹, Sₙ) — was buried in notations
	notations: list[string];
	description: string;
	link_wikipedia: string;
	link_mathworld: string;
	definitions: list[id<Definition>]; // [CHANGED] store ids, not embedded objects (your instinct was right)
	kind: "set"|"class";
	// [CHANGED] cardinality split into a machine-comparable field + exact notation.
	// A single enum can't encode ℵ₀ vs ℵ₁ vs 2^ℵ₀ vs "n! (parametric)" honestly.
	cardinality_class: null|"finite"|"countably_infinite"|"uncountable"|"proper_class"|"parametric";
	cardinality_finite: null|integer;   // when cardinality_class = finite
	cardinality_notation: null|string;  // exact value as math text: "ℵ₀", "2^ℵ₀", "n!", "𝔠"
	parameters: list[string];        // [NEW] for families like 𝔽ₚ, Sₙ, Cₙ: ["p prime"], ["n ∈ ℕ"]
};

type Operation = {
	id: id;
	created: timestamp;
	updated: timestamp;
	key: string;                     // [NEW]
	name: string;
	names: list[string];
	notations: list[string];
	description: string;
	see_also: list[id<Operation>];   // [CHANGED] typed ids instead of free strings
	link_wikipedia: string;
	link_mathworld: string;
	definitions: list[id<Definition>];
	operation_kind: "relation"|"endorelation"|"operation"; // [CHANGED] see note below
	arity: null|integer;             // [NEW] 1 = unary, 2 = binary, null = n-ary/variadic.
	                                 // "unary"/"binary"/"n-ary" were arity values hiding in an enum;
	                                 // an integer lets you add ternary ops without a schema change.
	                                 // Note: an endorelation is not an operation S×S→S but a subset
	                                 // of S×S — keeping them in one table is fine, but the kind
	                                 // should say *what sort of thing* it is, and arity says how many
	                                 // arguments. (endorelation ⇒ arity 2 on a single carrier.)
};

// [NEW] The missing entity. One column of your TSV tables is not a Structure and
// not an Operation — it is an operation AS INTERPRETED ON a structure ("+ on ℕ").
// It deserves to be first-class because per-interpretation data accumulates here:
// the local notation ({∗} writes its op "·"), the identity element, the Lean
// instance name, etc. Assertions attach here instead of carrying a
// (structure, operation) pair, which also prevents nonsense rows like
// (ℕ, matrix-multiplication).
type Interpretation = {
	id: id;
	created: timestamp;
	updated: timestamp;
	key: string;
	structure: id<Structure>;
	operation: id<Operation>;
	name: string;                    // display, e.g. "+ on ℕ"
	local_notation: null|string;     // symbol used on this structure, if different
	lean_instance: null|string;      // [NEW] e.g. "Nat.instAddNat" — links table to your Lean corpus
	identity_element: null|string;   // cached convenience, provable from assertions
	notes: string;
	// UNIQUE (structure, operation)
};

type Property = {
	id: id;
	created: timestamp;
	updated: timestamp;
	key: string;
	name: string;
	names: list[string];
	notations: list[string];
	description: string;
	link_wikipedia: string;
	link_mathworld: string;
	definitions: list[id<Definition>];
	operation_kind: "relation"|"endorelation"|"operation";
	arity: null|integer;             // [NEW] matches Operation.arity
	property_kind: "axiom"|"composite"; // [NEW] "associative" is an axiom; "monoid" is a
	                                    // composite — a named conjunction of axioms. Your binary
	                                    // table mixes both (rows 'magma'…'abelian group').
	                                    // Composites get REQUIRES edges to their axioms, so
	                                    // "is (ℕ,+) a monoid?" becomes a graph traversal and the
	                                    // stored answer can be cross-checked automatically.
};

// [NEW] Property-to-property edges (this is where a graph DB earns its keep):
//   REQUIRES: composite -> defining axiom      (monoid REQUIRES associative)
//   IMPLIES:  theorem-level implication        (asymmetric IMPLIES irreflexive),
//             each ideally carrying a proof id.
type PropertyEdge = {
	from: id<Property>;
	to: id<Property>;
	edge_kind: "requires"|"implies";
	proofs: list[id<Proof>];
};

type Definition = {
	id: id;
	created: timestamp;
	updated: timestamp;
	key: string;
	name: string;
	names: list[string];
	description: string;
	language: "math"|"lean"|"rocq"|"agda";
	definition: string;
	source: null|string;             // [NEW] attribution (textbook, mathlib path, URL)
};

type Proof = {
	id: id;
	created: timestamp;
	updated: timestamp;
	key: string;
	name: string;
	names: list[string];
	description: string;
	link_wikipedia: string;
	link_mathworld: string;
	language: "math"|"lean"|"rocq"|"agda";
	proof: string;
	depends: list[id<Proof>];        // [CHANGED] ids, not embedded Proof objects —
	                                 // embedding recursive objects duplicates the whole
	                                 // dependency DAG under every root
	verified: null|timestamp;        // [NEW] when this last type-checked (lean CI)
	source: null|string;             // [NEW] e.g. mathlib declaration name if upstreamed
};

// [CHANGED] Renamed StructureProperty -> Assertion; references Interpretation.
type Assertion = {
	id: id;
	created: timestamp;
	updated: timestamp;
	key: string;
	interpretation: id<Interpretation>; // [CHANGED] replaces separate structure+operation refs
	property: id<Property>;
	proofs: list[id<Proof>];
	// [CHANGED] value: boolean  is the biggest problem in v1. Your own tables
	// already contain five statuses plus free-text refinements:
	//   'o' 'x' '?' '~' '-'  and  'o : 1', 'x : a=0', '~ : 1/a, a≠0', 'x = 0' …
	status: "holds"|"fails"|"partial"|"conditional"|"unknown"|"not_applicable";
	witness: null|string;            // for holds: the witness ("identity element is 1")
	condition: null|string;          // for partial/conditional: where it holds ("a ≠ 0")
	counterexample: null|string;     // for fails: why ("fails at a = 0")
	notes: string;
	source: null|string;             // [NEW] provenance: which table/import/human
	// UNIQUE (interpretation, property) — v1 had no uniqueness rule, so the same
	// cell could be recorded twice with contradictory values.
};
