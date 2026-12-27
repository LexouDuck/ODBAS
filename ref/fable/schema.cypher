// ============================================================================
// ODBAS — Online DataBase of Algebraic Structures
// Neo4j schema: constraints & indexes
// Run this BEFORE seed.cypher:  cypher-shell -f schema.cypher
// Requires Neo4j 5.x
// ============================================================================
//
// Graph model
// -----------
//   (:Structure)   a carrier set/class            e.g. ℕ, 𝔹, Sₙ
//   (:Operation)   an abstract operation/relation e.g. addition, ∧, =
//   (:Interpretation)  an operation *on* a structure, e.g. "+ on ℕ".
//                      This is the first-class (structure, operation) pair —
//                      one column of your TSV tables.
//   (:Property)    e.g. associative, reflexive; property_kind is 'axiom' or
//                  'composite' (composites like "monoid" REQUIRE other
//                  properties)
//   (:Assertion)   one cell of your tables: property × interpretation,
//                  with status ∈ {holds, fails, partial, conditional,
//                  unknown, not_applicable}, plus witness/condition text
//   (:Definition)  formal definition text (language: math|lean|rocq|agda)
//   (:Proof)       proof text (language: math|lean|rocq|agda)
//
// Relationships
// -------------
//   (s:Structure)-[:HAS_OPERATION]->(i:Interpretation)-[:OF_OPERATION]->(o:Operation)
//   (a:Assertion)-[:ABOUT]->(i:Interpretation)
//   (a:Assertion)-[:ASSERTS]->(p:Property)
//   (a:Assertion)-[:PROVED_BY]->(pr:Proof)
//   (pr:Proof)-[:DEPENDS_ON]->(pr2:Proof)
//   (x)-[:HAS_DEFINITION]->(d:Definition)          x ∈ Structure|Operation|Property
//   (p1:Property)-[:REQUIRES]->(p2:Property)       composite → its defining axioms
//   (p1:Property)-[:IMPLIES]->(p2:Property)        theorem-level implication
//   (s1:Structure)-[:EMBEDS_IN]->(s2:Structure)    e.g. ℕ ↪ ℤ ↪ ℚ ↪ ℝ
//
// ============================================================================

// --- Uniqueness constraints (also create backing indexes) -------------------
CREATE CONSTRAINT structure_key      IF NOT EXISTS FOR (n:Structure)      REQUIRE n.key IS UNIQUE;
CREATE CONSTRAINT operation_key      IF NOT EXISTS FOR (n:Operation)      REQUIRE n.key IS UNIQUE;
CREATE CONSTRAINT property_key       IF NOT EXISTS FOR (n:Property)       REQUIRE n.key IS UNIQUE;
CREATE CONSTRAINT interpretation_key IF NOT EXISTS FOR (n:Interpretation) REQUIRE n.key IS UNIQUE;
CREATE CONSTRAINT assertion_key      IF NOT EXISTS FOR (n:Assertion)      REQUIRE n.key IS UNIQUE;
CREATE CONSTRAINT definition_key     IF NOT EXISTS FOR (n:Definition)     REQUIRE n.key IS UNIQUE;
CREATE CONSTRAINT proof_key          IF NOT EXISTS FOR (n:Proof)          REQUIRE n.key IS UNIQUE;

// --- Required-property constraints ------------------------------------------
CREATE CONSTRAINT structure_name  IF NOT EXISTS FOR (n:Structure) REQUIRE n.name IS NOT NULL;
CREATE CONSTRAINT operation_name  IF NOT EXISTS FOR (n:Operation) REQUIRE n.name IS NOT NULL;
CREATE CONSTRAINT property_name   IF NOT EXISTS FOR (n:Property)  REQUIRE n.name IS NOT NULL;
CREATE CONSTRAINT assertion_state IF NOT EXISTS FOR (n:Assertion) REQUIRE n.status IS NOT NULL;

// --- Lookup indexes -----------------------------------------------------------
CREATE INDEX structure_by_name   IF NOT EXISTS FOR (n:Structure) ON (n.name);
CREATE INDEX operation_by_name   IF NOT EXISTS FOR (n:Operation) ON (n.name);
CREATE INDEX property_by_name    IF NOT EXISTS FOR (n:Property)  ON (n.name);
CREATE INDEX property_by_kind    IF NOT EXISTS FOR (n:Property)  ON (n.operation_kind);
CREATE INDEX assertion_by_status IF NOT EXISTS FOR (n:Assertion) ON (n.status);
CREATE INDEX proof_by_language   IF NOT EXISTS FOR (n:Proof)     ON (n.language);

// --- Full-text search over names/descriptions --------------------------------
CREATE FULLTEXT INDEX odbas_search IF NOT EXISTS
FOR (n:Structure|Operation|Property)
ON EACH [n.name, n.description];
