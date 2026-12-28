-- ODBAS database schema. The database is rebuilt from data/ and proofs/ on every change and
-- never edited, so rows have no history of their own (git has it) and ids are not stable:
-- link to things by slug.

PRAGMA page_size = 4096;
PRAGMA foreign_keys = ON;

CREATE TABLE meta (key TEXT PRIMARY KEY, value TEXT NOT NULL) WITHOUT ROWID;

------------------------------------------------------------------ the catalogue

-- The set or class that carries operations: ℕ, 𝔹, Sₙ…
CREATE TABLE structure (
	id                INTEGER PRIMARY KEY,
	slug              TEXT NOT NULL UNIQUE,
	symbol            TEXT NOT NULL UNIQUE,
	name              TEXT NOT NULL,
	description       TEXT,
	kind              TEXT NOT NULL CHECK (kind IN ('set', 'class')),
	cardinality       TEXT,           -- as written: "2", "ℵ₀", "2^ℵ₀", "n!"
	cardinality_class TEXT CHECK (cardinality_class IN ('finite', 'countable', 'continuum', 'larger', 'proper-class')),
	wikipedia         TEXT,           -- page title
	mathworld         TEXT,           -- page name
	todo              TEXT            -- what still needs confirming about this entry
);

-- An operation or relation in the abstract: addition, divisibility…
CREATE TABLE operation (
	id          INTEGER PRIMARY KEY,
	kind        TEXT NOT NULL CHECK (kind IN ('endorelation', 'unary', 'binary', 'nary')),
	slug        TEXT NOT NULL,
	symbol      TEXT NOT NULL,
	name        TEXT NOT NULL,
	description TEXT,
	wikipedia   TEXT,
	mathworld   TEXT,
	todo        TEXT,
	UNIQUE (kind, slug)
);

-- A structure together with its operation(s): (ℕ, +), (ℤ, +, ×, ≤). Properties are about these.
CREATE TABLE algebra (
	id           INTEGER PRIMARY KEY,
	slug         TEXT NOT NULL UNIQUE,   -- "binary/nat/add"
	kind         TEXT NOT NULL CHECK (kind IN ('endorelation', 'unary', 'binary', 'nary', 'pair', 'operation-order', 'pair-order')),
	structure_id INTEGER NOT NULL REFERENCES structure,
	symbol       TEXT NOT NULL,          -- "(ℕ, +)"
	truth_table  TEXT,                   -- "TFFF": its values for (T,T), (T,F), (F,T), (F,F), on 𝔹
	note         TEXT
);
CREATE INDEX algebra_by_structure ON algebra (structure_id);

CREATE TABLE algebra_operation (
	algebra_id   INTEGER NOT NULL REFERENCES algebra,
	position     INTEGER NOT NULL,       -- 1, 2 for a pair…
	operation_id INTEGER NOT NULL REFERENCES operation,
	PRIMARY KEY (algebra_id, position)
) WITHOUT ROWID;
CREATE INDEX algebra_by_operation ON algebra_operation (operation_id);

-- What the algebra is called in each proof language. Proofs are checked against this.
CREATE TABLE algebra_expression (
	algebra_id INTEGER NOT NULL REFERENCES algebra,
	language   TEXT NOT NULL CHECK (language IN ('lean', 'rocq', 'agda')),
	expression TEXT NOT NULL,
	PRIMARY KEY (algebra_id, language)
) WITHOUT ROWID;

CREATE TABLE property (
	id          INTEGER PRIMARY KEY,
	kind        TEXT NOT NULL CHECK (kind IN ('endorelation', 'unary', 'binary', 'nary', 'pair', 'operation-order', 'pair-order')),
	slug        TEXT NOT NULL,
	name        TEXT NOT NULL,
	description TEXT,
	definition  TEXT,                    -- in ordinary notation
	variables   TEXT,                    -- "a, b": the definition is about all their values in S
	context     TEXT,                    -- what other names in it mean: "e is the neutral element of ○"
	composite   INTEGER NOT NULL CHECK (composite IN (0, 1)),  -- defined from other properties
	wikipedia   TEXT,
	mathworld   TEXT,
	requires    TEXT,                    -- "unital": it would make no sense without; written like a rule
	note        TEXT,
	todo        TEXT,
	UNIQUE (kind, slug)
);

-- The definition of a property in a proof language.
CREATE TABLE property_definition (
	property_id INTEGER NOT NULL REFERENCES property,
	language    TEXT NOT NULL CHECK (language IN ('lean', 'rocq', 'agda')),
	source      TEXT NOT NULL,
	path        TEXT NOT NULL,
	PRIMARY KEY (property_id, language)
) WITHOUT ROWID;

-- Other names and notations. Exactly one of the three ids is set.
CREATE TABLE alias (
	structure_id INTEGER REFERENCES structure,
	operation_id INTEGER REFERENCES operation,
	property_id  INTEGER REFERENCES property,
	type         TEXT NOT NULL CHECK (type IN ('name', 'notation', 'parameter')),
	value        TEXT NOT NULL,
	CHECK ((structure_id IS NOT NULL) + (operation_id IS NOT NULL) + (property_id IS NOT NULL) = 1)
);
CREATE INDEX alias_by_structure ON alias (structure_id);
CREATE INDEX alias_by_property ON alias (property_id);

-- How properties relate. 'definition': the property is this combination of others.
-- 'theorem': an implication, proved in Lean.
CREATE TABLE rule (
	id     INTEGER PRIMARY KEY,
	kind   TEXT NOT NULL,
	origin TEXT NOT NULL CHECK (origin IN ('definition', 'theorem')),
	text   TEXT NOT NULL,                -- "associative & commutative => medial"
	path   TEXT,
	line   INTEGER,
	source TEXT
);
CREATE TABLE rule_property (
	property_id INTEGER NOT NULL REFERENCES property,
	rule_id     INTEGER NOT NULL REFERENCES rule,
	role        TEXT NOT NULL CHECK (role IN ('premise', 'conclusion')),
	PRIMARY KEY (property_id, rule_id, role)
) WITHOUT ROWID;

------------------------------------------------------------------ what is known

-- The answer: does the algebra have the property? Absent means nobody knows yet.
CREATE TABLE assertion (
	algebra_id  INTEGER NOT NULL REFERENCES algebra,
	property_id INTEGER NOT NULL REFERENCES property,
	-- 'partial' is a special case of 'fails': false in general, true on the part given by detail
	status      TEXT NOT NULL CHECK (status IN ('holds', 'fails', 'partial', 'unknown', 'not-applicable')),
	-- proved:   a prover has checked a proof of it
	-- derived:  follows from proved ones by a rule
	-- claimed:  typed into data/tables, without a checked proof
	-- inferred: follows by a rule, from at least one claim
	evidence    TEXT NOT NULL CHECK (evidence IN ('proved', 'derived', 'claimed', 'inferred')),
	detail      TEXT,                    -- the neutral element, where it fails…
	PRIMARY KEY (algebra_id, property_id)
) WITHOUT ROWID;
CREATE INDEX assertion_by_property ON assertion (property_id, status, evidence, algebra_id);

-- For derived and inferred assertions: the rule, and what it was applied to.
CREATE TABLE derivation (
	algebra_id  INTEGER NOT NULL,
	property_id INTEGER NOT NULL,
	rule_id     INTEGER NOT NULL REFERENCES rule,
	PRIMARY KEY (algebra_id, property_id),
	FOREIGN KEY (algebra_id, property_id) REFERENCES assertion
) WITHOUT ROWID;
CREATE TABLE derivation_premise (
	algebra_id          INTEGER NOT NULL,
	property_id         INTEGER NOT NULL,
	premise_algebra_id  INTEGER NOT NULL,
	premise_property_id INTEGER NOT NULL,
	PRIMARY KEY (algebra_id, property_id, premise_algebra_id, premise_property_id),
	FOREIGN KEY (algebra_id, property_id) REFERENCES derivation,
	FOREIGN KEY (premise_algebra_id, premise_property_id) REFERENCES assertion
) WITHOUT ROWID;

CREATE TABLE proof (
	id          INTEGER PRIMARY KEY,
	algebra_id  INTEGER NOT NULL REFERENCES algebra,
	property_id INTEGER NOT NULL REFERENCES property,
	language    TEXT NOT NULL CHECK (language IN ('math', 'lean', 'rocq', 'agda')),
	-- checked:    accepted by its prover, as a proof of exactly this
	-- incomplete: accepted, but it rests on sorry, admit or an unusual axiom
	-- written:    on paper; nobody but its readers checked it
	-- draft:      from proofs/drafts, never checked
	state       TEXT NOT NULL CHECK (state IN ('checked', 'incomplete', 'written', 'draft')),
	verdict     TEXT CHECK (verdict IN ('holds', 'fails')),  -- null for a draft
	statement   TEXT,
	axioms      TEXT,                    -- space-separated
	path        TEXT NOT NULL,
	line        INTEGER,
	end_line    INTEGER,
	created     TEXT,                    -- when its file appeared
	updated     TEXT,                    -- when its own lines last changed
	CHECK (state = 'draft' OR verdict IS NOT NULL)
);
CREATE INDEX proof_by_assertion ON proof (algebra_id, property_id);
-- Kept apart so that listing proofs does not download their text.
CREATE TABLE proof_source (proof_id INTEGER PRIMARY KEY REFERENCES proof, source TEXT NOT NULL);
CREATE TABLE proof_use (
	proof_id INTEGER NOT NULL REFERENCES proof,
	uses_id  INTEGER NOT NULL REFERENCES proof,
	PRIMARY KEY (proof_id, uses_id)
) WITHOUT ROWID;

------------------------------------------------------------------ what is wrong

-- Claims that cannot be right. Each is a cell of data/tables to correct.
CREATE TABLE conflict (
	id          INTEGER PRIMARY KEY,
	algebra_id  INTEGER NOT NULL REFERENCES algebra,
	property_id INTEGER NOT NULL REFERENCES property,
	-- disproved:    the claim contradicts a proved or derived assertion
	-- inconsistent: the claims about this algebra contradict each other, through the rule
	type        TEXT NOT NULL CHECK (type IN ('disproved', 'inconsistent')),
	claimed     TEXT NOT NULL,
	raw         TEXT,                    -- the cell
	rule_id     INTEGER REFERENCES rule,
	explanation TEXT NOT NULL
);
CREATE INDEX conflict_by_algebra ON conflict (algebra_id);
