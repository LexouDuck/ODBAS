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
	grouping          INTEGER NOT NULL, -- those with the same number belong together: see data/groups.toml
	cardinality       TEXT,           -- as written: "2", "ℵ₀", "2^{ℵ₀}", "n!"
	cardinality_class TEXT CHECK (cardinality_class IN ('finite', 'countable', 'continuum', 'larger', 'proper-class')),
	wikipedia         TEXT,           -- page title
	mathworld         TEXT,           -- page name
	elements          TEXT            -- when there are few: "rock paper scissors"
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
	grouping    INTEGER NOT NULL,        -- as for structures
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
	cayley_table TEXT,                   -- its values: a line for each a, with a word for each b
	parameters   TEXT,                   -- "n ≥ 1": what the structure or the operation depends on. A property holds if it does for all their values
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

-- The definitions behind it: ours, or those of the library of the language.
CREATE TABLE definition (
	id       INTEGER PRIMARY KEY,
	language TEXT NOT NULL,
	name     TEXT NOT NULL,              -- "Nat.gcd"
	source   TEXT NOT NULL,
	library  TEXT,                       -- "Mathlib", or nothing when it is one of ours
	path     TEXT,                       -- in this repository, or an address
	line     INTEGER,
	end_line INTEGER
);
CREATE TABLE algebra_definition (
	algebra_id    INTEGER NOT NULL REFERENCES algebra,
	position      INTEGER NOT NULL,
	definition_id INTEGER NOT NULL REFERENCES definition,
	used          INTEGER NOT NULL,      -- 1: not in the expression, but in one of the definitions above
	PRIMARY KEY (algebra_id, position)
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
	UNIQUE (kind, slug)
);

-- The definition of a property in a proof language.
CREATE TABLE property_definition (
	property_id INTEGER NOT NULL REFERENCES property,
	language    TEXT NOT NULL CHECK (language IN ('lean', 'rocq', 'agda')),
	source      TEXT NOT NULL,
	path        TEXT NOT NULL,
	partial     INTEGER NOT NULL,        -- 1: the one for operations that are not defined everywhere
	near_miss   TEXT NOT NULL CHECK (near_miss IN ('', 'except', 'not-unique', 'where-defined')),
	PRIMARY KEY (property_id, language, near_miss, partial)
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
	slug   TEXT NOT NULL,                -- "associative-and-commutative-imp-medial", or the property that it defines
	origin TEXT NOT NULL CHECK (origin IN ('definition', 'theorem')),
	text   TEXT NOT NULL,                -- "associative & commutative => medial"
	uses   INTEGER NOT NULL,             -- how many assertions are derived with it
	path   TEXT,
	line   INTEGER,
	source TEXT,
	UNIQUE (kind, slug)
);
CREATE TABLE rule_property (
	property_id INTEGER NOT NULL REFERENCES property,
	rule_id     INTEGER NOT NULL REFERENCES rule,
	role        TEXT NOT NULL CHECK (role IN ('premise', 'conclusion')),
	PRIMARY KEY (property_id, rule_id, role)
) WITHOUT ROWID;

------------------------------------------------------------------ what is known

-- The answer: does the algebra have the property? Absent means that it is not proved yet, one way
-- or the other.
--   holds           always
--   where-defined   the operation is not defined everywhere, and the property holds where it is
--   nearly          it fails, but for a single element, for a single n, or only because what exists
--                   is not unique: the detail says which
--   fails           none of these
--   not-applicable  the structure does not have what the property is about
--   open            an unsolved problem of mathematics, given by the detail
CREATE TABLE assertion (
	algebra_id  INTEGER NOT NULL REFERENCES algebra,
	property_id INTEGER NOT NULL REFERENCES property,
	status      TEXT NOT NULL CHECK (status IN ('holds', 'where-defined', 'nearly', 'fails', 'not-applicable', 'open')),
	-- proved:   a prover has checked a proof of it
	-- derived:  follows from proved ones by a rule
	-- Nothing for 'not-applicable' and 'open', which are not answers.
	evidence    TEXT CHECK (evidence IN ('proved', 'derived')),
	detail      TEXT,                    -- the neutral element, where it fails, what is left aside…
	PRIMARY KEY (algebra_id, property_id)
) WITHOUT ROWID;
CREATE INDEX assertion_by_property ON assertion (property_id, status, evidence, algebra_id);

-- For derived assertions: the rule, and what it was applied to.
CREATE TABLE derivation (
	algebra_id  INTEGER NOT NULL,
	property_id INTEGER NOT NULL,
	rule_id     INTEGER NOT NULL REFERENCES rule,
	PRIMARY KEY (algebra_id, property_id),
	FOREIGN KEY (algebra_id, property_id) REFERENCES assertion
) WITHOUT ROWID;
CREATE INDEX derivation_by_rule ON derivation (rule_id);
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
	state       TEXT NOT NULL CHECK (state IN ('checked', 'incomplete', 'written')),
	verdict     TEXT NOT NULL CHECK (verdict IN ('holds', 'fails', 'nearly', 'where-defined')),
	statement   TEXT,
	axioms      TEXT,                    -- space-separated
	path        TEXT NOT NULL,
	line        INTEGER,
	end_line    INTEGER,
	created     TEXT,                    -- when its file appeared
	updated     TEXT                     -- when its own lines last changed
);
CREATE INDEX proof_by_assertion ON proof (algebra_id, property_id);
-- Kept apart so that listing proofs does not download their text.
CREATE TABLE proof_source (proof_id INTEGER PRIMARY KEY REFERENCES proof, source TEXT NOT NULL);
CREATE TABLE proof_use (
	proof_id INTEGER NOT NULL REFERENCES proof,
	uses_id  INTEGER NOT NULL REFERENCES proof,
	PRIMARY KEY (proof_id, uses_id)
) WITHOUT ROWID;
-- What short proofs refer to: theorems of ours, or of the library of the language.
CREATE TABLE theorem (
	id       INTEGER PRIMARY KEY,
	language TEXT NOT NULL,
	name     TEXT NOT NULL,              -- "Nat.add_comm"
	source   TEXT NOT NULL,
	library  TEXT,                       -- "Mathlib", or nothing when it is one of ours
	path     TEXT,                       -- in this repository, or an address
	line     INTEGER,
	end_line INTEGER
);
CREATE TABLE proof_theorem (
	proof_id   INTEGER NOT NULL REFERENCES proof,
	position   INTEGER NOT NULL,
	theorem_id INTEGER NOT NULL REFERENCES theorem,
	PRIMARY KEY (proof_id, position)
) WITHOUT ROWID;

------------------------------------------------------------------ for the pages

-- What is worth comparing with what, both ways. From data/see_also.toml.
CREATE TABLE see_also (
	type     TEXT NOT NULL CHECK (type IN ('structure', 'operation', 'property')),
	id       INTEGER NOT NULL,           -- of a row of that table
	position INTEGER NOT NULL,           -- 1 for the closest
	other_id INTEGER NOT NULL,           -- of the same type
	PRIMARY KEY (type, id, position)
) WITHOUT ROWID;

-- What behaves alike, both ways, by comparing the properties: see tools/similar.py. An algebra is compared
-- with those of the same kind, and a structure with those that have the same operations.
CREATE TABLE similar (
	type        TEXT NOT NULL CHECK (type IN ('structure', 'algebra')),
	id          INTEGER NOT NULL,        -- of a row of that table
	position    INTEGER NOT NULL,        -- 1 for the closest
	other_id    INTEGER NOT NULL,        -- of the same type
	score       REAL NOT NULL,           -- up to 100, where nothing tells them apart
	alike       INTEGER NOT NULL,        -- how many answers are the same
	compared    INTEGER NOT NULL,        -- out of how many
	differences TEXT NOT NULL,           -- the other properties: "commutative 2.unital", where 2 is the second operation
	PRIMARY KEY (type, id, position)
) WITHOUT ROWID;
