# Why the schema is what it is

Starting point: `/ref/database-schema.ts`. Structure, Operation, Property, Definition, Proof and their fields carried over. This is what changed, most important first.

## What was missing

**The algebra.** A column of the tables, “+ on ℕ”, had no entity of its own, only a (structure, operation) pair repeated in every StructureProperty. It is now a table, because things are attached to it: its Lean, Rocq and Agda expressions, its notes, its address on the site.

**Properties of two operations.** Distributivity needs both + and ×, so the first schema could not say “ring”, “field” or “lattice”. An algebra now has a list of operations, and the `pair` kind has properties of its own. A third operation, or an order next to an operation (ordered groups), would be another kind.

**How we know.** `value: boolean` made a typed-in “o” and a Lean proof look the same. Every assertion now has an `evidence`: proved or derived. For a time there were also `claimed` and `inferred`, for what was typed into the tables and had no proof. Now that proofs cover more than the tables did, only they count.

**Links between properties.** “A group is a monoid with inverses” and “associative implies flexible” are data (`rule`), and the build uses them to fill in values. Each implication is proved in Lean, so a derived value is as reliable as a proved one.

## What was wrong

**`value: boolean`.** The tables already had six answers: `o`, `x`, `~`, `?`, `-` and blank. They are now `status`. Between *holds* and *fails*, there are *where-defined* and *nearly*, as each proof tells. *nearly* takes a proof of its own, in addition to the one that the property is false, and the rules of deduction still treat it as false. *open* is for the unsolved problems of mathematics, and no row for what this database has no proof of.

**Embedded objects.** `proofs: list[Proof]`, `structure: Structure` and so on become foreign keys, as the comments in the file suspected. `depends` is filled in from Lean itself, not by hand.

**`id`, `created`, `updated`.** The database is rebuilt from scratch each time, so ids change and timestamps would all be the build time. Slugs (`binary/nat/add`) are the permanent names. History belongs to git; only proofs keep a first and last date, read from the commits.

**`cardinality`.** One field cannot be both exact and comparable. `cardinality` holds what is written (`2^ℵ₀`, `n!`), `cardinality_class` what can be filtered (finite, countable, continuum…).

**`language: "math"` next to a definition.** The formula in ordinary notation is a field of the property; the formal definitions are cut out of the proof libraries, so they cannot drift from what is actually proved.

`see_also` is a list of groups, in `data/see_also.toml`, rather than a list in each entry: a link then always goes both ways.

## The proofs cannot be the only source

The names, the formulas and the remarks have no proof to live in, so `data/` is a second source. The rule is that anything a proof can say is never typed: whether a property holds comes from the statement that the prover accepted.

A proof only counts if it is about the right thing. Among the old files, `𝔹{⊤}/asymmetric.lean` defines ⊤ as equality. That is why proofs are compared with `data/algebras.toml` instead of being trusted for compiling.

**Partial operations.** `Nat.sub 2 3` is 0 in Lean. A proof about `Nat.sub` says nothing of subtraction on ℕ, which is not closed. Partial operations are therefore given to Lean by their results: `fun a b c => b ≠ 0 ∧ a / b = c` says that a ÷ b is defined and is c. Each property has a second definition for these, in `proofs/lean/Odbas/Partial.lean`, along with a proof that it says the same as the usual one when the operation is defined everywhere.

There were two ways to read “a ○ b = b ○ a” when one side has no value: ignore such a and b, or say that it fails. The second is what most cells of the tables meant. With the first, an operation would be associative merely for being rarely defined. So two sides are equal when both are defined and are the same, or when neither is.

## Changes to the definitions

Each has a `note` in `data/properties.toml`. To go back, edit it there and in `proofs/lean/Odbas/`.

| Property | Was | Problem |
|---|---|---|
| group, groupoid | … ∧ cancellative | (ℕ,+) was a group. Cancellative is enough only on finite sets. Now: inversible |
| quasigroup, loop | … ∧ cancellative | Same. Now: divisible |
| well-founded | ∃m ∀n (m ○ n) | That says “every subset has a least element”, now a property of its own |
| well-order | total order ∧ lower-bounded | [0;1] satisfied it |
| prewellordering | same formula as weak order | Now: every subset has a least element, too |
| lower-, upper-bounded | preorder ∧ right-, left-total | Every preorder satisfied it. Now: has a least, a greatest element |
| transitivity of incomparability | ¬(a○b) ∧ ¬(b○c) ⇒ ¬(a○c) | That is cotransitivity, contraposed |

One reading to confirm: *inversible* needs a neutral element, and the tables call (ℤ,−) inversible, where 0 is neutral on the right only. So a one-sided neutral element is accepted, and then (𝔹,⇒) is inversible too, where the table says it is not.

## The composite rows were formulas

In the spreadsheet, “group”, “preorder” and the like are formulas: `=IF(AND(LEFT(E$3,1)="o",…),"o","x")`. They read a blank as “x”, so “nobody filled this in” became “no”. They are no longer imported; the build recomputes them and leaves unknown what is unknown.

The same formulas show how to read cells such as `x = 0` or `o ∈ ℤ`: only the first character is the answer. The rest says where.
