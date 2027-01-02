# ODBAS

An online database of algebraic structures: which operations on which sets are associative, commutative, a group, a total order… and how we know.

The database is a SQLite file built from this repository. The website is static: it runs SQLite in the browser. It downloads a small copy of the file, without the proofs ([sql.js](https://github.com/sql-js/sql.js)), and then only the parts it needs of the whole file ([sql.js-httpvfs](https://github.com/phiresky/sql.js-httpvfs)). Nothing can be changed except through a pull request.

## Build system

Requires Python 3.11+ and Node 22.18+.
To check proofs, install any of:
- [Lean](https://lean-lang.org/install/)
- [Rocq](https://rocq-prover.org/install)
- [Agda](https://agda.readthedocs.io/en/latest/getting-started/installation.html)

```sh
make all           #! everything: check the proofs, build the database, build the website into ./dist/
make proofs        #! check the proofs with the provers that are installed
make db            #! generate the database (from the last `make proofs`)
make similar       #! compute which algebras behave alike; OF=binary/int/add for one of them, OF=int for a structure
make node_modules  #! update the website library packages
make site          #! build the website for deployment, in ./dist/
make dev           #! run the website on localhost, with hot-reloading as ./src/ changes
make test          #! run the test suite to ensure that the tools reject what they should
make clean         #! delete all generated files
```

A language that is not installed is skipped, and its proofs are then missing from your local database.

The Lean proofs use [Mathlib](https://github.com/leanprover-community/mathlib4). The first `make proofs` downloads the parts of it that are needed, already compiled: expect a few GB.

## Folder structure

- `data/structures.toml`: ℕ, 𝔹, Sₙ…
- `data/operations.toml`: addition, divides…
- `data/properties.toml`: associative, group… and their definitions
- `data/algebras.toml`: what each (structure, operation) is called in Lean, Rocq, Agda
- `data/groups.toml`: the order of the structures and operations, and the groups they are shown in
- `data/see_also.toml`: groups of similar structures, operations and properties
- `data/rules.toml`: implications between properties, each proved in Lean
- `data/remarks.toml`: short remarks beside a proved fact, such as the element that it is about
- `proofs/`: one folder for each prover
- `tools/`: schema.sql, build_db.py, check.py, elements.py, scaffold.py, and similar.py, which finds what behaves alike
- `src/`: the website source code
- `ref/`: reference material and outdated/deprecated code. The tables that the first answers were typed into are in `ref/tables/`; nothing reads them any more

The database is described in [tools/schema.sql](tools/schema.sql), and the reasons behind it in [ref/schema.md](ref/schema.md).

## How facts get in to the database

| | Where | Shown as |
|---|---|---|
| A proof checked by Lean, Rocq or Agda | `proofs/lean`, `proofs/rocq`, `proofs/agda` | proved |
| Whatever follows from proved facts | computed, using `data/rules.toml` | derived |

A property that fails can still nearly hold, and a proof can say so. It comes in addition to the one that the property fails, and is named after it:

| Theorem | What it says | Shown as |
|---|---|---|
| `inversible_except` | `Binary.Except.Inversible (· * ·) 0`: all elements but 0 have an inverse | ~ except 0 |
| `centerless_except` | `∀ n, n ≠ 2 → Binary.Centerless …`: every Sₙ is centerless, but for one n | ~ except n = 2 |
| `right_unital_not_unique` | `Binary.NotUnique.RightUnital …`: there are several neutral elements, rather than exactly one | ~ not unique |
| `unipotent_where_defined` | `Partial.WhereDefined.Unipotent …`: a ÷ a is always the same, when there is one | ○ |

The definitions are in `proofs/lean/Odbas/NearMisses.lean`. On a small set, one exception is a large part of it, so there `_except` is refused. Properties that are made of others follow by themselves: (ℚ, ×) is a group, except for 0.

When a property says that there is exactly one element of some sort, as “unital” does with `∃!(e ∈ S), …`, that element is shown beside it: 0 for (ℤ, +). Nobody has to write it down, as `make proofs` reads it in the proof. The same goes for a property with a plain `∃`, when no other element would do: the least element of an order that is antisymmetric, or the inverse of an element in a group. `only_when`, in `data/properties.toml`, says when that is so, and each of these claims has its proof in `proofs/lean/Proofs/rules/`. Where the proof hides the element, `make db` asks for it, and `data/remarks.toml` can say what it is.

Some operations are not defined everywhere: 1 ÷ 0, or 2 − 3 in ℕ. They are not “closed”. Two sides of an equation count as equal when both are defined and are the same, or when neither is defined. So − is not commutative on ℕ: 3 − 2 is 1, but 2 − 3 is nothing. An element that is said to exist, such as a neutral one, has to be defined with all the others. The properties that hold in this sense are shown as ○. To avoid all this, use a set where the operation is total: division on ℝ* rather than ℝ.

Nothing else counts: what has no proof is left empty. A question that no mathematician has solved can be listed in `data/open.toml`. `make db` lists what needs confirming, such as unclear definitions, in [TODO.md](TODO.md).

## How to add a proof

One file per algebra, one theorem per property, named after it:

```lean
-- proofs/lean/Proofs/binary/nat/add.lean
namespace binary.nat.add
theorem commutative : Commutative Nat.add := Nat.add_comm
theorem idempotent : ¬ Idempotent Nat.add := fun h => absurd (h 1) (by decide)
```

The statement decides whether the property holds or fails; there is nothing else to fill in. The build compares it with what the path and the name announce, so a proof about the wrong operation is an error, and one that uses `sorry` does not count. Mark helper lemmas `private`.

Theorems about structures from Mathlib write `Binary.Commutative` in full, since Mathlib has a `Commutative` of its own. For a structure with parameters, such as 𝔽ₚ, or an operation with parameters, such as σ_φ, a proof is about all their values: see `proofs/lean/Proofs/binary/fp/add.lean`. Most of these take one line, using the lemmas of `proofs/lean/Odbas/Generic.lean`.

For a new algebra, first say which expression it is in Lean, Rocq or Agda in `data/algebras.toml`, then let the scaffolder write what it can prove by itself:

```
tools/scaffold.py --write binary/nat/max
tools/scaffold.py --write --language agda binary/nat/mul
```

Without `--language`, it writes a file for each language that the algebra has an expression in. Agda tries the proofs one at a time, which can take a minute or two.

The site shows this expression, along with the definitions that it leads to: ours, or those of Lean and Mathlib. `make proofs` finds them.

Rocq and Agda work the same way (`proofs/rocq/binary/nat/add.v`, `proofs/agda/binary/nat/add.agda`). Their property definitions, `Binary.v` and `Binary.agda`, cover most of the properties of binary operations, and none of the other kinds so far. `Decide.v` and `Decide.agda` settle any statement about all booleans by trying them.

Proofs on paper go in `/proofs/math/`, for example `/proofs/math/binary/bool/and.md`, one `## property: holds` (or `fails`) section each.

## Publishing

`.github/workflows/site.yml` checks and builds every pull request, and publishes `master` to GitHub Pages. Turn it on once, in the repository's settings: Pages, Source, “GitHub Actions”.
