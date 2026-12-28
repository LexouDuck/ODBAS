# To do

What is wrong or doubtful in the data. This file is written by `make db`: do not edit it, but what it is about.

## To confirm: structures

The `todo` fields of `data/structures.toml`.

| Entry |  | Question |
|---|---|---|
| `plane` | ℝ² | ∥, ∟, ⦟… are relations between lines, not points. And two lines that cross always make both an acute and an obtuse angle (or two right ones), so ⦟ and ⦦ need lines with a direction, or vectors. Should the elements be directed lines? |

## To confirm: operations

The `todo` fields of `data/operations.toml`.

| Entry |  | Question |
|---|---|---|
| `endorelation/angle` | ∠ | As a relation, which angle between the two lines? |
| `endorelation/coincident` | ≏ | Meaning of ≏? |
| `binary/join-unknown-1` | ⋋ | Which join is ⋋? Unicode only calls it "left semidirect product". |
| `binary/join-unknown-2` | ⋌ | Which join is ⋌? Unicode only calls it "right semidirect product". |
| `binary/otimes` | ⊗ | The product of two m×n matrices exists only when m = n, so (ℝᵐˣⁿ, ⊗) is not closed: add the square matrices ℝⁿˣⁿ? And what is the product of vectors, or of tensors? |

## To confirm: properties

The `todo` fields of `data/properties.toml`.

| Entry |  | Question |
|---|---|---|
| `endorelation/trichotomous` | trichotomous | x ⊻ y ⊻ z is also true when all three hold; read here as "exactly one". |
| `endorelation/orderable` | orderable | Same formula as asymmetric. |
| `endorelation/pseudo-antisymmetry` | pseudo-antisymmetry | Same formula as complete. |
| `endorelation/semi-relatable-1` | semi-relatable 1 | Name to be confirmed. |
| `endorelation/semi-relatable-2` | semi-relatable 2 | (a ○ b ○ c) needs parentheses: a ○ b ∧ b ○ c? |
| `endorelation/has-increasing-pair` | has increasing pair | Name to be confirmed. |
| `endorelation/semiorder` | semiorder | A semiorder is irreflexive, so "reflexive" looks wrong here. |

## Drafts that fit no algebra and property

- `proofs/drafts/Operations-Binary/𝔽ₙ/𝔽ₙ{+}/bulk**`
