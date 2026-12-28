# To do

What is wrong or doubtful in the data. This file is written by `make db`: do not edit it, but what it is about.

## To confirm: structures

The `todo` fields of `data/structures.toml`.

| Entry |  | Question |
|---|---|---|
| `zmod` | 𝔽ₙ | 𝔽ₙ usually means a field with n elements, which exists only when n is a power of a prime. The usual symbol for the integers modulo n is ℤ/nℤ: use that instead? |
| `plane` | ℝ² | The relations listed (∥, ∟, …) hold between lines, not points, so the carrier should be the set of lines of the plane. |
| `plane-elliptic` | Oℝ² | Confirm the meaning of Oℝ²; elliptic/spherical geometry is a guess. |
| `plane-hyperbolic` | Hℝ² | Confirm the meaning of Hℝ²; hyperbolic geometry is a guess. |

## To confirm: operations

The `todo` fields of `data/operations.toml`.

| Entry |  | Question |
|---|---|---|
| `endorelation/angle` | ∠ | As a relation, which angle between the two lines? |
| `endorelation/acute` | ⦟ | Meaning of ⦟? |
| `endorelation/obtuse` | ⦦ | Meaning of ⦦? |
| `endorelation/coincident` | ≏ | Meaning of ≏? |
| `binary/join-unknown-1` | ⋋ | Which join is ⋋? Unicode only calls it "left semidirect product". |
| `binary/join-unknown-2` | ⋌ | Which join is ⋌? Unicode only calls it "right semidirect product". |
| `binary/oplus` | ⊕ | Direct sum or entrywise addition? |
| `binary/otimes` | ⊗ | Tensor product or a matrix product? |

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
| `unary/potent` | potent | Name to be confirmed, borrowed from the "potent" elements xⁿ = x of a ring. |
| `binary/weakly-inversible` | weakly inversible | Name to be confirmed: there is no usual one for this. |

## Drafts that fit no algebra and property

- `proofs/drafts/Operations-Binary/𝔽ₙ/𝔽ₙ{+}/bulk**`
