# Drafts

What is left of the first Lean files, one per cell of the tables. **None has been checked**, and they never decide whether a property holds: the site shows them as drafts.

472 others are gone, because a checked proof now answers the question they asked. They remain in the history of the repository. The 283 below wait for a definition:

| Drafts about | Missing |
|---|---|
| ÷ on ℚ, 𝔽ₙ, 𝔽ₚ, ℚₚ, 𝕊 | What a property says of an operation that is not defined everywhere. In Lean, `a / 0 = 0`, so proofs with `/` would be about another operation. |
| √ on ℚ, 𝔽ₙ | The same, and which root is meant. |
| gcd, lcm, min, max, mod on 𝔽ₙ and 𝔽ₚ | What these are on classes modulo n: an operation on the representatives 0, …, n−1? |
| anticommutative | Which inverse is meant. See `data/properties.toml`. |
| nilpotent | What aⁿ is for an operation that is not associative. |

To promote one, state it with the definitions of `proofs/lean/Odbas/` in `proofs/lean/Proofs/<kind>/<structure>/<operation>.lean`.
