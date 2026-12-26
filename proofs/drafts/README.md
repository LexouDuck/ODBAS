# Drafts

The first Lean files, one per cell of the tables. **None has been checked**, and the build does not try to: 365 of the 754 use Lean 3 syntax (`begin … end`) under a Lean 4 toolchain, and the rest need Mathlib. Some define the operation wrongly.

The site shows them as drafts, and they never decide whether a property holds. To promote one, move its proof to `proofs/lean/Proofs/<kind>/<structure>/<operation>.lean`, stated with the definitions of `proofs/lean/Odbas/`.
