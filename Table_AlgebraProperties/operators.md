
# Binary Operations

### Definitions

`𝔻` is the domain of discourse, a.k.a the (mathematical) universe, i.e. the set of all sets
```
∀ S ⊆ 𝔻

∀ a ∈ S
∀ b ∈ S
∀ c ∈ S
∀ d ∈ S

∀ * ∈ (S×S → S)
```

### Properties

- closure
```
⊦ (a * b) = c
```

- unital = left-unital & right-unital
```
⊦ ∃! e ∈ S, (e * a) = a = (a * e)
```
- left-unital
```
⊦ ∃! e ∈ S, (e * a) = a
```
- right-unital
```
⊦ ∃! e ∈ S, (a * e) = a
```

- inversible = left-inversible & right-inversible
```
⊦ ∃ a⁻¹ ∈ S, (a⁻¹ * a) = e = (a * a⁻¹)
```
- left-inversible
```
⊦ ∃ a⁻¹ ∈ S, (a⁻¹ * a) = e
```
- right-inversible
```
⊦ ∃ a⁻¹ ∈ S, (a * a⁻¹) = e
```

- associative
```
⊦ ((a * b) * c) = (a * (b * c))
```

- commutative
```
⊦ (a * b) = (b * a)
```

- idempotent
```
⊦ (a * a) = a
```

- unipotent
```
⊦ (a * a) = (b * b)
```

- zeropotent = left-zeropotent & right-zeropotent
```
⊦ ((a * a) * b) = (a * a) = (b * (a * a))
```
- left-zeropotent
```
⊦ (b * (a * a)) = (a * a)
```
- right-zeropotent
```
⊦ ((a * a) * b) = (a * a)
```

- flexible
```
⊦ ((a * b) * a) = (a * (b * a))
```

- alternative = left-alternative & right-alternative
```
⊦ ((a * a) * b) = (a * (a * b))  ⋀  ((b * a) * a) = (b * (a * a))
```
- left-alternative
```
⊦ ((a * a) * b) = (a * (a * b))
```
- right-alternative
```
⊦ ((b * a) * a) = (b * (a * a))
```

- cancellative = left-cancellative & right-cancellative
```
⊦ (a * b) = (a * c) ⇒ b = c  ⋀  (b * a) = (c * a) ⇒ b = c
```
- left-cancellative
```
⊦ (a * b) = (a * c) ⇒ b = c
```
- right-cancellative
```
⊦ (b * a) = (c * a) ⇒ b = c
```

- jordan-identity
```
⊦ ((a * b) * (a * a)) = (a * (b * (a * a)))
```

- medial
```
⊦ ((a * b) * (c * d)) = ((a * c) * (b * d))
```

- semimedial = left-semimedial & right-semimedial
```
⊦ ((a * a) * (b * c)) = ((a * b) * (a * c))  ⋀  ((b * c) * (a * a)) = ((b * a) * (c * a))
```
- left-semimedial
```
⊦ ((a * a) * (b * c)) = ((a * b) * (a * c))
```
- right-semimedial
```
⊦ ((b * c) * (a * a)) = ((b * a) * (c * a))
```

- autodistributive = left-autodistributive & right-autodistributive
```
⊦ (a * (b * c)) = ((a * b) * (a * c))  ⋀  ((b * c) * a) = ((b * a) * (c * a))
```
- left-autodistributive
```
⊦ (a * (b * c)) = ((a * b) * (a * c))
```
- right-autodistributive
```
⊦ ((b * c) * a) = ((b * a) * (c * a))
```

- unar = left-unar & right-unar
```
⊦ (a * b) = (a * c)  ⋀  (b * a) = (c * a)
```
- left-unar
```
⊦ (a * b) = (a * c)
```
- right-unar
```
⊦ (b * a) = (c * a)
```

- divisible = left-divisible & right-divisible
```
⊦ ∃! x ∈ S, (x * a) = b  ⋀  ∃! y ∈ S, (a * y) = b
```
- left-divisible
```
⊦ ∃! x ∈ S, (x * a) = b
```
- right-divisible
```
⊦ ∃! y ∈ S, (a * y) = b
```
