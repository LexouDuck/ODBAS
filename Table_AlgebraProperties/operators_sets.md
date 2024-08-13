
# Binary Operations - Set Operators

### Definitions

```
S = 𝔻
∩ ∈ (𝔻×𝔻 → 𝔻)
```



---

# SET INTERSECTION
### Definition
`∩ ∈ (𝔻×𝔻 → 𝔻)`
```
∀ (X,Y) ⊆ (𝔻×𝔻),	X ∩ Y = { x : x∈X ⋀ x∈Y }
```
### Properties
```
A ∩ B = B ∩ A
A ∩ (B ∩ C) = (A ∩ B) ∩ C
A ∩ B ⊆ A
A ∩ A = A
A ∩ ∅ = ∅
A ⊆ B ⇔ A ∩ B = A
```

- closure
```
⊦ (A ∩ B) = C
† ∩ ∈ (𝔻×𝔻 → 𝔻)
∴ (A ∩ B) = C
```

- unital = left-unital & right-unital
```
⊦ ∃! E ⊆ 𝔻, (E ∩ A) = A = (A ∩ E)
? TODO
∴ ∃! E, E = ∅
```
- left-unital
```
⊦ ∃! E ⊆ 𝔻, (E ∩ A) = A
? TODO
∴ ∃! E, E = ∅
```
- right-unital
```
⊦ ∃! E ⊆ 𝔻, (A ∩ E) = A
? TODO
∴ ∃! E, E = ∅
```

- inversible = left-inversible & right-inversible
```
⊦ ∃ A⁻¹ ⊆ 𝔻, (A⁻¹ ∩ A) = E = (A ∩ A⁻¹)
```
- left-inversible
```
⊦ ∃ A⁻¹ ⊆ 𝔻, (A⁻¹ ∩ A) = E
```
- right-inversible
```
⊦ ∃ A⁻¹ ⊆ 𝔻, (A ∩ A⁻¹) = E
```

- associative
```
⊦ ((A ∩ B) ∩ C) = (A ∩ (B ∩ C))
```

- commutative
```
⊦ (A ∩ B) = (B ∩ A)
† ∀ (X,Y) ⊆ (𝔻×𝔻),	X ∩ Y = { x : x∈X ⋀ x∈Y }
⊦ { x : x∈A ⋀ x∈B } = { x : x∈B ⋀ x∈A }
† ∀ (x,y) ∈ (𝔹×𝔹), (x ⋀ y) = (y ⋀ x)
∴ { x : x∈A ⋀ x∈B } = { x : x∈A ⋀ x∈B }
∴ (A ∩ B) = (B ∩ A)
```



---

# SET UNION
### Definition
`∪ ∈ (𝔻×𝔻 → 𝔻)`
```
∀ (X,Y) ⊆ (𝔻×𝔻),	X ∪ Y = { x : x∈X ⋁ x∈Y }
```
### Properties
```
A ∪ B = B ∪ A
A ∪ (B ∪ C) = (A ∪ B) ∪ C
A ⊆ (A ∪ B)
A ∪ A = A
A ∪ ∅ = A
A ⊆ B ⇔ if A ∪ B = B
```

- closure
```
⊦ (A ∪ B) = C
† ∪ ∈ (𝔻×𝔻 → 𝔻)
∴ (A ∪ B) = C
```

- unital = left-unital & right-unital
```
⊦ ∃! E ⊆ 𝔻, (E ∪ A) = A = (A ∪ E)
? TODO
∴ ∃! E, E = ∅
```
- left-unital
```
⊦ ∃! E ⊆ 𝔻, (E ∪ A) = A
† ∀ (X,Y) ⊆ (𝔻×𝔻),	X ∪ Y = { x : x∈X ⋁ x∈Y }
⊦ ∃! E ⊆ 𝔻, A = { x : x∈E ⋁ x∈A }
∷ E = ∅
∴ A = { x : x∈∅ ⋁ x∈A }
∴ A = { x : 0 ⋁ x∈A }
∴ A = { x : x∈A }
∴ A = A
∴ ∃ E, E = ∅

⊦ ∃! E
∷ ∃ E2 ⊆ 𝔻, (E2 ∪ A) = A
∴ (E2 ∪ A) = A = (E ∪ A)
† ∀ (X,Y) ⊆ (𝔻×𝔻),	(X ∪ Y) ∖ Y = X
∴ (E2 ∪ A) ∖ A = A ∖ A = (E ∪ A) ∖ A
? TODO
∴ E2 = ∅ = E
∴ ∃! E, E = ∅
```
- right-unital
```
⊦ ∃! E ⊆ 𝔻, (A ∪ E) = A
? TODO
∴ ∃! E, E = ∅
```

- inversible = left-inversible & right-inversible
```
⊦ ∃ A⁻¹ ⊆ 𝔻, (A⁻¹ ∪ A) = E = (A ∪ A⁻¹)
```
- left-inversible
```
⊦ ∃ A⁻¹ ⊆ 𝔻, (A⁻¹ ∪ A) = E
```
- right-inversible
```
⊦ ∃ A⁻¹ ⊆ 𝔻, (A ∪ A⁻¹) = E
```

- associative
```
⊦ ((A ∪ B) ∪ C) = (A ∪ (B ∪ C))
```

- commutative
```
⊦ (A ∪ B) = (B ∪ A)
† ∀ (X,Y) ⊆ (𝔻×𝔻),	X ∪ Y = { x : x∈X ⋁ x∈Y }
⊦ { x : x∈A ⋁ x∈B } = { x : x∈B ⋁ x∈A }
† ∀ (x,y) ∈ (𝔹×𝔹), (x ⋁ y) = (y ⋁ x)
∴ { x : x∈A ⋁ x∈B } = { x : x∈A ⋁ x∈B }
∴ (A ∪ B) = (B ∪ A)
```


---

# SET COMPLEMENT (RELATIVE)
### Definition
`∖ ∈ (𝔻×𝔻 → 𝔻)`
```
∀ (X,Y) ⊆ (𝔻×𝔻),	X ∖ Y = { x : x∈X ⋀ x∉Y }
```
### Properties
```
A ∖ B ≠ B ∖ A for A ≠ B
∅ ∖ A = ∅
A ∖ ∅ = A
A ∖ A = ∅
A ∖ 𝔻 = ∅
A ⊆ B ⇒ A ∖ B = ∅
```

---

# SET COMPLEMENT (ABSOLUTE)
### Definition
`∁(x) ∈ (𝔻 → 𝔻)`
```
∀ A ⊆ 𝔻
∁(A) = { x ⊆ 𝔻 : x ∉ A }
```
### Properties
```
A ∪ ∁(A) = 𝔻
A ∩ ∁(A) = ∅
∁(∁(A)) = A
A ∖ ∁(A) = A and ∁(A) ∖ A = ∁(A)
∁(𝔻) = ∅ and ∁(∅) = 𝔻
A ∖ B = A ∩ ∁(B)
```


---

# SYMMETRIC DIFFERENCE
### Definition
`▵ ∈ (𝔻×𝔻 → 𝔻)`
### Properties
```
∀ (X,Y) ⊆ (𝔻×𝔻),	X ▵ Y = (X ∖ Y) ∪ (Y ∖ X)
```


---

# CARTESIAN PRODUCT
### Definition
`× ∈ (𝔻×𝔻 → 𝔻)`
```
∀ (X,Y) ⊆ (𝔻×𝔻),	X × Y = { (x,y) : x∈X ⋀ y∈Y }
```
### Properties
```
A × ∅ = ∅
A × (B ∪ C) = (A × B) ∪ (A × C)
(A ∪ B) × C = (A × C) ∪ (B × C)
```


---
