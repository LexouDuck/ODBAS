# (𝔹, ⊤)

## closed: holds

```
By definition:
T ⊤ T = T
T ⊤ F = T
F ⊤ T = T
F ⊤ F = T
```

## left-unital: fails

```
? ∃!e, e ⊤ a = a
| e=T & a=T	⊨	T ⊤ T = T
| e=T & a=F	⊨	T ⊤ F ≠ F
| e=F & a=T	⊨	F ⊤ T = T
| e=F & a=F	⊨	F ⊤ F ≠ F
∴ ∄!e
```

## right-unital: fails

```
? ∃!e, a ⊤ e = a
| e=T & a=T	⊨	T ⊤ T = T
| e=T & a=F	⊨	F ⊤ T ≠ F
| e=F & a=T	⊨	T ⊤ F = T
| e=F & a=F	⊨	F ⊤ F ≠ F
∴ ∄!e
```

## left-inversible: fails

```
? ∃a⁻¹, a⁻¹ ⊤ a = e
† ∄!e
∴ ∄a⁻¹
```

## right-inversible: fails

```
? ∃a⁻¹, a ⊤ a⁻¹ = e
† ∄!e
∴ ∄a⁻¹
```

## associative: holds

```
? (a ⊤ b) ⊤ c = a ⊤ (b ⊤ c)
† ∀(x,y)∈(𝔹×𝔹), (x ⊤ y) = T
↳ (a ⊤ b) ⊤ c  = T ⊤ c = T
↳  a ⊤ (b ⊤ c) = a ⊤ T = T
∴ (a ⊤ b) ⊤ c = a ⊤ (b ⊤ c)
```

## commutative: holds

```
? a ⊤ b = b ⊤ a
† ∀(x,y)∈(𝔹×𝔹), (x ⊤ y) = T
↳ a ⊤ b = T
↳ b ⊤ a = T
∴ a ⊤ b = b ⊤ a
```
