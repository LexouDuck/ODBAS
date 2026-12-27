# (𝔹, ⊥)

## closed: holds

```
By definition:
T ⊥ T = F
T ⊥ F = F
F ⊥ T = F
F ⊥ F = F
```

## left-unital: fails

```
? ∃!e, e ⊥ a = a
| e=T & a=T	⊨	T ⊥ T ≠ T
| e=T & a=F	⊨	T ⊥ F = F
| e=F & a=T	⊨	F ⊥ T ≠ T
| e=F & a=F	⊨	F ⊥ F = F
∴ ∄!e
```

## right-unital: fails

```
? ∃!e, a ⊥ e = a
| e=T & a=T	⊨	T ⊥ T ≠ T
| e=T & a=F	⊨	F ⊥ T = F
| e=F & a=T	⊨	T ⊥ F ≠ T
| e=F & a=F	⊨	F ⊥ F = F
∴ ∄!e
```
