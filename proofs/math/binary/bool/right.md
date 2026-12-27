# (𝔹, ⊢)

## closed: holds

```
By definition:
T ⊢ T = T
T ⊢ F = F
F ⊢ T = T
F ⊢ F = F
```

## left-cancellative: holds

```
T ⊢ T = T ⊢ T ⇒ (T=T) T = T
T ⊢ F = T ⊢ T ⇒ (F≠T) 
F ⊢ T = F ⊢ T ⇒ (T=T) T = T
F ⊢ F = F ⊢ T ⇒ (F≠T) 
T ⊢ T = T ⊢ F ⇒ (T≠F) 
T ⊢ F = T ⊢ F ⇒ (F=F) F = F
F ⊢ T = F ⊢ F ⇒ (T≠F) 
F ⊢ F = F ⊢ F ⇒ (F=F) F = F
```

## right-cancellative: fails

```
T ⊢ T = T ⊢ T ⇒ (T=T) T = T
F ⊢ T = T ⊢ T ⇒ (T=T) F ≠ T
T ⊢ F = T ⊢ F ⇒ (F=F) T = T
F ⊢ F = T ⊢ F ⇒ (F=F) F ≠ T
T ⊢ T = F ⊢ T ⇒ (T=T) T ≠ F
F ⊢ T = F ⊢ T ⇒ (T=T) F = F
T ⊢ F = F ⊢ F ⇒ (F=F) T ≠ F
F ⊢ F = F ⊢ F ⇒ (F=F) F = F
```

## flexible: holds

```
(T⊢T)⊢T = T⊢T = T = T = T⊢T = T⊢(T⊢T)
(T⊢F)⊢T = F⊢T = T = T = T⊢T = T⊢(F⊢T)
(F⊢T)⊢F = T⊢F = F = F = F⊢F = F⊢(T⊢F)
(F⊢F)⊢F = F⊢F = F = F = F⊢F = F⊢(F⊢F)
```
