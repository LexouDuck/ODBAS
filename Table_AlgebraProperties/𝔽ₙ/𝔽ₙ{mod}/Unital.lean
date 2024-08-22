import algebra.field
import data.fintype.basic

-- Define a finite field
variables {p : ℕ} [hp : fact (nat.prime p)]

open_locale classical

-- Define the field
instance Fp : field (fin p) :=
field_theory.finite_field Fintype.fin

-- The additive identity for a field
lemma additive_identity (a : fin p) : a + 0 = a :=
by simp [fin.add_zero]

-- The uniqueness of the additive identity
lemma unique_additive_identity : ∃! e : fin p, ∀ a : fin p, a + e = a :=
begin
  use 0,
  split,
  { intros a, exact additive_identity a },
  { intros e he,
    -- Show that e must be 0
    apply_fun (λ a, a + e) at he,
    simp only [additive_identity] at he,
    exact fin.ext (λ _, he) }
end

-- The multiplicative identity for a field (excluding zero)
lemma multiplicative_identity_nonzero (a : fin p) (ha : a ≠ 0) : a * 1 = a :=
by simp [fin.mul_one]

-- The uniqueness of the multiplicative identity
lemma unique_multiplicative_identity_nonzero : ∃! e : fin p, ∀ a : fin p, a ≠ 0 → a * e = a :=
begin
  use 1,
  split,
  { intros a ha, exact multiplicative_identity_nonzero a ha },
  { intros e he,
    -- Show that e must be 1
    apply_fun (λ a, a * e) at he,
    simp only [multiplicative_identity_nonzero] at he,
    exact fin.ext (λ _, he) }
end
