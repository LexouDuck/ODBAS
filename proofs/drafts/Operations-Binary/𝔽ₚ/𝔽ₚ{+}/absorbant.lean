import Mathlib.Data.Nat.Basic -- This is the equivalent import for nat in Lean 4

namespace my_f_p

variable (p : ℕ)
variable (a z : ℕ)

def F_p {m : ℕ} : Type := ℤ / ((p + 1) * m)

local notation "○" => (· + ·) [mod (p+1)]

lemma exists_z (p a : ℕ) : ∃ (z : F_p), a ○ z = z ∧ z ○ a = z := by
  by_cases h1 : p ≠ 2
  · -- Case where p ≠ 2
    have h2 : ¬ ∀ (z : F_p), a ○ z = z ∧ z ○ a = z := by
      intro h3
      have h4 : ∀ (x y : ℕ), (x + y) % ((p + 1) * 1) = (y + x) % ((p + 1) * 1) := by
        intros x y
        simp only [Nat.add_mod]
        rw [Nat.mod_eq_of_lt]
        exact h3
        norm_num
      have h5 : a ≠ 0 % p := by
        intro h6
        have h7 : ∀ (x : ℕ), x % ((p + 1) * 1) = 0 → x = 0 := by
          intros x
          simp only [Nat.add_mod]
          rw [Nat.mod_eq_of_lt]
          exact h6
          norm_num
        have h8 : a = 0 % p := by
          apply h7
          exact a % ((p + 1) * 1)
        contradiction
      have h9 : z ≠ 0 % p := by
        intro h10
        have h11 : ∀ (x : ℕ), x % ((p + 1) * 1) = 0 → x = 0 := by
          intros x
          simp only [Nat.add_mod]
          rw [Nat.mod_eq_of_lt]
          exact h10
          norm_num
        have h12 : z = 0 % p := by
          apply h11
          exact z % ((p + 1) * 1)
        contradiction
      simp only [h4, h5, h9, not_not, exists_prop]
      refine ⟨⟨a, z⟩, _, _⟩
  
  · -- Case where p = 2
    intro h3
    have h4 : ∀ (x y : ℕ), (x + y) % ((p + 1) * 1) = (y + x) % ((p + 1) * 1) := by
      intros x y
      simp only [Nat.add_mod]
      rw [Nat.mod_eq_of_lt]
      exact h3
      norm_num
    have h5 : a ≠ 0 % p := by
      intro h6
      have h7 : ∀ (x : ℕ), x % ((p + 1) * 1) = 0 → x = 0 := by
        intros x
        simp only [Nat.add_mod]
        rw [Nat.mod_eq_of_lt]
        exact h6
        norm_num
      have h8 : a = 0 % p := by
        apply h7
        exact a % ((p + 1) * 1)
      contradiction
    have h9 : z ≠ 0 % p := by
      intro h10
      have h11 : ∀ (x : ℕ), x % ((p + 1) * 1) = 0 → x = 0 := by
        intros x
        simp only [Nat.add_mod]
        rw [Nat.mod_eq_of_lt]
        exact h10
        norm_num
      have h12 : z = 0 % p := by
        apply h11
        exact z % ((p + 1) * 1)
      contradiction
    simp only [h4, h5, h9, not_not, exists_prop]
    refine ⟨⟨a, 1⟩, _, _⟩

end my_f_p
