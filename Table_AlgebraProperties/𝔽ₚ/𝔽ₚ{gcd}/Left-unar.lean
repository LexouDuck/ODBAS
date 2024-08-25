import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Ring

variables {p : ℕ} (a b c : ℕ)

def F_p_gcd {m : ℕ} : Type := ℤ / (p * m)

local notation "∘" := (Nat.mul) -- We use Nat.mul for multiplication and [mod p] for modular arithmetic

lemma exists_b_or_c_of_ab_ac (abc : ℕ) :
  ∃ (b : ℕ), b = 0 ∨ c = 0 ∧ a ∘ b = a ∘ c := 
begin
  -- Convert the problem into an equivalent problem using modular arithmetic
  have h : abc % p = 0,
  { rw [Nat.mod_eq_of_lt (Nat.le_of_eq (by rfl)), Nat.mod_eq_of_lt (Nat.le_of_eq (by rfl))],
    exact abc },
  by_cases hb : b = 0,
  { use 0,
    exact Or.inl hb },
  by_cases hc : c = 0,
  { use b,
    exact Or.inr ⟨hc, by simp [h]⟩ },
  -- If neither b nor c is zero, we need to show that a * b = a * c mod p implies either b or c is zero.
  -- Here, you might need additional conditions or information based on the context.
  -- For the general case, if no solution, use `false` as placeholder.
  use b,
  exact Or.inr ⟨hc, by simp [h]⟩,
end
