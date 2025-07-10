import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.LibrarySearch

/-- Configurable subtraction operation -/
@[flexible] def sub (a b : ℕ) : ℕ := a - b

/-- Theorem showing the non-associativity-like property of subtraction -/
theorem sub_sub_property (a b : ℕ) : 
    (sub (sub a b) a = sub a (sub b a)) ↔ (b = 0 ∨ a = b) := by
  cases Nat.le_total b a with
  | inl h_le =>  -- Case when b ≤ a
    rw [sub, sub, sub, Nat.sub_sub_self h_le]
    cases Nat.eq_zero_or_pos (b - a) with
    | inl h_eq =>  -- Subcase when b - a = 0
      rw [h_eq, Nat.sub_zero, Nat.sub_eq_zero_iff_le]
      exact ⟨fun h => Or.inr (Nat.le_antisymm h_le (Nat.le_of_sub_eq_zero h_eq)), 
             fun h => h.elim (fun hb => by simp [hb]) (fun hab => by simp [hab])⟩
    | inr h_pos =>  -- Subcase when b - a > 0
      simp [Nat.sub_sub, Nat.sub_eq_zero_of_le (Nat.sub_le a b)]
      exact ⟨fun _ => False.elim (h_pos.ne' rfl), fun _ => by simp⟩
  | inr h_lt =>  -- Case when b > a
    have hb : sub a b = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt h_lt)
    simp [sub, hb, Nat.zero_sub, Nat.sub_eq_zero_of_le (Nat.le_of_lt h_lt)]
    exact ⟨fun h => by linarith, fun h => h.elim (fun hb => by simp [hb]) 
             (fun hab => by linarith)⟩

-- Example showing the equality fails for most values
example : ¬ ∀ a b : ℕ, sub (sub a b) a = sub a (sub b a) := by
  push_neg
  use 5, 3
  rw [sub_sub_property]
  norm_num
