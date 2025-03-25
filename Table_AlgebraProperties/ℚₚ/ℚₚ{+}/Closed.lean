import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (a b c : ℚp p)

 example : (a + b) + b = a + (b + b) := by
   simp [add_assoc]

 -- The closed property holds for a, b, c ∈ ℚₚ with addition as the operation.

 def QpSet : Set (ℚp p) := Set.univ
 theorem qadic_addition_closed : Set.mem_closed (fun x y : ℚp p => x + y) QpSet := by
  unfold QpSet
  simp
  -- Goal is: ∀ (x y : ℚp p), True
  intro x y
  trivial
 theorem qadic_addition_closed' : Set.mem_closed (fun x y : ℚp p => x + y) Type := by
   intro x y
   trivial

 theorem qadic_addition_closed'' : ∀ (x y : ℚp p), x + y ∈ (ℚp p) := by
  intro x y
  exact id
 theorem qadic_associative_addition_closed : ∀ (x y z : ℚp p), (x + y) + z ∈ (ℚp p) := by
   intro x y z
   exact id
 theorem qadic_associative_addition_closed' : ∀ (x y z : ℚp p), x + (y + z) ∈ (ℚp p) := by
   intro x y z
   exact id
