import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (a b c : ℚp p)

 example : (a + b) + b = a + (b + b) := by
   simp [add_assoc]

 def QpSet : Set (ℚp p) := Set.univ

 theorem qadic_subtraction_closed : Set.mem_closed (fun x y : ℚp p => x - y) QpSet := by
  unfold QpSet
  simp
  -- Goal is: ∀ (x y : ℚp p), True
  intro x y
  trivial
 theorem qadic_subtraction_closed' : Set.mem_closed (fun x y : ℚp p => x - y) Type := by
   intro x y
   trivial

 theorem qadic_subtraction_closed'' : ∀ (x y : ℚp p), x - y ∈ (ℚp p) := by
  intro x y
  exact id

 --Theorem to show closure under the left side of the associative property
 theorem qadic_associative_subtraction_closed : ∀ (x y z : ℚp p), (x - y) - z ∈ (ℚp p) := by
   intro x y z
   exact id

 --Theorem to show closure under the right side of the associative property
 theorem qadic_associative_subtraction_closed' : ∀ (x y z : ℚp p), x - (y - z) ∈ (ℚp p) := by
   intro x y z
   exact id
