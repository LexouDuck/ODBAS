import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (a b c : ℚp p)

 -- Since ℚₚ is a field, addition is associative by definition. Therefore, for all a, b, c ∈ ℚₚ:
 -- (a + b) + c = a + (b + c)
 def IsAssociative (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ a b c : ℚp p, op (op a b) c = op a (op b c)
 theorem addition_is_associative : IsAssociative (fun x y => x + y) := by
  unfold IsAssociative
  intro a b c
  simp [add_assoc] -- Lean knows that addition is associative and uses add_assoc

 theorem addition_is_associative' : IsAssociative (fun x y => x + y) := by
    unfold IsAssociative
    intro a b c
    apply add_assoc

 theorem addition_is_associative'' : IsAssociative (fun x y => x + y) := by
    unfold IsAssociative
    intro a b c
    refl
