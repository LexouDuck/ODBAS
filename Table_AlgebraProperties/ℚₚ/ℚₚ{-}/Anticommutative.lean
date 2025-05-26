import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (a b c : ℚp p)

 def IsAnticommutative (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ a b : ℚp p, op a b = - op b a

 theorem subtraction_is_anticommutative : IsAnticommutative (fun x y => x - y) := by
  unfold IsAnticommutative
  intro a b
  -- Show a - b = - (b - a)
  -- Use the definition of subtraction: a - b = a + (-b)
  -- - (b - a) = - (b + (-a)) = -b + a = a + (-b)
  -- Therefore, a - b = - (b - a)

  have : -(b - a) = a - b := by
    ring_nf

  exact this

  -- alternative and more succinct proof:
  --intro a b
  --ring_nf

 --theorem subtraction_is_anticommutative' : IsAnticommutative (fun x y => x - y) := by
 -- unfold IsAnticommutative
 -- intro a b
 -- ring_nf -- This tactic directly proves a - b = - (b - a)
