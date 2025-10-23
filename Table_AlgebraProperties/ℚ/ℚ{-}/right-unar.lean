import Mathlib.Data.Real.Basic

def autodistributive {α : Type} (op : α → α → α) : Prop :=
  ∀ a b c : α, op a (op b c) = op (op a b) (op a c)

def subtraction (x y : ℝ) : ℝ := x - y

theorem subtraction_not_autodistributive : ¬ autodistributive subtraction := by
  -- To prove that it's not autodistributive, we need to find a counterexample
  unfold autodistributive
  push_neg  -- equivalent to `simp only [not_forall]`

  use 1, 2, 3

  -- Show that 1 - (2 - 3) ≠ (1 - 2) - (1 - 3)
  simp [subtraction]  
  norm_num           
  exact Real.one_ne_negOne  --Show 1 != -1.  `norm_num` can't automatically solve this over reals

  -- Alternative proof (using a direct calculation to arrive at a contradiction)
  -- intro h
  -- simp [subtraction] at h
  -- norm_num at h
  -- exact Real.one_eq_negOne.mp h
