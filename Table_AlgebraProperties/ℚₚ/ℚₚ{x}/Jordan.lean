import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (x y : ℚp p)

 -- Definition of the Jordan Identity for Multiplication
 def IsJordanIdentityMul (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ x y : ℚp p, op (op x y) (op x x) = op x (op y (op x x))

 theorem multiplication_satisfies_jordan_identity : IsJordanIdentityMul (fun x y => x * y) := by
  unfold IsJordanIdentityMul
  intro x y
  -- show (x * y) * (x * x) = x * (y * (x * x))

  -- Use the associativity of multiplication
  rw [mul_assoc]
  rw [mul_assoc]
  
  ring
