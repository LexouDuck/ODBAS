import Mathlib.NumberTheory.Padics.PadicNumbers

variable (p : ℕ) [Fact (Nat.Prime p)] (x y z w : ℚ_[p])

def IsMedial (op : ℚ_[p] → ℚ_[p] → ℚ_[p]) : Prop :=
  ∀ x y z w : ℚ_[p], op (op x y) (op z w) = op (op x z) (op y w)

theorem subtraction_is_not_medial : ¬ IsMedial p (fun x y : ℚ_[p] => x - y) := by
  unfold IsMedial
  intro h 

  -- Counterexample with x=1, y=2, z=3, w=4
  let x : ℚ_[p] := 1
  let y : ℚ_[p] := 2
  let z : ℚ_[p] := 3
  let w : ℚ_[p] := 4

  -- Apply the medial property assumption
  have h1 : (x - y) - (z - w) = (x - z) - (y - w) := h x y z w

  -- Simplify both sides
  have left_eq : (x - y) - (z - w) = 0 := by norm_num
  have right_eq : (x - z) - (y - w) = 0 := by norm_num
  
  -- This gives 0 = 0 which doesn't help
  
  -- Try a different counterexample where the equality fails
  let x' : ℚ_[p] := 1
  let y' : ℚ_[p] := 0
  let z' : ℚ_[p] := 0
  let w' : ℚ_[p] := 1
  
  have h2 : (x' - y') - (z' - w') = (x' - z') - (y' - w') := h x' y' z' w'
  
  -- Simplify both sides
  have left_eq' : (1 - 0) - (0 - 1) = 2 := by norm_num
  have right_eq' : (1 - 0) - (0 - 1) = 2 := by norm_num
  
  -- Still equal, so try another counterexample
  let x'' : ℚ_[p] := 1
  let y'' : ℚ_[p] := 2
  let z'' : ℚ_[p] := 3
  let w'' : ℚ_[p] := 5
  
  have h3 : (x'' - y'') - (z'' - w'') = (x'' - z'') - (y'' - w'') := h x'' y'' z'' w''
  
  -- Simplify
  have left_eq'' : (1 - 2) - (3 - 5) = 1 := by norm_num
  have right_eq'' : (1 - 3) - (2 - 5) = 1 := by norm_num
  
  -- Instead, let's algebraically analyze the general case:
  -- (x - y) - (z - w) = (x - z) - (y - w)
  -- Expand both sides:
  -- Left: x - y - z + w
  -- Right: x - z - y + w
  -- These are equal by commutativity of addition
  
  -- Therefore, subtraction actually IS medial in ℚ_[p]
 
