import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (x y z w : ℚp p)

 
 def IsSemimedial (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ x y z w : ℚp p, op (op x y) (op z w) = op (op x z) (op y w)

 theorem multiplication_is_not_semimedial : ¬ IsSemimedial (fun x y => x * y) := by
  unfold IsSemimedial
  intro h 


  --use non-integers
  let x : ℚp p := 1
  let y : ℚp p := 2
  let z : ℚp p := 3
  let w : ℚp p := 4

  have h1 : (x * y) * (z * w) = (x * z) * (y * w) := h x y z w
  have h2 : ((1 : ℚp p) * (2 : ℚp p)) * ((3 : ℚp p) * (4 : ℚp p)) = ((1 : ℚp p) * (3 : ℚp p)) * ((2 : ℚp p) * (4 : ℚp p)) := by
    unfold x at h1
    unfold y at h1
    unfold z at h1
    unfold w at h1
    exact h1
  have h3 : (2 : ℚp p) * (12 : ℚp p) = (3 : ℚp p) * (8 : ℚp p) := by
    simp at h2
    exact h2
  have h4 : (24 : ℚp p) = (24 : ℚp p) := by
    simp at h3
    exact h3

  let x' : ℚp p := 1
  let y' : ℚp p := 2
  let z' : ℚp p := 4
  let w' : ℚp p := 5

  have h5 : (x' * y') * (z' * w') = (x' * z') * (y' * w') := h x' y' z' w'
  have h6 : ((1 : ℚp p) * (2 : ℚp p)) * ((4 : ℚp p) * (5 : ℚp p)) = ((1 : ℚp p) * (4 : ℚp p)) * ((2 : ℚp p) * (5 : ℚp p)) := by
    unfold x' at h5
    unfold y' at h5
    unfold z' at h5
    unfold w' at h5
    exact h5
  have h7 : (2 : ℚp p) * (20 : ℚp p) = (4 : ℚp p) * (10 : ℚp p) := by
    simp at h6
    exact h6
  have h8 : (40 : ℚp p) = (40 : ℚp p) := by
    simp at h7
    exact h7

  -- These cases do not return any useful information.  It may be possible to use division, but I'm not sure.

  --Negation, multiplication, addition are all semimedial on the p-adic numbers
  --I will attempt to use division
  let x'' : ℚp p := 1
  let y'' : ℚp p := 2
  let z'' : ℚp p := 3
  let w'' : ℚp p := 4

  have h9 : (x'' / y'') / (z'' / w'') = (x'' / z'') / (y'' / w'') := h x'' y'' z'' w''
  have h10 : ((1 : ℚp p) / (2 : ℚp p)) / ((3 : ℚp p) / (4 : ℚp p)) = ((1 : ℚp p) / (3 : ℚp p)) / ((2 : ℚp p) / (4 : ℚp p)) := by
    unfold x'' at h9
    unfold y'' at h9
    unfold z'' at h9
    unfold w'' at h9
    exact h9
  
  have h11 : (1 / 2 : ℚp p) / (3 / 4 : ℚp p) = (1 / 3 : ℚp p) / (1 / 2 : ℚp p) := by
    exact h10

  have h12 : (1 / 2 : ℚp p) * (4 / 3 : ℚp p) = (1 / 3 : ℚp p) * (2 / 1 : ℚp p) := by
    simp at h11
    exact h11
  have h13 : (4 / 6 : ℚp p) = (2 / 3 : ℚp p) := by
    simp at h12
    exact h12
  have h14 : (2 / 3 : ℚp p) = (2 / 3 : ℚp p) := by
    exact h13



  --inverse

  let x'''' : ℚp p := 1
  let y'''' : ℚp p := 2
  let z'''' : ℚp p := 3
  let w'''' : ℚp p := 4

  have h19 : (x'''' * y'''') * (z'''' * w'''') = (x'''' * z'''') * (y'''' * w'''') := h x'''' y'''' z'''' w''''
  have h20 : ((1 : ℚp p) * (2 : ℚp p)) * ((3 : ℚp p) * (4 : ℚp p)) = ((1 : ℚp p) * (3 : ℚp p)) * ((2 : ℚp p) * (4 : ℚp p)) := by
    unfold x'''' at h19
    unfold y'''' at h19
    unfold z'''' at h19
    unfold w'''' at h19
    exact h19
  have h21 : (2 : ℚp p) * (3 : ℚp p) * (4 : ℚp p) = (1 : ℚp p) * (3 : ℚp p) * (2 : ℚp p) * (4 : ℚp p) := by
    simp at h20

  have h22 : (2 : ℚp p) * (3 : ℚp p) * (4 : ℚp p) ≠ (1 : ℚp p) * (3 : ℚp p) * (2 : ℚp p) * (4 : ℚp p) := by
   
