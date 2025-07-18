import Mathlib.Data.Real.Basic

structure Quaternion where
  re : ℝ
  i : ℝ
  j : ℝ
  k : ℝ
  deriving Repr

def quaternionMul (q1 q2 : Quaternion) : Quaternion :=
  { re := q1.re * q2.re - q1.i * q2.i - q1.j * q2.j - q1.k * q2.k,
    i  := q1.re * q2.i + q1.i * q2.re + q1.j * q2.k - q1.k * q2.j,
    j  := q1.re * q2.j - q1.i * q2.k + q1.j * q2.re + q1.k * q2.i,
    k  := q1.re * q2.k + q1.i * q2.j - q1.j * q2.i + q1.k * q2.re }

def quaternionAdd (q1 q2 : Quaternion) : Quaternion :=
  { re := q1.re + q2.re,
    i  := q1.i + q2.i,
    j  := q1.j + q2.j,
    k  := q1.k + q2.k }

def zeroQ : Quaternion := ⟨0, 0, 0, 0⟩
def oneQ : Quaternion := ⟨1, 0, 0, 0⟩

lemma quaternion_add_self (q : Quaternion) : quaternionAdd q q = q ↔ q = zeroQ := by
  constructor
  · intro h
    ext
    all_goals
      simp only [quaternionAdd] at h
      have hx := congr_arg (·.re) h <|> congr_arg (·.i) h <|> 
                 congr_arg (·.j) h <|> congr_arg (·.k) h
      simp at hx
      linarith
  · intro h
    rw [h]
    simp [quaternionAdd, zeroQ]

lemma quaternion_mul_self (q : Quaternion) :
    quaternionMul q q = q ↔ q = zeroQ ∨ q = oneQ := by
  constructor
  · intro h
    ext
    set r := q.re with hr
    set i := q.i with hi
    set j := q.j with hj
    set k := q.k with hk
    simp only [quaternionMul] at h
    
    -- Extract component equations
    have eq_re := congr_arg (·.re) h
    have eq_i := congr_arg (·.i) h
    have eq_j := congr_arg (·.j) h
    have eq_k := congr_arg (·.k) h
    simp at eq_re eq_i eq_j eq_k
    
    -- Case analysis
    by_cases h_zero : i = 0 ∧ j = 0 ∧ k = 0
    · -- Pure real case
      rcases h_zero with ⟨hi, hj, hk⟩
      simp [hi, hj, hk] at eq_re
      rw [mul_self_eq_self_iff] at eq_re
      cases eq_re
      · left; ext <;> simp [eq_re, zeroQ]
      · right; ext <;> simp [eq_re, oneQ]
    · -- Non-real case
      have : r = 1/2 := by
        -- From the imaginary component equations
        have : 2 * r * i = i := by linarith [eq_i]
        have : 2 * r * j = j := by linarith [eq_j]
        have : 2 * r * k = k := by linarith [eq_k]
        -- At least one imaginary component is non-zero
        match i, j, k with
        | 0, 0, _ => linarith
        | 0, _, _ => linarith
        | _, _, _ => linarith
      -- Substitute r = 1/2 into real component equation
      rw [this] at eq_re
      norm_num at eq_re
      have : i^2 + j^2 + k^2 = -3/4 := by linarith
      -- Contradiction since squares are non-negative
      have : 0 ≤ i^2 + j^2 + k^2 := by positivity
      linarith
  · intro h
    cases h with
    | inl h => rw [h]; simp [quaternionMul, zeroQ]
    | inr h => rw [h]; simp [quaternionMul, oneQ]
