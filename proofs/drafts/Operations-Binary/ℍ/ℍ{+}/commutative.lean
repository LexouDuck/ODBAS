import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Quaternions

open Quaternion

lemma quaternion_add_comm (a b : Quaternion ℝ) : a + b = b + a := by
  ext
  all_goals apply add_comm
