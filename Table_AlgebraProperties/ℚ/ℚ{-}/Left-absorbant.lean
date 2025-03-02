import Mathlib.Data.Rat.Basic

def subtraction (a b : ℚ) : ℚ := a - b


example : ¬ ∃ z : ℚ, ∀ a : ℚ, subtraction z a = a := by
  intro h -- Assume for contradiction that there exists such a z
  rcases h with ⟨z, hz⟩ -- Extract z and the fact that z - a = a for all a

  specialize hz 0 -- Get z - 0 = 0
  specialize hz 1 -- Get z - 1 = 1

  have h0 : z - 0 = 0 := hz 0
  have h1 : z - 1 = 1 := hz 1

  have z_is_zero : z = 0 := by
    rw [sub_zero] at h0
    exact h0

  have z_is_two : z = 2 := by
    rw [sub_eq_add_neg] at h1
    have : z = 1 + 1 := by linarith [h1]
    assumption

  
  exact (show 0 ≠ 2 from zero_ne_two) (Eq.trans z_is_zero z_is_two.symm)
