import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Complex.Basic

/-! The Prüfer groups ℤ(p^∞), among the points of the unit circle. -/

namespace Odbas

/-- The complex numbers that give 1 when they are raised to some power of p. -/
def Prufer (p : ℕ) : Subgroup ℂˣ where
  carrier := {z | ∃ k : ℕ, z ^ p ^ k = 1}
  one_mem' := ⟨0, one_pow _⟩
  mul_mem' := fun {a b} ⟨m, h⟩ ⟨n, k⟩ => ⟨m + n, by
    rw [mul_pow, pow_add, pow_mul, h, one_pow, one_mul, mul_comm, pow_mul, k, one_pow]⟩
  inv_mem' := fun {a} ⟨n, h⟩ => ⟨n, by rw [inv_pow, h, inv_one]⟩

end Odbas
