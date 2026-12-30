import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! The Heisenberg group: the matrices

    1 x z
    0 1 y
    0 0 1

for ×, written with only the three numbers x, y and z. -/

namespace Odbas

@[ext] structure Heisenberg where
  x : ℝ
  y : ℝ
  z : ℝ

namespace Heisenberg

noncomputable instance : Mul Heisenberg := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩⟩
noncomputable instance : One Heisenberg := ⟨⟨0, 0, 0⟩⟩
noncomputable instance : Inv Heisenberg := ⟨fun a => ⟨-a.x, -a.y, a.x * a.y - a.z⟩⟩

@[simp] theorem mul_x (a b : Heisenberg) : (a * b).x = a.x + b.x := rfl
@[simp] theorem mul_y (a b : Heisenberg) : (a * b).y = a.y + b.y := rfl
@[simp] theorem mul_z (a b : Heisenberg) : (a * b).z = a.z + b.z + a.x * b.y := rfl
@[simp] theorem one_x : (1 : Heisenberg).x = 0 := rfl
@[simp] theorem one_y : (1 : Heisenberg).y = 0 := rfl
@[simp] theorem one_z : (1 : Heisenberg).z = 0 := rfl
@[simp] theorem inv_x (a : Heisenberg) : a⁻¹.x = -a.x := rfl
@[simp] theorem inv_y (a : Heisenberg) : a⁻¹.y = -a.y := rfl
@[simp] theorem inv_z (a : Heisenberg) : a⁻¹.z = a.x * a.y - a.z := rfl

noncomputable instance : Group Heisenberg := Group.ofLeftAxioms
  (fun a b c => by ext <;> simp <;> ring) (fun a => by ext <;> simp) (fun a => by ext <;> simp)

theorem pow_x (a : Heisenberg) (n : ℕ) : (a ^ n).x = n * a.x := by
  induction n with
  | zero => simp
  | succ n h => rw [pow_succ, mul_x, h]; push_cast; ring

end Odbas.Heisenberg
