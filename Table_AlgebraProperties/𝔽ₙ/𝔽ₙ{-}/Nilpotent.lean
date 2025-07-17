import Mathlib.Algebra.Group.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

-- Assume we are working in a finite field
universe u
variable {F : Type u} [Field F] [Fintype F]

-- The multiplicative group of a finite field is cyclic
instance : IsCyclic (Fˣ) := Field.instIsCyclicGroupUnitsToField

theorem finite_field_cyclic : ∃ g : Fˣ, ∀ x : Fˣ, ∃ n : ℕ, x = g ^ n := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  use g
  intro x
  have := hg x
  rw [Subgroup.mem_zpowers_iff] at this
  obtain ⟨n, hn⟩ := this
  use n
  exact hn
