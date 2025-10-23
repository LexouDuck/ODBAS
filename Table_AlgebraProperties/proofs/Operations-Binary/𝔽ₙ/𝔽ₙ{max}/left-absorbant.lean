import Mathlib.Data.Set.Basic
import Mathlib.Order.Lattice

-- Define the absorbent property for the max operation
def isAbsorbent {α : Type*} [LinearOrder α] (S : Set α) (z : α) : Prop :=
  ∀ a ∈ S, max z a = z

-- Prove that if z is the maximum element of S, then z is absorbent
theorem maxElementIsAbsorbent {α : Type*} [LinearOrder α] (S : Set α) (z : α) :
  (∀ a ∈ S, z ≥ a) → isAbsorbent S z :=
begin
  intro h,
  intros a ha,
  exact le_max_left z a,
end

-- Prove that if z is absorbent, then z is at least as large as every element of S
theorem absorbentImpliesMaximal {α : Type*} [LinearOrder α] (S : Set α) (z : α) :
  isAbsorbent S z → ∀ a ∈ S, z ≥ a :=
begin
  intro h,
  intros a ha,
  exact le_of_max_eq_left (h a ha),
end

-- Combine the two results to show equivalence
theorem absorbentIffMaxElement {α : Type*} [LinearOrder α] (S : Set α) (z : α) :
  isAbsorbent S z ↔ (∀ a ∈ S, z ≥ a) :=
begin
  split,
  { exact absorbentImpliesMaximal S z },
  { exact maxElementIsAbsorbent S z },
end
