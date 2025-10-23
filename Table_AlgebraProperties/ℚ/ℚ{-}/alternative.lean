import Mathlib.Axiom.SetTheory.ZFC
 
 universe u
 def BinaryOp (α : Type u) : Type u := α → α → α
 def Alternative (α : Type u) (op : BinaryOp α) : Prop :=
   ∀ a b : α, op a (op a b) = op (op a a) b ∧ op (op a b) b = op a (op b b)

 structure AlgebraicStructure (α : Type u) where
    carrier : α
   op : BinaryOp α

 def statement (α : Type u) (op : BinaryOp α) : Prop :=
   ∀ (a b c d : α), Alternative α op

 def counterExampleOp : BinaryOp Bool :=
  fun (x y : Bool) => not (x && y)   -- NAND operation

 example : ¬ statement Bool counterExampleOp := by
  unfold statement
  unfold Alternative
  push_neg

 
  use true, true, true, true

  simp [counterExampleOp] at *
  simp [Bool.true_eq_true]

  -- Now the goal is: ¬ (True ∧ True)
  simp



 def simpleOperation : BinaryOp Bool := fun _ _ => true

 example : ¬ statement Bool simpleOperation := by
    unfold statement
    unfold Alternative
    push_neg

    use true, true, true, true

    simp [simpleOperation] at *
    -- Now the goal is:
    --  ¬ (true = true ∧ true = true)
    simp
   

 def subtractionOp : BinaryOp Nat := fun a b => a - b

 example : ¬ statement Nat subtractionOp := by
    unfold statement
    unfold Alternative
    push_neg

    use 0, 1, 2, 3

    simp [subtractionOp] at *

    -- The goal is now
    -- ¬ (0 - (0 - 1) = (0 - 0) - 1 ∧ 0 - (1 - 1) = (0 - 1) - 1)

    -- Reduce the expressions
    simp [Nat.sub]

    -- Now the goal is
    -- ¬ (1 = 0 - 1 ∧ 0 = 0 - 1)

    -- Reduce again
    simp [Nat.sub]

    -- Now the goal is
    -- ¬ (1 = 0 ∧ 0 = 0)
    -- which is 1 ≠ 0 ∧ 0 = 0
    simp
