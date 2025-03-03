import Mathlib.Data.Rat.Basic

 def jordan_identity (a b : ℚ) : Prop :=
   (a * b) * b = a * (b * b)

 def associativity (a b c : ℚ) : Prop :=
   (a * b) * c = a * (b * c)

 theorem jordan_identity_holds : ∀ (a b : ℚ), jordan_identity a b := by
   intro a b
   -- Use associativity of multiplication to prove the Jordan identity
   have h : (a * b) * b = a * (b * b) := mul_assoc a b b
   exact h

 theorem associativity_holds : ∀ (a b c : ℚ), associativity a b c := by
   intro a b c
   exact mul_assoc a b c
 
 #eval jordan_identity (1/2 : ℚ) (3/4 : ℚ)
 #eval jordan_identity_holds (1/2 : ℚ) (3/4 : ℚ)
 #eval associativity_holds (1/2 : ℚ) (3/4 : ℚ) (5/6 : ℚ)
