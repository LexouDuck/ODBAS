import Mathlib.Tactic
import Mathlib.Data.Fin.Basic

/-- Define ZMod p as Fin p, assuming p > 0 -/
def ZMod (p : ℕ) [hp : Fact (p > 0)] : Type := Fin p

namespace ZMod

variable {p : ℕ} [Fact (p > 0)]

instance : Add (ZMod p) where
  add x y := Fin.ofNat (x.val + y.val)

instance : Sub (ZMod p) where
  sub x y := Fin.ofNat (x.val - y.val)

instance : Neg (ZMod p) where
  neg x := Fin.ofNat (-x.val)

instance : Mul (ZMod p) where
  mul x y := Fin.ofNat (x.val * y.val)

instance : OfNat (ZMod p) n where
  ofNat n := Fin.ofNat n

instance : NatCast (ZMod p) where
  natCast n := Fin.ofNat n

-- Associativity (as you defined it):
theorem add_assoc_special (a b : ZMod p) : (a + b) + b = a + (b + b) := by
  apply Fin.eq_of_val_eq
  simp [Add.add]
  norm_cast
  ring

-- Associativity:
theorem add_assoc_general (a b c : ZMod p) : (a + b) + c = a + (b + c) := by
  apply Fin.eq_of_val_eq
  simp [Add.add]
  norm_cast
  ring

-- Negation of the Commutative Theorem, for p > 2
theorem not_anticommutative (hp2 : Fact (p > 2)) : ¬(∀ a b : ZMod p, a + b = - (b + a)) := by
  intro h
  -- Pick 1 and 2 in ZMod p as a test
  let a : ZMod p := 1
  let b : ZMod p := 2
  specialize h a b
  apply Fin.eq_of_val_eq at h

  -- Simplify both sides down to integers
  simp [Add.add, Neg.neg] at h
  norm_cast at h
  -- Now the claim is that 1 + 2 = - (2 + 1) which implies that 2 * 3 = 0 mod p.
  have h' : (1 + 2) + (1 + 2) = 0 := by
      have h2 : 1 + 2 = - (2 + 1) := by assumption
      simp [Add.add] at h2
      norm_cast at h2
      have h3 : 3 = -3 % p := by assumption
      simp [Add.add]
      norm_cast
      ring

  -- Given 2*3 = 0, then what values of p does that hold for?
  have h2 : (3 + 3) % p = (0 : Nat) % p := by
    simp [Add.add]
    norm_cast
    ring

  have h3 : (6:Nat) % p = 0 % p := by assumption
  -- have h4 : 6=0 % p
  have h4 : p ≤ 6 := by
     rw [<- Nat.mod_eq_zero] at h3
     have h5 : p ∣ 6 := by assumption
     cases Nat.exists_eq_mul_right.mp h5 with
       | intro k h6 =>
         rw [h6] at h3
         cases Nat.eq_one_or_pos k with
           | inl h7 =>
               simp [<-h7]
               norm_cast
               ring
           | inr h7 =>
             have h8: 1 ≤ k := by assumption
             simp at h7
             have h9 : 1 * p ≤ k * p := Nat.mul_le_mul_right h7 p
             norm_cast
             assumption
  have h5: p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=1 ∨ p=2 := by
        have h9 : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p=6 := by
          have h10 : p ≤ 6 := by assumption
          exact Nat.eq_zero_or_pos p
        cases h9 with
          | inl h10 =>
               have h11: Fact (p>0) := Fact.mk (Nat.zero_lt_succ 0)
               have h12 : Fact (p=0) := Fact.mk h10
               have h13 : Fact (p > 0) = False := by simp [Nat.gt_of_lt (Nat.zero_lt_succ 0)]
               have h14 : False := (not_false_iff (¬Fact (0>0) )) h12
               exact h14
               -- exact Nat.casesOn (Nat.le_total 0 p) 3
          | inr h10 =>
             cases h10 with
              | inl h11 =>
                left
                left
                left
                left
                left
                left
                assumption
              | inr h11 =>
                  cases h11 with
                    | inl h12 =>
                        left
                        left
                        left
                        left
                        left
                        right
                        assumption
                    | inr h12 =>
                        cases h12 with
                          | inl h13 =>
                            left
                            left
                            left
                            left
                            right
                            assumption
                          | inr h13 =>
                              cases h13 with
                                | inl h14 =>
                                    left
                                    left
                                    left
                                    right
                                    assumption
                                | inr h14 =>
                                      cases h14 with
                                        | inl h15 =>
                                          left
                                          left
                                          right
                                          assumption
                                        | inr h15 =>
                                            cases h15 with
                                              | inl h16 =>
                                                left
                                                right
                                                assumption
                                              | inr h16 =>
                                                right
                                                assumption
                                                -- rw <- Nat.eq_zero_or_eq_succ_of_le h5


  have h6 : p > 2 := by assumption
  cases h5 with
    | inl h7 =>
       have h8 : 3 > 2 := Nat.succ_lt_succ (Nat.zero_lt_succ 1)
       have h9 : False :=  Nat.ne_of_gt h8 (Eq.symm h7)
       assumption

    | inr h7 =>
     cases h7 with
      | inl h8 =>
         have h9 : 4 > 2 := Nat.succ_lt_succ (Nat.zero_lt_succ 1)
         have h10 : False :=  Nat.ne_of_gt h9 (Eq.symm h8)
         assumption
      | inr h8 =>
        cases h8 with
          | inl h9 =>
            have h10 : 5 > 2 := Nat.succ_lt_succ (Nat.zero_lt_succ 1)
            have h11 : False :=  Nat.ne_of_gt h10 (Eq.symm h9)
            assumption

          | inr h9 =>
             cases h9 with
              | inl h10 =>
                 have h11 : 6 > 2 := Nat.succ_lt_succ (Nat.zero_lt_succ 1)
                 have h12 : False :=  Nat.ne_of_gt h11 (Eq.symm h10)
                 assumption

              | inr h10 =>
                 cases h10 with
                  | inl h11 =>
                    have h12 : 1 > 2 := Nat.succ_lt_succ (Nat.zero_lt_succ 1)
                    have h13 : False :=  Nat.ne_of_gt h12 (Eq.symm h11)
                    assumption

                  | inr h11 =>
                      have h12 : 2 > 2 := Nat.succ_lt_succ (Nat.zero_lt_succ 1)
                      have h13 : False :=  Nat.ne_of_gt h12 (Eq.symm h11)
                      assumption

end ZMod
