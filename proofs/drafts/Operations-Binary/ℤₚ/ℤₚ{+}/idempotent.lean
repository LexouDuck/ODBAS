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

-- Theorem: The idempotent property a + a = a holds only for a = 0.
theorem idempotent_only_zero (a : ZMod p) : a + a = a ↔ a = 0 := by
  apply Iff.intro
  · intro h
    apply Fin.eq_of_val_eq at h
    simp [Add.add] at h
    norm_cast at h
    have h' : (a.val + a.val) % p = a.val := h

    -- This is the trick: 2*a.val % p = a.val  => a.val = 0

    have : a.val < p := a.isLt
    have : a.val + a.val < 2 * p := Nat.add_lt_add a.isLt a.isLt

    cases Nat.eq_or_lt_of_le (Nat.mod_le (a.val + a.val) p) with
    | inl h1 =>
       have h2 : a.val + a.val = a.val := by assumption
       linarith
    | inr h1 =>
      have h2 : (a.val + a.val) = a.val + p := by
        rw [<- Nat.mod_add_div (a.val + a.val) p] at h'
        simp at h'
        cases Nat.exists_eq_add_of_le (Nat.mod_le (a.val + a.val) p) with
        | intro k h3 =>
          subst h3
          simp at h'
          exact h'
      linarith

  · intro h
    rw [h]
    simp [Add.add, OfNat.ofNat]
    apply Fin.eq_of_val_eq
    simp
    norm_cast
    ring


end ZMod
