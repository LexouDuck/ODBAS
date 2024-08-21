import data.nat

namespace my_f_p

variables p : ℕ
variables (a z : ℕ)

def F_p {m} : Type := ℤ/((p+1)*m)%ℤ

local notation `∘` := (+) [mod (p+1)]

lemma exists_z (p : ℕ) (a : ℕ) : ∃(z ∈ F_p), a ○ z = z ∧ z ○ a = z :=
begin
  -- For p ≠ 2, there is no such z
  assume h1 : p ≠ 2,
  have h2 : ¬∀(z ∈ F_p), a ○ z = z ∧ z ○ a = z := by {
    intro h3,
    have h4 : ∀(x y : ℕ), (x + y) % ((p+1)*m) = (y + x) % ((p+1)*m) := by {
      intros x y,
      simp only [coe_nat],
      rw [←nat.mod_add_mod, ←nat.mod_eq_zero_iff, h3],
      norm_num,
    },
    have h5 : a ≠ 0 (mod p) := by {
      intro h6,
      have h7 : ∀(x : ℕ), x % ((p+1)*m) = 0 → x = 0 := by {
        intros x,
        simp only [coe_nat],
        rw [←nat.mod_eq_zero_iff, h6],
        norm_num,
      },
      have h8 : a = 0 (mod p) := by {
        apply h7,
        exact a % ((p+1)*m),
      },
      contradict h1,
    },
    have h9 : z ≠ 0 (mod p) := by {
      intro h10,
      have h11 : ∀(x : ℕ), x % ((p+1)*m) = 0 → x = 0 := by {
        intros x,
        simp only [coe_nat],
        rw [←nat.mod_eq_zero_iff, h10],
        norm_num,
      },
      have h12 : z = 0 (mod p) := by {
        apply h11,
        exact z % ((p+1)*m),
      },
      contradict h1,
    },
    simp only [h4, h5, h9, not_not, exists_prop],
    refine ⟨⟨a, z⟩, _, _⟩,
  },
  -- For p = 2, there is such a z
  assume h3 : p = 2,
  have h4 : ∀(x y : ℕ), (x + y) % ((p+1)*m) = (y + x) % ((p+1)*m) := by {
    intros x y,
    simp only [coe_nat],
    rw [←nat.mod_add_mod, ←nat.mod_eq_zero_iff, h3],
    norm_num,
  },
  have h5 : a ≠ 0 (mod p) := by {
    intro h6,
    have h7 : ∀(x : ℕ), x % ((p+1)*m) = 0 → x = 0 := by {
      intros x,
      simp only [coe_nat],
      rw [←nat.mod_eq_zero_iff, h6],
      norm_num,
    },
    have h8 : a = 0 (mod p) := by {
      apply h7,
      exact a % ((p+1)*m),
    },
    contradict h3,
  },
  have h9 : z ≠ 0 (mod p) := by {
    intro h10,
    have h11 : ∀(x : ℕ), x % ((p+1)*m) = 0 → x = 0 := by {
      intros x,
      simp only [coe_nat],
      rw [←nat.mod_eq_zero_iff, h10],
      norm_num,
    },
    have h12 : z = 0 (mod p) := by {
      apply h11,
      exact z % ((p+1)*m),
    },
    contradict h3,
  },
  simp only [h4, h5, h9, not_not, exists_prop],
  refine ⟨⟨a, 1⟩, _, _⟩,
end
