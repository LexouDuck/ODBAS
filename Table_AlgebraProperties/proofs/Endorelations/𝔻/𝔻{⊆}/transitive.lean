import Mathlib.SetTheory.Basic

-- Define a general endorelation R on a set 𝔻
variable {𝔻 : Type} [Set 𝔻]

-- Define an endorelation as symmetric
def endorelation (R : 𝔻 → 𝔻 → Prop) := ∀ a b : 𝔻, R a b → R b a

-- Prove that if an endorelation is symmetric and transitive, then it holds for specific R
theorem endorelation_transitive (R : 𝔻 → 𝔻 → Prop) (a b c : 𝔻)
  (symm_R : endorelation R) (trans_R : ∀ {x y z : 𝔻}, R x y → R y z → R x z)
  (h1 : R a b) (h2 : R b c) :
  R a c :=
begin
  -- Use the transitivity of R directly
  exact trans_R h1 h2,
end
