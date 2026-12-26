import Mathlib.Data.Set.Basic

-- Define the Boolean set 𝔹 = {⊤, ⊥}
inductive BoolSet
| top : BoolSet
| bot : BoolSet

open BoolSet

-- Define the relation as a set of pairs (endorelation on BoolSet)
def rel (S : Type) := S → S → Prop

-- Define the identity relation on BoolSet
def idRel : rel BoolSet :=
  λ a b => a = b

-- Define the transitivity of incomparability property
def trans_incomp {S : Type} (R : rel S) : Prop :=
  ∀ a b c : S, ¬ R a b ∧ ¬ R b c → ¬ R a c

-- Prove the transitivity of incomparability for the identity relation on BoolSet
theorem idRel_trans_incomp : trans_incomp idRel :=
  fun a b c h =>
    match a, b, c with
    | top, top, top => h.left.elim rfl  -- ¬(top = top) leads to a contradiction
    | top, top, bot => h.left.elim rfl  -- ¬(top = top) leads to a contradiction
    | top, bot, top => h.right.elim rfl -- ¬(bot = bot) leads to a contradiction
    | top, bot, bot => h.right.elim rfl -- ¬(bot = bot) leads to a contradiction
    | bot, top, top => h.left.elim rfl  -- ¬(bot = bot) leads to a contradiction
    | bot, top, bot => h.left.elim rfl  -- ¬(bot = bot) leads to a contradiction
    | bot, bot, top => h.right.elim rfl -- ¬(bot = bot) leads to a contradiction
    | bot, bot, bot => h.right.elim rfl -- ¬(bot = bot) leads to a contradiction

-- Define the universal relation on BoolSet (all pairs relate)
def universalRel : rel BoolSet :=
  λ _ _ => True

-- Prove the transitivity of incomparability for the universal relation on BoolSet
theorem universalRel_trans_incomp : trans_incomp universalRel :=
  fun a b c h => False.elim (h.left trivial)
