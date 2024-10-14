import Mathlib.Data.Bool.Basic

-- Define the relation R: R(a, b) holds if and only if both are `false` (i.e., `⊥`)
def R : Bool → Bool → Prop
| false, false => true  -- R(⊥, ⊥)
| _, _ => false          -- R(⊤, ⊥), R(⊥, ⊤), R(⊤, ⊤) do not hold

-- Now we will prove the right-euclidean property:
theorem right_euclidean :
  ∀ (a b c : Bool), R a b → R a c → R b c :=
begin
  intros a b c hab hac,
  -- We have to analyze the cases for `a`
  cases a with
  | ff =>  -- Case when `a` is `⊥`
    cases b with
    | ff =>
      cases c with
      | ff =>
        -- Since both b and c are `⊥`, it holds that R b c
        exact rfl
      | tt =>
        -- Impossible case: R(b, c) cannot hold if c is ⊤
        contradiction
    | tt =>
      -- Impossible case: R(a, b) cannot hold if b is ⊤
      contradiction

  | tt =>
    -- Impossible case: R(a, b) cannot hold if a is ⊤
    contradiction
end
