import Mathlib.Data.Bool

def B : Type := Bool

-- Define the relation 'not_superset' as a relation where 'true' relates to 'true'
def not_superset : B → B → Prop
| true, true => true
| _, _ => false

-- Prove left-uniqueness
theorem left_unique_not_superset (a b c : B) :
  not_superset a b ∧ not_superset a c → b = c :=
begin
  cases a; 
  { -- Case a = false
    simp at *; 
    exact false.elim (not_superset a b) },
  { -- Case a = true
    simp [not_superset]; 
    intro h;
    cases h; 
    exact (true_eq_true).symm }
end

-- Prove not right-uniqueness (one-to-many)
theorem not_right_unique_not_superset (a b c : B) :
  not_superset b a ∧ not_superset c a → b ≠ c :=
begin
  cases a; 
  { -- Case a = false
    simp at *; 
    exact false.elim (not_superset b a) },
  { -- Case a = true
    simp [not_superset]; 
    intro h;
    cases h; 
    exact (false.elim (not_superset b a)).symm }
end
