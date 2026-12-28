/-! The hands of rock paper scissors, and of its extension with Spock and the lizard. -/

namespace Odbas

inductive Hand | rock | paper | scissors
  deriving DecidableEq

instance (p : Hand → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (p .rock ∧ p .paper ∧ p .scissors) ⟨fun ⟨h0, h1, h2⟩ x => by cases x <;> assumption, fun h => ⟨h _, h _, h _⟩⟩
instance (p : Hand → Prop) [DecidablePred p] : Decidable (∃ x, p x) :=
  decidable_of_iff (¬ ∀ x, ¬ p x) (by simp)

def Hand.beats : Hand → Hand → Bool
  | .rock, .scissors => true
  | .paper, .rock => true
  | .scissors, .paper => true
  | _, _ => false
/-- The winner, or either when they are equal. -/
def Hand.vs (a b : Hand) : Hand := if beats b a then b else a

inductive Hand5 | rock | paper | scissors | Spock | lizard
  deriving DecidableEq

instance (p : Hand5 → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (p .rock ∧ p .paper ∧ p .scissors ∧ p .Spock ∧ p .lizard) ⟨fun ⟨h0, h1, h2, h3, h4⟩ x => by cases x <;> assumption, fun h => ⟨h _, h _, h _, h _, h _⟩⟩
instance (p : Hand5 → Prop) [DecidablePred p] : Decidable (∃ x, p x) :=
  decidable_of_iff (¬ ∀ x, ¬ p x) (by simp)

def Hand5.beats : Hand5 → Hand5 → Bool
  | .rock, .scissors | .rock, .lizard => true
  | .paper, .rock | .paper, .Spock => true
  | .scissors, .paper | .scissors, .lizard => true
  | .Spock, .rock | .Spock, .scissors => true
  | .lizard, .paper | .lizard, .Spock => true
  | _, _ => false
/-- The winner, or either when they are equal. -/
def Hand5.vs (a b : Hand5) : Hand5 := if beats b a then b else a

end Odbas
