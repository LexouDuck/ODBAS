import Mathlib.Logic.Equiv.Basic
import Odbas.Partial

/-! Two operations of which one is the other read from right to left, once the elements are renamed
by `σ`. This is what `a / b`, which is `a × b⁻¹`, and `a \ b`, which is `a⁻¹ × b`, are to each other
for the quaternions, where `σ` is the conjugation. What one has on the left, the other has on the
right. -/

namespace Odbas.Mirror
variable {S T : Type u} {f : S → S → S → Prop} {g : T → T → T → Prop} (σ : S ≃ T)
  (h : ∀ a b c, f a b c ↔ g (σ b) (σ a) (σ c))
include h

/-- Says it all with `f`. -/
local macro "unmirror" : tactic => `(tactic|
  simp only [Partial.Closed, Partial.Neutral, Partial.Unital, Partial.LeftUnital, Partial.RightUnital,
    Partial.Inversible, Partial.LeftInversible, Partial.RightInversible, Partial.WeaklyInversible,
    Partial.Regular, Partial.UniquelyRegular, Partial.LeftCancellative, Partial.RightCancellative,
    Partial.Associative, Partial.Flexible, Partial.Commutative, Partial.Anticommutative,
    Partial.LeftAnticommutative, Partial.RightAnticommutative, Partial.Absorbant,
    Partial.LeftAbsorbant, Partial.RightAbsorbant, Partial.Idempotent, Partial.Conservative,
    Partial.Unipotent, Partial.LeftZeropotent, Partial.RightZeropotent, Partial.WellDefined,
    Partial.LeftUnar, Partial.RightUnar, Partial.LeftZero, Partial.RightZero,
    Partial.LeftAutodistributive, Partial.RightAutodistributive, Partial.LeftAlternative,
    Partial.RightAlternative, Partial.LeftSemimedial, Partial.RightSemimedial, Partial.Medial,
    Partial.JordanIdentity, Partial.Central, Partial.LeftDivisible, Partial.RightDivisible, Unique,
    σ.surjective.forall, σ.surjective.exists, ← h, σ.injective.eq_iff])

theorem unital : Partial.Unital f ↔ Partial.Unital g := by
  unmirror
  simp only [and_comm]
theorem leftUnital : Partial.LeftUnital f ↔ Partial.RightUnital g := by
  unmirror
theorem rightUnital : Partial.RightUnital f ↔ Partial.LeftUnital g := by
  unmirror
theorem inversible : Partial.Inversible f ↔ Partial.Inversible g := by
  unmirror
  simp only [and_comm]
theorem leftInversible : Partial.LeftInversible f ↔ Partial.RightInversible g := by
  unmirror
  simp only [and_comm]
theorem rightInversible : Partial.RightInversible f ↔ Partial.LeftInversible g := by
  unmirror
  simp only [and_comm]
theorem weaklyInversible : Partial.WeaklyInversible f ↔ Partial.WeaklyInversible g := by
  unmirror
  simp only [and_comm, or_comm]
theorem leftCancellative : Partial.LeftCancellative f ↔ Partial.RightCancellative g := by
  unmirror
theorem rightCancellative : Partial.RightCancellative f ↔ Partial.LeftCancellative g := by
  unmirror
theorem closed : Partial.Closed f ↔ Partial.Closed g := by
  unmirror
  constructor <;> intro k a b <;> have := k b a <;> clear k <;> grind
theorem associative : Partial.Associative f ↔ Partial.Associative g := by
  unmirror
  constructor <;> intro k a b c v <;> have := k c b a v <;> clear k <;> grind
theorem flexible : Partial.Flexible f ↔ Partial.Flexible g := by
  unmirror
  constructor <;> intro k a b v <;> have := k a b v <;> clear k <;> grind
theorem commutative : Partial.Commutative f ↔ Partial.Commutative g := by
  unmirror
  constructor <;> intro k a b v <;> have := k b a v <;> clear k <;> grind
theorem anticommutative : Partial.Anticommutative f ↔ Partial.Anticommutative g := by
  unmirror
  simp only [and_comm (a := f _ _ _) (b := f _ _ _)]
  exact exists_congr fun e => and_congr_right fun _ => ⟨fun k a b => let ⟨x, y, p, q, r⟩ := k a b
    ⟨y, x, q, p, r⟩, fun k a b => let ⟨x, y, p, q, r⟩ := k a b; ⟨y, x, q, p, r⟩⟩
theorem leftAnticommutative : Partial.LeftAnticommutative f ↔ Partial.RightAnticommutative g := by
  unmirror
  simp only [and_comm]
theorem rightAnticommutative : Partial.RightAnticommutative f ↔ Partial.LeftAnticommutative g := by
  unmirror
  simp only [and_comm]
theorem absorbant : Partial.Absorbant f ↔ Partial.Absorbant g := by
  unmirror
  simp only [and_comm]
theorem leftAbsorbant : Partial.LeftAbsorbant f ↔ Partial.RightAbsorbant g := by
  unmirror
theorem rightAbsorbant : Partial.RightAbsorbant f ↔ Partial.LeftAbsorbant g := by
  unmirror
theorem idempotent : Partial.Idempotent f ↔ Partial.Idempotent g := by
  unmirror
theorem conservative : Partial.Conservative f ↔ Partial.Conservative g := by
  unmirror
  constructor <;> intro k a b <;> have := k b a <;> clear k <;> grind
theorem unipotent : Partial.Unipotent f ↔ Partial.Unipotent g := by
  unmirror
theorem leftZeropotent : Partial.LeftZeropotent f ↔ Partial.RightZeropotent g := by
  unmirror
theorem rightZeropotent : Partial.RightZeropotent f ↔ Partial.LeftZeropotent g := by
  unmirror
theorem wellDefined : Partial.WellDefined f ↔ Partial.WellDefined g := by
  unmirror
  constructor <;> intro k a b c d x y p q r s <;> exact k b a d c x y q p r s
theorem leftUnar : Partial.LeftUnar f ↔ Partial.RightUnar g := by
  unmirror
theorem rightUnar : Partial.RightUnar f ↔ Partial.LeftUnar g := by
  unmirror
theorem leftZero : Partial.LeftZero f ↔ Partial.RightZero g := by
  unmirror
  constructor <;> intro k a b <;> have := k b a <;> clear k <;> grind
theorem rightZero : Partial.RightZero f ↔ Partial.LeftZero g := by
  unmirror
  constructor <;> intro k a b <;> have := k b a <;> clear k <;> grind
theorem leftAutodistributive : Partial.LeftAutodistributive f ↔ Partial.RightAutodistributive g := by
  unmirror
  constructor <;> intro k a b c v <;> have := k a c b v <;> clear k <;> grind
theorem rightAutodistributive : Partial.RightAutodistributive f ↔ Partial.LeftAutodistributive g := by
  unmirror
  constructor <;> intro k a b c v <;> have := k a c b v <;> clear k <;> grind
theorem leftAlternative : Partial.LeftAlternative f ↔ Partial.RightAlternative g := by
  unmirror
  constructor <;> intro k a b v <;> have := k a b v <;> clear k <;> grind
theorem rightAlternative : Partial.RightAlternative f ↔ Partial.LeftAlternative g := by
  unmirror
  constructor <;> intro k a b v <;> have := k a b v <;> clear k <;> grind
theorem leftSemimedial : Partial.LeftSemimedial f ↔ Partial.RightSemimedial g := by
  unmirror
  constructor <;> intro k a b c v <;> have := k a c b v <;> clear k <;> grind
theorem rightSemimedial : Partial.RightSemimedial f ↔ Partial.LeftSemimedial g := by
  unmirror
  constructor <;> intro k a b c v <;> have := k a c b v <;> clear k <;> grind
theorem medial : Partial.Medial f ↔ Partial.Medial g := by
  unmirror
  constructor <;> intro k a b c d v <;> have := k d c b a v <;> clear k <;> grind
theorem central : Partial.Central f ↔ Partial.Central g := by
  unmirror
  constructor <;> intro k a b c <;> have := k c b a <;> clear k <;> grind
theorem leftDivisible : Partial.LeftDivisible f ↔ Partial.RightDivisible g := by
  unmirror
theorem rightDivisible : Partial.RightDivisible f ↔ Partial.LeftDivisible g := by
  unmirror

end Odbas.Mirror
