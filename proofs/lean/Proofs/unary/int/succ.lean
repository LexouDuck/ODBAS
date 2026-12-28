import Odbas

/-! (ℤ, S) -/

namespace unary.int.succ
open Odbas Odbas.Unary

theorem closed : Closed ((· + 1) : Int → Int) := fun _ => ⟨_, rfl⟩
theorem has_fixed_point : ¬ HasFixedPoint ((· + 1) : Int → Int) := by grind
theorem identity : ¬ Identity ((· + 1) : Int → Int) := by grind
theorem anti_identity : AntiIdentity ((· + 1) : Int → Int) := by intros; grind
theorem involutive : ¬ Involutive ((· + 1) : Int → Int) := by grind
theorem idempotent : ¬ Idempotent ((· + 1) : Int → Int) := by grind
theorem unipotent : ¬ Unipotent ((· + 1) : Int → Int) := fun h => absurd (h 0 1) (by decide)
theorem well_defined : WellDefined ((· + 1) : Int → Int) := by intros; grind
theorem injective : Injective ((· + 1) : Int → Int) := by intros; grind
theorem increasing : Increasing ((· + 1) : Int → Int) := by intros; grind
theorem strictly_increasing : StrictlyIncreasing ((· + 1) : Int → Int) := by intros; grind
theorem decreasing : ¬ Decreasing ((· + 1) : Int → Int) := fun h => absurd (h 0 1) (by decide)
theorem strictly_decreasing : ¬ StrictlyDecreasing ((· + 1) : Int → Int) :=
  fun h => absurd (h 0 1) (by decide)

theorem surjective : Surjective ((· + 1) : Int → Int) := fun a => ⟨a - 1, Int.sub_add_cancel a 1⟩
theorem constant : ¬ Constant ((· + 1) : Int → Int) := fun h => absurd (h 0 1) (by decide)

end unary.int.succ
