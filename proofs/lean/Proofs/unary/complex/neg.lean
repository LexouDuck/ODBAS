import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.ComplexAsymptotes
import Odbas.FarAway
import Odbas.Functions
import Odbas.NearMisses
import Odbas.Steepness

/-! (ℂ, −…) -/

namespace unary.complex.neg
open Odbas

theorem closed : Odbas.Unary.Closed ((- ·) : ℂ → ℂ) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Odbas.Unary.HasFixedPoint ((- ·) : ℂ → ℂ) := ⟨0, neg_zero⟩

theorem identity : ¬ Odbas.Unary.Identity ((- ·) : ℂ → ℂ) := fun h => by
  have := congrArg Complex.re (h 1); norm_num at this

theorem constant : ¬ Odbas.Unary.Constant ((- ·) : ℂ → ℂ) := fun h => by
  have := congrArg Complex.re (h 0 1); norm_num at this

theorem involutive : Odbas.Unary.Involutive ((- ·) : ℂ → ℂ) := neg_neg

theorem idempotent : ¬ Odbas.Unary.Idempotent ((- ·) : ℂ → ℂ) := fun h => by
  have := congrArg Complex.re (h 1); norm_num at this

theorem unipotent : ¬ Odbas.Unary.Unipotent ((- ·) : ℂ → ℂ) := fun h => by
  have := congrArg Complex.re (h 0 1); norm_num at this

theorem well_defined : Odbas.Unary.WellDefined ((- ·) : ℂ → ℂ) := fun _ _ h => by rw [h]

theorem additive : Odbas.Unary.Additive ((- ·) : ℂ → ℂ) := neg_add

theorem multiplicative : ¬ Odbas.Unary.Multiplicative ((- ·) : ℂ → ℂ) := fun h => by
  have := congrArg Complex.re (h 1 1); norm_num at this

theorem analytic : Odbas.Unary.Analytic ((- ·) : ℂ → ℂ) := fun _ => analyticAt_id.neg

theorem anti_identity_except : Unary.Except.AntiIdentity ((- ·) : ℂ → ℂ) 0 :=
  fun _ h e => h (neg_eq_self.mp e)

theorem has_unique_fixed_point : Unary.HasUniqueFixedPoint ((- ·) : ℂ → ℂ) :=
  ⟨0, neg_zero, fun _ h => self_eq_neg.mp (Eq.symm h)⟩

theorem isometry : Unary.Isometry ((- ·) : ℂ → ℂ) :=
  Steepness.isometry fun a b => dist_neg_neg a b

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic ((- ·) : ℂ → ℂ) :=
  FarAway.continuous continuous_neg

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic ((- ·) : ℂ → ℂ) :=
  FarAway.total_h (FarAway.not_horizontal_complex (FarAway.flees_on FarAway.self (fun n => n) (fun n => -n) (FarAway.away fun n => (Complex.norm_natCast n).ge) (fun n => rfl) fun n => by simp))

theorem obliquely_asymptotic : Unary.ObliquelyAsymptotic ((- ·) : ℂ → ℂ) :=
  FarAway.line (-1) 0 (by norm_num) rfl (.of_forall fun a => by simp)

end unary.complex.neg
