import Odbas.Binary

/-! The rules of `data/rules.toml` for the `binary` kind. -/

namespace rules.binary
open Odbas Odbas.Binary
variable {S : Type u} (op : S → S → S)

theorem unital_imp_left_unital :
    Unital op → LeftUnital op := by
  intro ⟨e, h, _⟩
  exact ⟨e, fun a => (h a).2, fun y hy => by rw [← (h y).1, hy e]⟩

theorem unital_imp_right_unital :
    Unital op → RightUnital op := by
  intro ⟨e, h, _⟩
  exact ⟨e, fun a => (h a).1, fun y hy => by rw [← (h y).2, hy e]⟩

theorem left_unital_and_right_unital_imp_unital :
    LeftUnital op → RightUnital op → Unital op := by
  intro ⟨l, hl, _⟩ ⟨r, hr, u⟩
  have e : l = r := by rw [← hr l, hl r]
  subst e
  exact ⟨l, fun a => ⟨hr a, hl a⟩, fun y hy => u y fun a => (hy a).1⟩

theorem inversible_imp_left_inversible :
    Inversible op → LeftInversible op := by
  intro ⟨e, n, h⟩
  exact ⟨e, n, fun a => (h a).imp fun _ h => h.2⟩

theorem inversible_imp_right_inversible :
    Inversible op → RightInversible op := by
  intro ⟨e, n, h⟩
  exact ⟨e, n, fun a => (h a).imp fun _ h => h.1⟩

/-- What the rules about inverses share: if e is neutral, it is the only one. -/
private theorem unital_of {e : S} (n : Neutral op e) : Unital op :=
  ⟨e, n, fun y h => by rw [← (n y).2, (h e).1]⟩

theorem centerless_imp_unital : Centerless op → Unital op := fun ⟨_, n, _⟩ => unital_of op n
theorem commutative_and_centerless_imp_idempotent : Commutative op → Centerless op → Idempotent op :=
  fun c ⟨e, n, h⟩ a => by rw [h a (c a), (n e).1]
theorem commutative_and_centerless_imp_unipotent : Commutative op → Centerless op → Unipotent op :=
  fun c ⟨_, _, h⟩ a b => by rw [h a (c a), h b (c b)]
theorem inversible_imp_unital :
    Inversible op → Unital op := fun ⟨_, n, _⟩ => unital_of op n
theorem left_inversible_imp_unital :
    LeftInversible op → Unital op := fun ⟨_, n, _⟩ => unital_of op n
theorem right_inversible_imp_unital :
    RightInversible op → Unital op := fun ⟨_, n, _⟩ => unital_of op n
theorem periodic_imp_unital :
    Periodic op → Unital op := fun ⟨_, n, _⟩ => unital_of op n

theorem inversible_imp_weakly_inversible :
    Inversible op → WeaklyInversible op := fun ⟨e, n, h⟩ => ⟨e, .inl fun a => (n a).2, h⟩

theorem unital_and_weakly_inversible_imp_inversible :
    Unital op → WeaklyInversible op → Inversible op := by
  intro ⟨i, hi, _⟩ ⟨e, n, h⟩
  have : e = i := n.elim (fun n => by rw [← n i, (hi e).1]) fun n => by rw [← n i, (hi e).2]
  subst this
  exact ⟨e, hi, h⟩

theorem associative_and_left_inversible_imp_inversible :
    Associative op → LeftInversible op → Inversible op := by
  intro s ⟨e, n, h⟩
  refine ⟨e, n, fun a => ?_⟩
  have ⟨b, hb⟩ := h a
  have ⟨c, hc⟩ := h b
  have : c = a := by rw [← (n c).1, ← hb, ← s, hc, (n a).2]
  subst this
  exact ⟨b, hc, hb⟩

theorem associative_and_right_inversible_imp_inversible :
    Associative op → RightInversible op → Inversible op := by
  intro s ⟨e, n, h⟩
  refine ⟨e, n, fun a => ?_⟩
  have ⟨b, hb⟩ := h a
  have ⟨c, hc⟩ := h b
  have : a = c := by rw [← (n a).1, ← hc, ← s, hb, (n c).2]
  subst this
  exact ⟨b, hb, hc⟩

theorem anticommutative_imp_inversible :
    Anticommutative op → Inversible op := fun ⟨e, n, h⟩ =>
  have self a : op a a = e := by have := h a e; rwa [(n a).1, (n a).2] at this
  ⟨e, n, fun a => ⟨a, self a, self a⟩⟩

theorem anticommutative_imp_unipotent :
    Anticommutative op → Unipotent op := fun ⟨e, n, h⟩ =>
  have self a : op a a = e := by have := h a e; rwa [(n a).1, (n a).2] at this
  fun a b => (self a).trans (self b).symm

theorem left_anticommutative_imp_inversible :
    LeftAnticommutative op → Inversible op := fun ⟨e, n, h⟩ =>
  ⟨e, n, fun a => (h a).imp fun _ h => h.1⟩
theorem right_anticommutative_imp_inversible :
    RightAnticommutative op → Inversible op := fun ⟨e, n, h⟩ =>
  ⟨e, n, fun a => (h a).imp fun _ h => h.1⟩

/-- Take a = e in a ○ b = b⁻¹ ○ a: every element is its own inverse. -/
private theorem self_inverse {e : S} (n : Neutral op e) {b c : S} (h : op e b = op c e) : c = b := by
  rw [← (n c).1, ← h, (n b).2]

theorem left_anticommutative_imp_commutative :
    LeftAnticommutative op → Commutative op := fun ⟨e, n, h⟩ a b => by
  have ⟨c, _, hc⟩ := h b
  rw [hc a, self_inverse op n (hc e)]
theorem left_anticommutative_imp_unipotent :
    LeftAnticommutative op → Unipotent op := fun ⟨e, n, h⟩ => by
  have self a : op a a = e := by
    have ⟨c, i, hc⟩ := h a
    rw [self_inverse op n (hc e)] at i; exact i.1
  exact fun a b => (self a).trans (self b).symm
theorem right_anticommutative_imp_commutative :
    RightAnticommutative op → Commutative op := fun ⟨e, n, h⟩ a b => by
  have ⟨c, _, hc⟩ := h a
  rw [hc b, show c = a by rw [← (n c).2, ← hc e, (n a).1]]
theorem right_anticommutative_imp_unipotent :
    RightAnticommutative op → Unipotent op := fun ⟨e, n, h⟩ => by
  have self a : op a a = e := by
    have ⟨c, i, hc⟩ := h a
    rw [show c = a by rw [← (n c).2, ← hc e, (n a).1]] at i; exact i.1
  exact fun a b => (self a).trans (self b).symm

theorem commutative_and_unital_and_unipotent_imp_left_anticommutative :
    Commutative op → Unital op → Unipotent op → LeftAnticommutative op := by
  intro c ⟨e, n, _⟩ u
  have self a : op a a = e := (u a e).trans (n e).1
  exact ⟨e, n, fun b => ⟨b, ⟨self b, self b⟩, fun a => c a b⟩⟩
theorem commutative_and_unital_and_unipotent_imp_right_anticommutative :
    Commutative op → Unital op → Unipotent op → RightAnticommutative op := by
  intro c ⟨e, n, _⟩ u
  have self a : op a a = e := (u a e).trans (n e).1
  exact ⟨e, n, fun a => ⟨a, ⟨self a, self a⟩, fun b => c a b⟩⟩
theorem associative_and_unital_and_unipotent_imp_anticommutative :
    Associative op → Unital op → Unipotent op → Anticommutative op := by
  intro s ⟨e, n, _⟩ u
  have self a : op a a = e := (u a e).trans (n e).1
  exact ⟨e, n, fun a b => by rw [s, ← s b b a, self b, (n a).2, self a]⟩
theorem associative_and_unital_and_unipotent_imp_commutative :
    Associative op → Unital op → Unipotent op → Commutative op := by
  intro s ⟨e, n, _⟩ u a b
  have self a : op a a = e := (u a e).trans (n e).1
  have h : op (op a b) (op b a) = e := by rw [s, ← s b b a, self b, (n a).2, self a]
  rw [← (n (op a b)).1, ← self (op b a), ← s, h, (n _).2]

theorem unital_and_unipotent_imp_periodic :
    Unital op → Unipotent op → Periodic op := by
  intro ⟨e, n, _⟩ u
  exact ⟨e, n, fun a => ⟨1, (u a e).trans (n e).1⟩⟩
theorem associative_and_periodic_imp_inversible :
    Associative op → Periodic op → Inversible op := by
  intro s ⟨e, n, h⟩
  refine associative_and_left_inversible_imp_inversible op s ⟨e, n, fun a => ?_⟩
  have ⟨k, hk⟩ := h a
  match k, hk with
  | 0, hk => have hk : a = e := hk; subst hk; exact ⟨a, (n a).1⟩
  | k + 1, hk => exact ⟨power op a k, hk⟩

theorem absorbant_imp_left_absorbant :
    Absorbant op → LeftAbsorbant op := by
  intro ⟨z, h⟩
  exact ⟨z, fun a => (h a).2⟩

theorem absorbant_imp_right_absorbant :
    Absorbant op → RightAbsorbant op := by
  intro ⟨z, h⟩
  exact ⟨z, fun a => (h a).1⟩

theorem left_absorbant_and_right_absorbant_imp_absorbant :
    LeftAbsorbant op → RightAbsorbant op → Absorbant op := by
  intro ⟨l, hl⟩ ⟨r, hr⟩
  have e : l = r := by rw [← hl r, hr l]
  subst e
  exact ⟨l, fun a => ⟨hr a, hl a⟩⟩

theorem associative_imp_flexible :
    Associative op → Flexible op := by
  grind

theorem associative_imp_alternative :
    Associative op → Alternative op := by
  grind

theorem associative_imp_jordan_identity :
    Associative op → JordanIdentity op := by
  grind

theorem associative_and_unital_and_inversible_imp_divisible :
    Associative op → Unital op → Inversible op → Divisible op := by
  intro s ⟨i, hi, _⟩ ⟨e, n, inv⟩
  have e_eq : e = i := by
    rw [← (n i).2, (hi e).1]
  subst e_eq
  refine ⟨fun a b => ?_, fun a b => ?_⟩ <;> have ⟨a', h₁, h₂⟩ := inv a
  · refine ⟨op b a', by show op (op b a') a = b; rw [s, h₂, (hi b).1], fun y (hy : op y a = b) => ?_⟩
    rw [← hy, s, h₁, (hi y).1]
  · refine ⟨op a' b, by show op a (op a' b) = b; rw [← s, h₁, (hi b).2], fun y (hy : op a y = b) => ?_⟩
    rw [← hy, ← s, h₂, (hi y).2]

theorem associative_and_commutative_imp_medial :
    Associative op → Commutative op → Medial op := by
  grind

theorem medial_imp_semimedial :
    Medial op → Semimedial op := by
  grind

theorem medial_and_idempotent_imp_autodistributive :
    Medial op → Idempotent op → Autodistributive op := by
  grind

theorem left_divisible_imp_right_cancellative :
    LeftDivisible op → RightCancellative op := by
  intro d a b c h
  have ⟨x, _, u⟩ := d a (op c a)
  rw [u b h, u c rfl]

theorem right_divisible_imp_left_cancellative :
    RightDivisible op → LeftCancellative op := by
  intro d a b c h
  have ⟨x, _, u⟩ := d a (op a c)
  rw [u b h, u c rfl]

theorem commutative_imp_flexible :
    Commutative op → Flexible op := by
  grind

theorem conservative_imp_idempotent :
    Conservative op → Idempotent op := by
  grind

theorem left_zero_imp_conservative :
    LeftZero op → Conservative op := by
  grind

theorem right_zero_imp_conservative :
    RightZero op → Conservative op := by
  grind

theorem left_zero_imp_associative :
    LeftZero op → Associative op := by
  grind

theorem left_zero_imp_idempotent :
    LeftZero op → Idempotent op := by
  grind

theorem left_zero_imp_left_unar :
    LeftZero op → LeftUnar op := by
  grind

theorem right_zero_imp_associative :
    RightZero op → Associative op := by
  grind

theorem right_zero_imp_idempotent :
    RightZero op → Idempotent op := by
  grind

theorem right_zero_imp_right_unar :
    RightZero op → RightUnar op := by
  grind

theorem commutative_and_left_unital_imp_right_unital :
    Commutative op → LeftUnital op → RightUnital op := by
  intro c ⟨e, h, u⟩
  exact ⟨e, fun a => by rw [c, h], fun y hy => u y fun a => by rw [c, hy]⟩

theorem commutative_and_right_unital_imp_left_unital :
    Commutative op → RightUnital op → LeftUnital op := by
  intro c ⟨e, h, u⟩
  exact ⟨e, fun a => by rw [c, h], fun y hy => u y fun a => by rw [c, hy]⟩

theorem commutative_and_left_inversible_imp_inversible :
    Commutative op → LeftInversible op → Inversible op := by
  intro c ⟨e, n, h⟩
  exact ⟨e, n, fun a => (h a).imp fun b hb => ⟨by rw [c, hb], hb⟩⟩

theorem commutative_and_right_inversible_imp_inversible :
    Commutative op → RightInversible op → Inversible op := by
  intro c ⟨e, n, h⟩
  exact ⟨e, n, fun a => (h a).imp fun b hb => ⟨hb, by rw [c, hb]⟩⟩

theorem commutative_and_left_cancellative_imp_right_cancellative :
    Commutative op → LeftCancellative op → RightCancellative op := by
  grind

theorem commutative_and_right_cancellative_imp_left_cancellative :
    Commutative op → RightCancellative op → LeftCancellative op := by
  grind

theorem commutative_and_left_absorbant_imp_right_absorbant :
    Commutative op → LeftAbsorbant op → RightAbsorbant op := by
  intro c ⟨z, h⟩
  exact ⟨z, fun a => by rw [c, h]⟩

theorem commutative_and_right_absorbant_imp_left_absorbant :
    Commutative op → RightAbsorbant op → LeftAbsorbant op := by
  intro c ⟨z, h⟩
  exact ⟨z, fun a => by rw [c, h]⟩

theorem commutative_and_left_zeropotent_imp_right_zeropotent :
    Commutative op → LeftZeropotent op → RightZeropotent op := by
  grind

theorem commutative_and_right_zeropotent_imp_left_zeropotent :
    Commutative op → RightZeropotent op → LeftZeropotent op := by
  grind

theorem commutative_and_left_unar_imp_right_unar :
    Commutative op → LeftUnar op → RightUnar op := by
  grind

theorem commutative_and_right_unar_imp_left_unar :
    Commutative op → RightUnar op → LeftUnar op := by
  grind

theorem commutative_and_left_autodistributive_imp_right_autodistributive :
    Commutative op → LeftAutodistributive op → RightAutodistributive op := by
  grind

theorem commutative_and_right_autodistributive_imp_left_autodistributive :
    Commutative op → RightAutodistributive op → LeftAutodistributive op := by
  grind

theorem commutative_and_left_alternative_imp_right_alternative :
    Commutative op → LeftAlternative op → RightAlternative op := by
  grind

theorem commutative_and_right_alternative_imp_left_alternative :
    Commutative op → RightAlternative op → LeftAlternative op := by
  grind

theorem commutative_and_left_semimedial_imp_right_semimedial :
    Commutative op → LeftSemimedial op → RightSemimedial op := by
  grind

theorem commutative_and_right_semimedial_imp_left_semimedial :
    Commutative op → RightSemimedial op → LeftSemimedial op := by
  grind

theorem commutative_and_left_divisible_imp_right_divisible :
    Commutative op → LeftDivisible op → RightDivisible op := by
  intro c d a b
  have ⟨x, h, u⟩ := d a b
  exact ⟨x, (c a x).trans h, fun y hy => u y ((c y a).trans hy)⟩

theorem commutative_and_right_divisible_imp_left_divisible :
    Commutative op → RightDivisible op → LeftDivisible op := by
  intro c d a b
  have ⟨x, h, u⟩ := d a b
  exact ⟨x, (c x a).trans h, fun y hy => u y ((c a y).trans hy)⟩

theorem associative_imp_power_associative :
    Associative op → PowerAssociative op := by
  intro h a m n
  induction n with
  | zero => rfl
  | succ n ih => exact (h _ _ _).symm.trans (congrArg (op · a) ih)

theorem associative_imp_moufang :
    Associative op → Moufang op := by
  intro h a b c
  rw [h, h]

theorem idempotent_imp_power_associative :
    Idempotent op → PowerAssociative op := by
  intro h a m n
  have p : ∀ k, power op a k = a := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => exact (congrArg (op · a) ih).trans (h a)
  rw [p, p, p, h]

theorem unital_and_unipotent_imp_power_associative :
    Unital op → Unipotent op → PowerAssociative op := by
  intro ⟨e, n, _⟩ u a m k
  have ee : op e e = e := (n e).1
  have aa : op a a = e := (u a e).trans ee
  -- the powers are a, e, a, e…
  have two : ∀ k, power op a (k + 2) = power op a k := fun k => by
    induction k with
    | zero => exact (congrArg (op · a) aa).trans (n a).2
    | succ k ih => exact congrArg (op · a) ih
  have p : ∀ k, (k % 2 = 0 → power op a k = a) ∧ (k % 2 = 1 → power op a k = e) := fun k => by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      match k with
      | 0 => exact ⟨fun _ => rfl, fun h => absurd h (by decide)⟩
      | 1 => exact ⟨fun h => absurd h (by decide), fun _ => aa⟩
      | k + 2 =>
        rw [two]
        exact ⟨fun h => (ih k (by omega)).1 (by omega), fun h => (ih k (by omega)).2 (by omega)⟩
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [(p m).1 hm, (p k).1 hk, (p _).2 (by omega), aa]
  · rw [(p m).1 hm, (p k).2 hk, (p _).1 (by omega), (n a).1]
  · rw [(p m).2 hm, (p k).1 hk, (p _).1 (by omega), (n a).2]
  · rw [(p m).2 hm, (p k).2 hk, (p _).2 (by omega), ee]

theorem unital_and_moufang_imp_left_alternative :
    Unital op → Moufang op → LeftAlternative op := by
  intro ⟨e, n, _⟩ m a b
  have := m a e b
  rw [(n a).1, (n _).2] at this; exact this.symm

theorem unital_and_moufang_imp_flexible :
    Unital op → Moufang op → Flexible op := by
  intro ⟨e, n, _⟩ m a b
  have := m a b e
  rw [(n a).1, (n _).1] at this; exact this.symm

theorem unar_imp_associative :
    Unar op → Associative op := by
  intro ⟨l, r⟩ a b c
  exact (r c (op a b) a).trans (l a c (op b c))

theorem unar_imp_commutative :
    Unar op → Commutative op := by
  intro ⟨l, r⟩ a b
  exact (l a b a).trans (r a a b)

theorem unar_imp_unipotent :
    Unar op → Unipotent op := by
  intro ⟨l, r⟩ a b
  exact (l a a b).trans (r b a b)

theorem associative_and_inversible_imp_uniquely_regular :
    Associative op → Inversible op → UniquelyRegular op := by
  intro h ⟨e, n, i⟩ a
  obtain ⟨b, ab, ba⟩ := i a
  refine ⟨b, ⟨by rw [ab]; exact (n a).2, by rw [ba]; exact (n b).2⟩, fun y ⟨h1, _⟩ => ?_⟩
  -- y = b (a y a) b = b a b
  have h2 : op b (op (op (op a y) a) b) = op b (op a b) := by rw [h1]
  rw [h (op a y) a b, ab, (n _).1, ← h b a y, ba, (n y).2, (n b).1] at h2
  exact h2

theorem uniquely_regular_imp_regular :
    UniquelyRegular op → Regular op := by
  intro h a
  have ⟨x, hx, _⟩ := h a
  exact ⟨x, hx.1⟩

theorem idempotent_imp_regular :
    Idempotent op → Regular op := by
  intro h a
  exact ⟨a, by rw [h, h]⟩

theorem associative_and_commutative_and_regular_imp_uniquely_regular :
    Associative op → Commutative op → Regular op → UniquelyRegular op := by
  intro h c r a
  obtain ⟨x, hx⟩ := r a
  haveI : Std.Associative op := ⟨h⟩
  haveI : Std.Commutative op := ⟨c⟩
  have e1 : op (op a (op (op x a) x)) a = a := by
    rw [show op (op a (op (op x a) x)) a = op (op (op (op a x) a) x) a by ac_rfl, hx, hx]
  have e2 : op (op (op (op x a) x) a) (op (op x a) x) = op (op x a) x := by
    rw [show op (op (op (op x a) x) a) (op (op x a) x)
      = op (op x (op (op (op (op a x) a) x) a)) x by ac_rfl, hx, hx]
  refine ⟨op (op x a) x, ⟨e1, e2⟩, fun y ⟨h1, h2⟩ => ?_⟩
  -- both are x a y
  calc y = op (op y a) y := h2.symm
    _ = op (op y (op (op a x) a)) y := by rw [hx]
    _ = op (op (op y a) y) (op a x) := by ac_rfl
    _ = op x (op a y) := by rw [h2]; ac_rfl
    _ = op x (op (op (op a x) a) y) := by rw [hx]
    _ = op (op x (op (op a y) a)) x := by ac_rfl
    _ = op (op x a) x := by rw [h1]

theorem associative_and_commutative_and_idempotent_imp_uniquely_regular :
    Associative op → Commutative op → Idempotent op → UniquelyRegular op := by
  intro h c i a
  have a_a : op (op a a) a = a := by rw [i, i]
  have ⟨_, _, u⟩ := associative_and_commutative_and_regular_imp_uniquely_regular op h c (idempotent_imp_regular op i) a
  exact ⟨a, ⟨a_a, a_a⟩, fun y hy => (u y hy).trans (u a ⟨a_a, a_a⟩).symm⟩

theorem central_and_left_unital_imp_unar :
    Central op → LeftUnital op → Unar op := by
  intro h ⟨e, n, _⟩
  have all : ∀ c, c = e := fun c => by have := h e e c; rwa [n e, n c, n c] at this
  exact ⟨fun a b c => by rw [all b, all c], fun a b c => by rw [all b, all c]⟩

theorem central_and_right_unital_imp_unar :
    Central op → RightUnital op → Unar op := by
  intro h ⟨e, n, _⟩
  have all : ∀ a, a = e := fun a => by have := h a e e; rwa [n a, n e, n a] at this
  exact ⟨fun a b c => by rw [all b, all c], fun a b c => by rw [all b, all c]⟩

theorem commutative_and_central_imp_unar :
    Commutative op → Central op → Unar op := by
  intro k h
  -- (b a) (a b) is a, and (a b) (b a) is b
  have all : ∀ a b, a = b := fun a b => (h b a b).symm.trans ((k _ _).trans (h a b a))
  exact ⟨fun a b c => by rw [all b c], fun a b c => by rw [all b c]⟩

theorem central_and_left_absorbant_imp_unar :
    Central op → LeftAbsorbant op → Unar op := by
  intro h ⟨z, n⟩
  have all : ∀ b, b = z := fun b => by have := h z b z; rw [n, n] at this; exact this.symm
  exact ⟨fun a b c => by rw [all b, all c], fun a b c => by rw [all b, all c]⟩

theorem central_and_right_absorbant_imp_unar :
    Central op → RightAbsorbant op → Unar op := by
  intro h ⟨z, n⟩
  have all : ∀ b, b = z := fun b => by have := h z b z; rw [n, n] at this; exact this.symm
  exact ⟨fun a b c => by rw [all b, all c], fun a b c => by rw [all b, all c]⟩

theorem commutative_and_idempotent_imp_jordan_identity :
    Commutative op → Idempotent op → JordanIdentity op := by
  intro c i a b
  rw [i, c (op a b) a, c a b]

/-! ### Combining twice with the same element -/

theorem left_involutory_imp_right_divisible : LeftInvolutory op → RightDivisible op := fun h a b =>
  ⟨op a b, h a b, fun y k => by rw [← k, h]⟩
theorem commutative_and_left_involutory_imp_semisymmetric :
    Commutative op → LeftInvolutory op → Semisymmetric op := fun c h a b => by rw [c (op a b), h]
theorem commutative_and_semisymmetric_imp_left_involutory :
    Commutative op → Semisymmetric op → LeftInvolutory op := fun c h a b => by rw [c a (op a b), h]
theorem semisymmetric_imp_divisible : Semisymmetric op → Divisible op := fun h => by
  have back (a b : S) : op a (op b a) = b := by have := h (op b a) b; rwa [h b a] at this
  exact ⟨fun a b => ⟨op a b, h a b, fun y (k : op y a = b) => by rw [← k, back]⟩,
    fun a b => ⟨op b a, back a b, fun y (k : op a y = b) => by rw [← k, h]⟩⟩
theorem unital_and_left_involutory_imp_unipotent : Unital op → LeftInvolutory op → Unipotent op :=
  fun ⟨e, n, _⟩ h a b => by
    have all (a : S) : op a a = e := by have := h a e; rwa [(n a).1] at this
    rw [all, all]
theorem associative_and_unital_and_unipotent_imp_left_involutory :
    Associative op → Unital op → Unipotent op → LeftInvolutory op := fun s ⟨e, n, _⟩ u a b => by
  rw [← s, u a e, (n e).1, (n b).2]
theorem left_absorbant_and_left_involutory_imp_left_zero :
    LeftAbsorbant op → LeftInvolutory op → LeftZero op := fun ⟨z, h⟩ k a b => by
  have all (x : S) : x = z := by rw [← k z x, h]
  rw [all (op a b), all a]
theorem associative_and_idempotent_and_left_involutory_imp_right_zero :
    Associative op → Idempotent op → LeftInvolutory op → RightZero op := fun s i h a b => by
  have := h a b; rwa [← s, i] at this

/-! ### What is made of two elements -/

theorem associative_imp_diassociative : Associative op → Diassociative op := fun h _ _ x y z _ _ _ => h x y z
theorem diassociative_imp_flexible : Diassociative op → Flexible op := fun h a b => h a b a b a .left .right .left
theorem diassociative_imp_left_alternative : Diassociative op → LeftAlternative op := fun h a b =>
  h a b a a b .left .left .right
theorem diassociative_imp_right_alternative : Diassociative op → RightAlternative op := fun h a b =>
  h a b b a a .right .left .left
theorem diassociative_imp_power_associative : Diassociative op → PowerAssociative op := fun h a m n => by
  have made (n : Nat) : Generated op a a (power op a n) := by
    induction n with
    | zero => exact .left
    | succ n ih => exact .both ih .left
  induction n with
  | zero => rfl
  | succ n ih =>
    show op (power op a m) (op (power op a n) a) = op (power op a (m + n + 1)) a
    rw [← ih, h a a _ _ _ (made m) (made n) .left]

/-! ### Inverses and powers -/

theorem inverse_property_imp_inversible : InverseProperty op → Inversible op := fun ⟨e, n, h⟩ =>
  ⟨e, n, fun a => (h a).imp fun _ k => k.1⟩
theorem associative_and_inversible_imp_inverse_property :
    Associative op → Inversible op → InverseProperty op := fun s ⟨e, n, h⟩ =>
  ⟨e, n, fun a => (h a).imp fun c k => ⟨k, fun b => ⟨by rw [← s, k.2, (n b).2], by rw [s, k.1, (n b).1]⟩⟩⟩
theorem inverse_property_imp_cancellative : InverseProperty op → Cancellative op := fun ⟨_, _, h⟩ =>
  ⟨fun a b c k => by obtain ⟨d, _, l⟩ := h a; rw [← (l b).1, k, (l c).1],
    fun a b c k => by obtain ⟨d, _, l⟩ := h a; rw [← (l b).2, k, (l c).2]⟩
private theorem power_same {a : S} (h : op a a = a) (n : Nat) : power op a n = a := by
  induction n with
  | zero => rfl
  | succ n ih => show op (power op a n) a = a; rw [ih, h]
private theorem one_neutral {e f : S} (n : Neutral op e) (m : Neutral op f) : e = f := (m e).1.symm.trans (n f).2
theorem torsion_free_imp_unital : TorsionFree op → Unital op := fun ⟨e, n, _⟩ =>
  ⟨e, n, fun _ m => one_neutral op m n⟩
theorem unital_and_idempotent_imp_torsion_free : Unital op → Idempotent op → TorsionFree op := fun ⟨e, n, _⟩ i =>
  ⟨e, n, fun a k h => by rwa [power_same op (i a)] at h⟩
theorem periodic_and_torsion_free_imp_left_zero : Periodic op → TorsionFree op → LeftZero op :=
  fun ⟨e, n, p⟩ ⟨f, m, t⟩ a b => by
    have all (x : S) : x = e := by
      obtain ⟨k, h⟩ := p x
      rw [one_neutral op n m] at h ⊢; exact t x k h
    rw [all b, (n a).1]
theorem idempotent_imp_radicable : Idempotent op → Radicable op := fun h a n => ⟨a, power_same op (h a) n⟩
theorem unipotent_and_radicable_imp_left_zero : Unipotent op → Radicable op → LeftZero op := fun u r a b => by
  obtain ⟨x, h⟩ := r a 1
  obtain ⟨y, k⟩ := r (op a b) 1
  exact k.symm.trans ((u y x).trans h)
theorem right_unital_and_semisymmetric_imp_unipotent : RightUnital op → Semisymmetric op → Unipotent op := fun ⟨e, n, _⟩ h a b => by
  have all (x : S) : op x x = e := by have := h x e; rwa [n x] at this
  rw [all a, all b]
theorem right_unital_and_semisymmetric_imp_left_unital : RightUnital op → Semisymmetric op → LeftUnital op := fun ⟨e, n, _⟩ h => by
  have all (b : S) : op e b = b := by have := h e b; rwa [n] at this
  exact ⟨e, all, fun f k => (n f).symm.trans (k e)⟩
theorem left_zero_imp_left_regular : LeftZero op → LeftRegular op := fun h a b => by rw [h, h]
theorem associative_and_commutative_and_idempotent_imp_left_regular :
    Associative op → Commutative op → Idempotent op → LeftRegular op := fun s c i a b => by
  rw [c (op a b) a, ← s, i]
theorem right_unital_and_left_regular_imp_idempotent : RightUnital op → LeftRegular op → Idempotent op := fun ⟨e, n, _⟩ h a => by
  have := h a e; rwa [n a] at this
theorem idempotent_and_left_cancellative_and_left_regular_imp_left_zero :
    Idempotent op → LeftCancellative op → LeftRegular op → LeftZero op := fun i c h a b =>
  (c (op a b) a (op a b) ((h a b).trans (i _).symm)).symm
theorem unipotent_and_left_regular_imp_right_zeropotent : Unipotent op → LeftRegular op → RightZeropotent op := fun u h a b => by
  rw [u a b]; exact h b b

/-! ### What can be built -/

private theorem built_same {c : S} (h : op c c = c) {n : Nat} {f : (Fin n → S) → S} (b : Built op f) :
    f (fun _ => c) = c := by
  induction b with
  | «variable» => rfl
  | both _ _ ih jh => show op _ _ = c; rw [ih, jh, h]
/-- With `c ○ c = c`, nothing else than `c` can be made of `c`. -/
private theorem one_element {c : S} (h : op c c = c) (k : FunctionallyComplete op) : LeftZero op := fun a b => by
  have all (x : S) : x = c := built_same op h (k 0 fun _ => x)
  rw [all (op a b), all a]
theorem left_unital_and_functionally_complete_imp_left_zero : LeftUnital op → FunctionallyComplete op → LeftZero op :=
  fun ⟨e, h, _⟩ => one_element op (h e)
theorem right_unital_and_functionally_complete_imp_left_zero :
    RightUnital op → FunctionallyComplete op → LeftZero op := fun ⟨e, h, _⟩ => one_element op (h e)
theorem left_absorbant_and_functionally_complete_imp_left_zero :
    LeftAbsorbant op → FunctionallyComplete op → LeftZero op := fun ⟨z, h⟩ => one_element op (h z)
theorem right_absorbant_and_functionally_complete_imp_left_zero :
    RightAbsorbant op → FunctionallyComplete op → LeftZero op := fun ⟨z, h⟩ => one_element op (h z)
theorem idempotent_and_functionally_complete_imp_left_zero :
    Idempotent op → FunctionallyComplete op → LeftZero op := fun h k a => one_element op (h a) k a

/-! ### Groups -/

theorem nilpotent_imp_group : Nilpotent op → Group op := And.left
theorem solvable_imp_group : Solvable op → Group op := And.left
theorem simple_imp_group : Simple op → Group op := And.left
theorem commutative_group_imp_nilpotent : CommutativeGroup op → Nilpotent op := fun ⟨g, c⟩ =>
  ⟨g, g.2.elim fun e ⟨n, _⟩ => ⟨e, n, 1, fun a b => ⟨e, rfl, by rw [(n _).2, c a b]⟩⟩⟩

theorem commutative_group_imp_solvable : CommutativeGroup op → Solvable op := fun ⟨g, c⟩ =>
  ⟨g, g.2.elim fun e ⟨n, i⟩ => ⟨e, n, 1, fun a h => by
    -- c ○ (b ○ a) = a ○ b is b ○ a
    have all : ∀ k a, Derived op k a → k = 1 → a = e := fun k a h => by
      induction h with
      | all => exact fun h => nomatch h
      | @swap _ a b c _ _ k =>
        intro _
        obtain ⟨d, p, _⟩ := i (op b a)
        have s := g.1.1.2
        have q : op (op a b) d = op (op c (op b a)) d := by rw [k]
        rw [s c, p, ‹Commutative op› a b, p, (n c).1] at q; exact q.symm
      | both _ _ ih jh => intro k; rw [ih k, jh k, (n e).1]
    exact all 1 a h rfl⟩⟩

/-- What is made of two elements that need `n` steps needs `n` steps too. -/
private theorem central_both (s : Associative op) {e : S} (m : Neutral op e) (n : Nat) :
    ∀ {a b : S}, CentralIn op e n a → CentralIn op e n b → CentralIn op e n (op a b) := by
  induction n with
  | zero => intro a b h k; rw [show a = e from h, show b = e from k]; exact (m e).1
  | succ n ih =>
    intro a b h k x
    obtain ⟨c, hc, i⟩ := k x
    obtain ⟨d, hd, j⟩ := h c
    obtain ⟨f, hf, l⟩ := h x
    refine ⟨op (op d c) f, ih (ih hd hc) hf, ?_⟩
    have l' (y : S) : op a (op x y) = op f (op x (op a y)) := by rw [← s, l, s, s]
    rw [s a b x, i, ← s a c, j]; simp only [s]; rw [l']
private theorem right_cancel (s : Associative op) {e : S} (m : Neutral op e) (i : ∀ a, ∃ b, op a b = e ∧ op b a = e)
    {a b c : S} (h : op a c = op b c) : a = b := by
  obtain ⟨d, k, _⟩ := i c
  have : op (op a c) d = op (op b c) d := by rw [h]
  rwa [s, s, k, (m a).1, (m b).1] at this
theorem nilpotent_imp_solvable : Nilpotent op → Solvable op := fun ⟨g, e, m, N, h⟩ => by
  obtain ⟨f, k, i⟩ := g.2
  obtain rfl : f = e := one_neutral op k m
  have s := g.1.1.2
  have all : ∀ n a, Derived op n a → ∀ j, N = n + j → CentralIn op f j a := fun n a d => by
    induction d with
    | all a => intro j e; rw [Nat.zero_add] at e; exact e ▸ h a
    | @swap n a b c _ _ q ih _ =>
      intro j e
      obtain ⟨d, hd, r⟩ := ih (j + 1) (by rw [e, Nat.add_assoc, Nat.add_comm 1]) b
      rw [right_cancel op s m i (q.symm.trans r)]; exact hd
    | both _ _ ih jh => exact fun j e => central_both op s m j (ih j e) (jh j e)
  exact ⟨g, f, m, N, fun a d => all N a d 0 rfl⟩

/-- What can be made of `b` with the operation and the inverses. -/
private inductive Made (e b : S) : S → Prop
  | none : Made e b e
  | self : Made e b b
  | both {x y : S} : Made e b x → Made e b y → Made e b (op x y)
  | inverse {x y : S} : op x y = e → Made e b x → Made e b y
theorem commutative_and_simple_imp_periodic : Commutative op → Simple op → Periodic op := fun c ⟨g, e, m, _, h⟩ => by
  have s := g.1.1.2
  refine ⟨e, m, fun a => ?_⟩
  -- the powers of a, with a⁰ = e
  let p : Nat → S := fun n => n.rec e fun _ x => op x a
  have add (i j : Nat) : p (i + j) = op (p i) (p j) := by
    induction j with
    | zero => exact ((m _).1).symm
    | succ j ih => show op (p (i + j)) a = op (p i) (op (p j) a); rw [ih, s]
  have same (n : Nat) : power op a n = p (n + 1) := by
    induction n with
    | zero => exact ((m a).2).symm
    | succ n ih => show op (power op a n) a = op (p (n + 1)) a; rw [ih]
  have cancel {x y z : S} (k : op x z = op y z) : x = y := by
    obtain ⟨f, n, i⟩ := g.2; cases one_neutral op n m; exact right_cancel op s m i k
  -- it is enough that two different powers are the same
  have enough (i d : Nat) (k : p (i + (d + 1)) = p i) : ∃ n, power op a n = e :=
    ⟨d, by
      rw [same]
      exact cancel (z := p i) ((add (d + 1) i).symm.trans ((congrArg p (Nat.add_comm _ _)).trans (k.trans (m _).2.symm)))⟩
  have two : Made op e (op a a) a ∨ op a a = e := by
    rcases h (Made op e (op a a)) ⟨.none, fun _ _ => .both, fun _ _ => .inverse, fun x y n k hn => by
      rw [c x n, s, k, (m n).1]; exact hn⟩ with k | k
    · exact .inr (k _ .self)
    · exact .inl (k a)
  rcases two with k | k
  · have all : ∀ x, Made op e (op a a) x → ∃ i j, op x (p (2 * i)) = p (2 * j) := fun x k => by
      induction k with
      | none => exact ⟨0, 0, (m e).1⟩
      | self => exact ⟨0, 1, by show op (op a a) e = op (op e a) a; rw [(m _).1, (m _).2]⟩
      | @both x y _ _ ih jh =>
        obtain ⟨i, j, q⟩ := ih; obtain ⟨k, l, r⟩ := jh
        refine ⟨i + k, j + l, ?_⟩
        rw [Nat.mul_add, Nat.mul_add, add, add, ← q, ← r, s, s, ← s y, c y (p (2 * i)), s (p (2 * i))]
      | @inverse x y q _ ih =>
        obtain ⟨i, j, r⟩ := ih
        exact ⟨j, i, by rw [← r, ← s, c y x, q, (m _).2]⟩
    obtain ⟨i, j, q⟩ := all a k
    have q : p (2 * i + 1) = p (2 * j) := by rw [← q, c]
    rcases Nat.lt_or_ge (2 * i + 1) (2 * j) with l | l
    · exact enough (2 * i + 1) (2 * j - (2 * i + 1) - 1) ((congrArg p (by omega : 2 * i + 1 + (2 * j - (2 * i + 1) - 1 + 1) = 2 * j)).trans q.symm)
    · exact enough (2 * j) (2 * i + 1 - 2 * j - 1) ((congrArg p (by omega : 2 * j + (2 * i + 1 - 2 * j - 1 + 1) = 2 * i + 1)).trans q)
  · exact ⟨1, k⟩

/-! ### Changing nothing -/

theorem group_and_rigid_imp_commutative : Group op → Rigid op → Commutative op := fun g r a b => by
  have s := g.1.1.2
  obtain ⟨e, m, i⟩ := g.2
  obtain ⟨c, h, k⟩ := i a
  have t (z : S) : op c (op a z) = z := by rw [← s, k, (m _).2]
  have := r (fun x => op (op a x) c) (fun x => op (op c x) a)
    (fun x => by rw [s a x c, ← s c a, k, (m _).2, s, k, (m _).1])
    (fun x => by rw [s c x a, ← s a c, h, (m _).2, s, h, (m _).1])
    (fun x y => by simp only [s, t]) b
  exact right_cancel op s m i (c := c) ((by rw [this, s, h, (m _).1] : op (op a b) c = op (op b a) c))
theorem commutative_group_and_rigid_imp_unipotent : CommutativeGroup op → Rigid op → Unipotent op := fun ⟨g, c⟩ r => by
  have s := g.1.1.2
  obtain ⟨e, m, i⟩ := g.2
  let f : S → S := fun a => Classical.choose (i a)
  have hf (a : S) : op a (f a) = e := (Classical.choose_spec (i a)).1
  have inv (z : S) : op (f z) z = e := by rw [c, hf]
  have back (a : S) : f (f a) = a := right_cancel op s m i (c := f a) (by rw [c (f (f a)), hf, hf])
  have all (a : S) : op a a = e := by
    have := r f f back back (fun a b => right_cancel op s m i (c := op a b) (by
      rw [inv, c (f a) (f b), s, ← s (f a) a b, inv, (m b).2, inv])) a
    exact (congrArg (op a) this.symm).trans (hf a)
  exact fun a b => (all a).trans (all b).symm

/-! ### When the element is the only one

For the `only_when` of `data/properties.toml`: when two elements do what the property says of one, they are
the same. -/

theorem only_absorbant : ∀ y z, (∀ a, op a y = y ∧ op y a = y) → (∀ a, op a z = z ∧ op z a = z) → y = z :=
  fun y z h k => (h z).1.symm.trans (k y).2
theorem right_absorbant_imp_only_left_absorbant (h : RightAbsorbant op) :
    ∀ y z, (∀ a, op y a = y) → (∀ a, op z a = z) → y = z := fun y z p q => by
  obtain ⟨w, h⟩ := h; rw [← p w, h y, ← h z, q w]
theorem left_absorbant_imp_only_right_absorbant (h : LeftAbsorbant op) :
    ∀ y z, (∀ a, op a y = y) → (∀ a, op a z = z) → y = z := fun y z p q => by
  obtain ⟨w, h⟩ := h; rw [← p w, h y, ← h z, q w]

variable {op} in
private theorem same {e f : S} (n : Neutral op e) (m : Neutral op f) : e = f := (m e).1.symm.trans (n f).2
theorem associative_imp_only_inversible (h : Associative op) : ∀ e f, Neutral op e → Neutral op f →
    ∀ a b c, (op a b = e ∧ op b a = e) → (op a c = f ∧ op c a = f) → b = c := fun e f n m a b c p q => by
  obtain rfl := same n m; rw [← (n b).1, ← q.1, ← h, p.2, (n c).2]
theorem left_cancellative_imp_only_inversible (h : LeftCancellative op) : ∀ e f, Neutral op e → Neutral op f →
    ∀ a b c, (op a b = e ∧ op b a = e) → (op a c = f ∧ op c a = f) → b = c := fun _ _ n m a b c p q =>
  h a b c (p.1.trans ((same n m).trans q.1.symm))
theorem right_cancellative_imp_only_inversible (h : RightCancellative op) : ∀ e f, Neutral op e → Neutral op f →
    ∀ a b c, (op a b = e ∧ op b a = e) → (op a c = f ∧ op c a = f) → b = c := fun _ _ n m a b c p q =>
  h a b c (p.2.trans ((same n m).trans q.2.symm))
theorem right_cancellative_imp_only_left_inversible (h : RightCancellative op) : ∀ e f, Neutral op e → Neutral op f →
    ∀ a b c, op b a = e → op c a = f → b = c := fun _ _ n m a b c p q =>
  h a b c (p.trans ((same n m).trans q.symm))
theorem left_cancellative_imp_only_right_inversible (h : LeftCancellative op) : ∀ e f, Neutral op e → Neutral op f →
    ∀ a b c, op a b = e → op a c = f → b = c := fun _ _ n m a b c p q =>
  h a b c (p.trans ((same n m).trans q.symm))
theorem cancellative_imp_only_weakly_inversible (h : Cancellative op) :
    ∀ e f, ((∀ a, op e a = a) ∨ (∀ a, op a e = a)) → ((∀ a, op f a = a) ∨ (∀ a, op a f = a)) →
    ∀ a b c, (op a b = e ∧ op b a = e) → (op a c = f ∧ op c a = f) → b = c := fun e f n m a b c p q => by
  have l := h.1; have r := h.2
  have : e = f := by
    rcases n with n | n <;> rcases m with m | m
    · exact r a e f ((n a).trans (m a).symm)
    · exact (m e).symm.trans (n f)
    · exact (n f).symm.trans (m e) |>.symm
    · exact l a e f ((n a).trans (m a).symm)
  exact l a b c (p.1.trans (this.trans q.1.symm))
theorem cancellative_imp_only_regular (h : Cancellative op) :
    ∀ a b c, op (op a b) a = a → op (op a c) a = a → b = c := fun a b c p q =>
  h.1 a b c (h.2 a _ _ (p.trans q.symm))

end rules.binary
