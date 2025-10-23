import Mathlib.Tactic
import Mathlib.Data.Nat.Defs



--  inductive Nat
--    | zero : Nat
--    | succ(n : Nat) : Nat
--  
--  instance : Inhabited Nat where
--    default := zero
--  
--  class OfNat (α : Type u) (_ : Nat) where
--    ofNat : α
--  
--  instance instOfNatNat (n : Nat) : OfNat Nat n where
--    ofNat := n

-- Addition

--  @[extern "lean_nat_add"]
--  protected def add : (@& Nat) → (@& Nat) → Nat
--    | a, zero   => a
--    | a, succ b => succ (add a b)
--  
--  instance instAddNat : Add Nat where
--    add := Nat.add
--  
--  attribute [match_pattern] add Add.add HAdd.hAdd Neg.neg
--  
--  set_option bootstrap.genMatcherCode false in



axiom my_one_eq_succ_zero :
  1 = Nat.succ 0

axiom my_two_eq_succ_one :
  2 = Nat.succ 1

axiom my_succ_eq_add_one (a : Nat) :
  Nat.succ a = a + 1



axiom my_add_zero (a : Nat) :
  a + 0 = a

axiom my_add_succ (a d : Nat) :
  a + Nat.succ d = Nat.succ (a + d)



theorem my_add_succ_zero (a : Nat) :
  a + Nat.succ 0 = Nat.succ a :=
by
  rw [my_add_succ]
--rw [my_add_zero]

theorem my_zero_add (n : Nat) :
  0 + n = n :=
by
  induction n with
  | zero =>
    rw [my_add_zero]
  | succ n ih =>
    rw [my_add_succ]
    rw [ih]

theorem my_add_assoc (a b c : Nat) :
  (a + b) + c = a + (b + c) :=
by
  induction c with
  | zero =>
    rw [my_add_zero]
    rw [my_add_zero]
  | succ n ih =>
    rw [my_add_succ]
    rw [my_add_succ]
    rw [my_add_succ]
    rw [ih]

theorem my_succ_add (a b : Nat) :
  Nat.succ a + b = Nat.succ (a + b) :=
by
  induction b with
  | zero =>
    rw [my_add_zero]
  --rw [my_add_zero]
  | succ n ih =>
    rw [my_add_succ]
    rw [my_add_succ]
    rw [ih]

theorem my_add_comm (a b : Nat) :
  a + b = b + a :=
by
  induction b with
  | zero =>
    rw [my_add_zero]
    rw [my_zero_add]
  | succ n ih =>
    rw [my_add_succ]
    rw [my_succ_add]
    rw [ih]

theorem succ_eq_add_one (n : Nat) :
  n.succ = n + 1 :=
by
  rw [my_one_eq_succ_zero]
--rw [my_add_succ]
--rw [my_add_zero]

theorem my_add_right_comm (a b c : Nat) :
  a + b + c = a + c + b :=
by
  rw [my_add_assoc]
  rw [my_add_comm b]
  rw [← my_add_assoc]



-- Multiplication

axiom my_mul_zero (a : Nat) :
  a * 0 = 0

axiom my_mul_succ (a b : Nat) :
  a * Nat.succ b = a * b + a



theorem my_zero_mul (m : Nat) :
  0 * m = 0 :=
by
  induction m with
  | zero =>
    rw [my_mul_zero]
  | succ n ih =>
    rw [my_mul_succ]
    rw [ih]
  --rw [my_add_zero]

theorem my_mul_one (m : Nat) :
  m * 1 = m :=
by
  rw [my_one_eq_succ_zero]
  rw [my_mul_succ]
  rw [my_mul_zero]
  rw [my_zero_add]

theorem my_one_mul (m : Nat) :
  1 * m = m :=
by
  rw [my_one_eq_succ_zero]
  induction m with
  | zero =>
    rw [my_mul_zero]
  | succ n ih =>
    rw [my_mul_succ]
    rw [my_succ_eq_add_one n]
    rw [ih]
    rw [my_one_eq_succ_zero]

theorem my_mul_add (t a b : Nat) :
  t * (a + b) = t * a + t * b :=
by
  induction b with
  | zero =>
    rw [my_add_zero]
    rw [my_mul_zero]
    rw [my_add_zero]
  | succ n ih =>
    rw [my_add_succ]
    rw [my_mul_succ]
    rw [my_mul_succ]
    rw [ih]
    rw [my_add_assoc]

-- def left_distrib := mul_add

theorem my_mul_assoc (a b c : Nat) :
  (a * b) * c = a * (b * c) :=
by
  induction c with
  | zero =>
    rw [my_mul_zero]
    rw [my_mul_zero]
    rw [my_mul_zero]
  | succ n ih =>
    rw [my_mul_succ]
    rw [my_mul_succ]
    rw [ih]
    rw [my_mul_add]

theorem my_succ_mul (a b : Nat) :
  Nat.succ a * b = a * b + b :=
by
  induction b with
  | zero =>
    rw [my_add_zero]
    rw [my_mul_zero]
    rw [my_mul_zero]
  | succ n ih =>
    rw [my_succ_eq_add_one n]
    rw [my_mul_add]
    rw [ih]
    rw [← my_succ_eq_add_one]
    rw [my_mul_one]
    rw [my_mul_succ]
    rw [my_succ_eq_add_one]
    rw [my_succ_eq_add_one]
    rw [← my_add_assoc]
    rw [← my_add_assoc]

theorem my_add_mul (a b t : Nat) :
  (a + b) * t = a * t + b * t :=
by
  induction b with
  | zero =>
    rw [my_add_zero]
    rw [my_zero_mul]
    rw [my_add_zero]
  | succ n ih =>
    rw [my_succ_mul]
    rw [← my_add_assoc]
    rw [← ih]
    rw [my_add_succ]
    rw [my_succ_mul]

theorem my_mul_comm (a b : Nat) :
  a * b = b * a :=
by
  induction a with
  | zero =>
    rw [my_mul_zero]
    rw [my_zero_mul]
  | succ n ih =>
    rw [my_mul_succ]
    rw [my_succ_mul]
    rw [ih]

theorem my_mul_left_comm (a b c : Nat) :
  a * (b * c) = b * (a * c) :=
by
  rw [← my_mul_assoc]
  rw [← my_mul_assoc b a c]
  rw [my_mul_comm b a]



-- Exponentiation

axiom my_pow_zero (a : Nat) :
  a ^ 0 = 1

axiom my_pow_succ (a b : Nat) :
  a ^ Nat.succ b = a ^ b * a



theorem my_zero_pow_zero : 0 ^ 0 = 1 :=
by
  rw [my_pow_zero]

theorem my_zero_pow_succ (m : Nat) :
  0 ^ Nat.succ m = 0 :=
by
  rw [my_pow_succ]
  rw [my_mul_zero]

theorem my_pow_one (a : Nat) :
  a ^ 1 = a :=
by
  rw [my_one_eq_succ_zero]
  rw [my_pow_succ]
  rw [my_pow_zero]
  rw [my_one_mul]

theorem my_one_pow (m : Nat) :
  1 ^ m = 1 :=
by
  induction m with
  | zero =>
    rw [my_pow_zero]
  | succ n ih =>
    rw [my_pow_succ]
    rw [my_mul_one]
    rw [ih]

theorem my_pow_add (a m n : Nat) :
  a ^ (m + n) = a ^ m * a ^ n :=
by
  induction n with
  | zero =>
    rw [my_add_zero]
    rw [my_pow_zero]
    rw [my_mul_one]
  | succ n ih =>
    rw [my_add_succ]
    rw [my_pow_succ]
    rw [my_pow_succ]
    rw [← my_mul_assoc]
    rw [ih]

theorem my_mul_pow (a b n : Nat) :
  (a * b) ^ n = a ^ n * b ^ n :=
by
  induction n with
  | zero =>
    rw [my_pow_zero]
    rw [my_pow_zero]
    rw [my_pow_zero]
  --rw [my_mul_one]
  | succ n ih =>
    rw [my_pow_succ]
    rw [ih]
    rw [my_mul_left_comm]
    rw [← my_mul_assoc]
    rw [← my_mul_assoc]
    rw [my_mul_comm a]
    rw [← my_pow_succ]
    rw [my_mul_assoc]
    rw [← my_pow_succ]

theorem my_pow_pow (a m n : Nat) :
  (a ^ m) ^ n = a ^ (m * n) :=
by
  induction n with
  | zero =>
    rw [my_pow_zero]
    rw [my_mul_zero]
    rw [my_pow_zero]
  | succ n ih =>
    rw [my_pow_succ]
    rw [ih]
    rw [← my_pow_add]
    rw [my_mul_succ]

theorem my_add_squared (a b : Nat) :
  (a + b) ^ (2 : Nat) = a ^ (2 : Nat) + b ^ (2 : Nat) + 2 * a * b :=
by
  rw [my_two_eq_succ_one]
  rw [my_one_eq_succ_zero]
  repeat {rw [my_pow_succ]}
  repeat {rw [my_pow_zero]}
  repeat {rw [my_one_mul]}
  rw [my_add_mul]
  rw [my_mul_add]
  rw [my_mul_add]
  rw [my_add_comm (b*a) (b*b)]
  rw [my_add_right_comm]
  rw [← my_add_assoc]
  rw [my_succ_mul]
  rw [my_succ_mul]
  rw [my_zero_mul]
  rw [my_zero_add]
  rw [my_add_mul]
  rw [my_mul_comm b a]
  rw [my_add_assoc]
