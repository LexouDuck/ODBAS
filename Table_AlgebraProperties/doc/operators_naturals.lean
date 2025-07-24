import Mathlib.Tactic

-- Addition

axiom add_zero (a : mynat) :
	a + 0 = a

axiom add_succ (a d : mynat) :
	a + succ(d) = succ(a + d)



lemma add_succ_zero (a : mynat) :
	a + succ(0) = succ(a) :=
begin
rw add_succ,
rw add_zero,
refl,
end

lemma zero_add (n : mynat) :
	0 + n = n :=
begin
induction n with d hd,
rw add_zero,
refl,
rw add_succ,
rw hd,
refl,
end

lemma add_assoc (a b c : mynat) :
	(a + b) + c = a + (b + c) :=
begin
induction c with n h_n,
rw add_zero,
rw add_zero,
refl,
rw add_succ,
rw add_succ,
rw add_succ,
rw h_n,
refl,
end

lemma succ_add (a b : mynat) :
	succ(a) + b = succ(a + b) :=
begin
induction b with n h_n,
rw add_zero,
rw add_zero,
refl,
rw add_succ,
rw add_succ,
rw h_n,
refl,
end

lemma add_comm (a b : mynat) :
	a + b = b + a :=
begin
induction b with n h_n,
rw add_zero,
rw zero_add,
refl,
rw add_succ,
rw succ_add,
rw h_n,
refl,
end

theorem succ_eq_add_one (n : mynat) :
	succ(n) = n + 1 :=
begin
rw one_eq_succ_zero,
rw add_succ,
rw add_zero,
refl,
end

lemma add_right_comm (a b c : mynat) :
	a + b + c = a + c + b :=
begin
rw add_assoc,
rw add_comm b,
rw ← add_assoc,
refl,
end



-- Multiplication

axiom mul_zero (a : mynat) :
	a * 0 = 0

axiom mul_succ (a b : mynat) :
	a * succ(b) = a * b + a



lemma zero_mul (m : mynat) :
	0 * m = 0 :=
begin
induction m with n h_n,
rw mul_zero,
refl,
rw mul_succ,
rw h_n,
rw add_zero,
refl,
end

lemma mul_one (m : mynat) :
	m * 1 = m :=
begin
rw one_eq_succ_zero,
rw mul_succ,
rw mul_zero,
rw zero_add,
refl,
end

lemma one_mul (m : mynat) :
	1 * m = m :=
begin
rw one_eq_succ_zero,
induction m with n h_n,
rw mul_zero,
refl,
rw mul_succ,
rw succ_eq_add_one n,
rw h_n,
rw one_eq_succ_zero,
refl,
end

lemma mul_add (t a b : mynat) :
	t * (a + b) = t * a + t * b :=
begin
induction b with n h_n,
rw add_zero,
rw mul_zero,
rw add_zero,
refl,
rw add_succ,
rw mul_succ,
rw mul_succ,
rw h_n,
rw add_assoc,
refl,
end
def left_distrib := mul_add

lemma mul_assoc (a b c : mynat) :
	(a * b) * c = a * (b * c) :=
begin
induction c with n h_n,
rw mul_zero,
rw mul_zero,
rw mul_zero,
refl,
rw mul_succ,
rw mul_succ,
rw h_n,
rw mul_add,
refl,
end

lemma succ_mul (a b : mynat) :
	succ(a) * b = a * b + b :=
begin
induction b with n h_n,
rw add_zero,
rw mul_zero,
rw mul_zero,
refl,
rw succ_eq_add_one n,
rw mul_add,
rw h_n,
rw ← succ_eq_add_one,
rw mul_one,
rw mul_succ,
rw succ_eq_add_one,
rw succ_eq_add_one,
rw ← add_assoc,
rw ← add_assoc,
simp,
end

lemma add_mul (a b t : mynat) :
	(a + b) * t = a * t + b * t :=
begin
induction b with n h_n,
rw add_zero,
rw zero_mul,
rw add_zero,
refl,
rw succ_mul,
rw ← add_assoc,
rw ← h_n,
rw add_succ,
rw succ_mul,
refl,
end

lemma mul_comm (a b : mynat) :
	a * b = b * a :=
begin
induction a with n h_n,
rw mul_zero,
rw zero_mul,
refl,
rw mul_succ,
rw succ_mul,
rw h_n,
refl,
end

lemma mul_left_comm (a b c : mynat) :
	a * (b * c) = b * (a * c) :=
begin
rw ← mul_assoc,
rw ← mul_assoc b a c,
rw mul_comm b a,
refl,
end



-- Exponentiation

axiom pow_zero (a : mynat) :
	a ^ 0 = 1

axiom pow_succ (a b : mynat) :
	a ^ succ(b) = a ^ b * a



lemma zero_pow_zero : 0 ^ 0 = 1 :=
begin
rw pow_zero,
refl,
end

lemma zero_pow_succ (m : mynat) :
	0 ^ succ(m) = 0 :=
begin
rw pow_succ,
rw mul_zero,
refl,
end

lemma pow_one (a : mynat) :
	a ^ 1 = a :=
begin
rw one_eq_succ_zero,
rw pow_succ,
rw pow_zero,
rw one_mul,
refl,
end

lemma one_pow (m : mynat) :
	1 ^ m = 1 :=
begin
induction m with n h_n,
rw pow_zero,
refl,
rw pow_succ,
rw mul_one,
rw h_n,
refl,
end

lemma pow_add (a m n : mynat) :
	a ^ (m + n) = a ^ m * a ^ n :=
begin
induction n with i h_i,
rw add_zero,
rw pow_zero,
rw mul_one,
refl,
rw add_succ,
rw pow_succ,
rw pow_succ,
rw ← mul_assoc,
rw h_i,
refl,
end

lemma mul_pow (a b n : mynat) :
	(a * b) ^ n = a ^ n * b ^ n :=
begin
induction n with i h_i,
rw pow_zero,
rw pow_zero,
rw pow_zero,
rw mul_one,
refl,
rw pow_succ,
rw h_i,
rw mul_left_comm,
rw ← mul_assoc,
rw ← mul_assoc,
rw mul_comm a,
rw ← pow_succ,
rw mul_assoc,
rw ← pow_succ,
refl,
end

lemma pow_pow (a m n : mynat) :
	(a ^ m) ^ n = a ^ (m * n) :=
begin
induction n with i h_i,
rw pow_zero,
rw mul_zero,
rw pow_zero,
refl,
rw pow_succ,
rw h_i,
rw ← pow_add,
rw mul_succ,
refl,
end

lemma add_squared (a b : mynat) :
	(a + b) ^ (2 : mynat) = a ^ (2 : mynat) + b ^ (2 : mynat) + 2 * a * b :=
begin
rw two_eq_succ_one,
rw one_eq_succ_zero,
repeat {rw pow_succ},
repeat {rw pow_zero},
repeat {rw one_mul},
rw add_mul,
rw mul_add,
rw mul_add,
rw add_comm (b*a) (b*b),
rw add_right_comm,
rw ← add_assoc,
rw succ_mul,
rw succ_mul,
rw zero_mul,
rw zero_add,
rw add_mul,
rw mul_comm b a,
rw add_assoc,
refl,
end
