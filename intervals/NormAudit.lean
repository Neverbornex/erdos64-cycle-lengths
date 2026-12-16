import Std

/-!
# Integer quaternion identities for the independent construction audit

The coordinates (x,y,u,v) represent x + yω + (u + vω)j, where
ω² = -1 - ω, j² = -1 and jω = (-1 - ω)j. No quotient group or graph
is used. All integer equalities are proved over the standard distribution.
-/

namespace ConstructionAudit.NormAudit

abbrev Q := Int × Int × Int × Int
abbrev Step := Fin 3 × Bool

def scalar (n : Int) : Q := (n,0,0,0)
def ident : Q := scalar 1

/-- (a + bj)(c + dj) = (ac - b conj(d)) + (ad + b conj(c))j. -/
def mul (p q : Q) : Q :=
  let (x,y,u,v) := p
  let (a,b,c,d) := q
  (x*a-y*b-u*(c-d)-v*d, x*b+y*a-y*b-v*c+u*d,
   x*c-y*d+u*(a-b)+v*b, x*d+y*c-y*d+v*a-u*b)

def star (q : Q) : Q :=
  let (x,y,u,v) := q
  (x-y,-y,-u,-v)

def enorm (x y : Int) := x*x - x*y + y*y

def norm (q : Q) : Int :=
  let (x,y,u,v) := q
  enorm x y + enorm u v

def tr (q : Q) : Int := 2*q.1 - q.2.1

def gen (i : Fin 3) : Q :=
  if i = 0 then (1,0,1,0) else if i = 1 then (1,0,0,1) else (1,0,-1,-1)

/-- A true orientation bit indicates the reverse step. -/
def factor (s : Step) : Q := if s.2 then star (gen s.1) else gen s.1

def word (L : List Step) : Q := L.foldr (fun s q => mul (factor s) q) ident

set_option maxHeartbeats 2000000 in
theorem mul_assoc (p q r : Q) : mul (mul p q) r = mul p (mul q r) := by
  rcases p with ⟨x,y,u,v⟩
  rcases q with ⟨a,b,c,d⟩
  rcases r with ⟨e,f,g,h⟩
  simp only [mul, Prod.mk.injEq, Int.sub_eq_add_neg, Int.add_mul, Int.mul_add,
    Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem star_mul (p q : Q) : star (mul p q) = mul (star q) (star p) := by
  rcases p with ⟨x,y,u,v⟩
  rcases q with ⟨a,b,c,d⟩
  simp only [mul, star, Prod.mk.injEq, Int.sub_eq_add_neg, Int.add_mul, Int.mul_add,
    Int.neg_mul, Int.mul_neg, Int.mul_comm]
  omega

theorem mul_star (q : Q) : mul q (star q) = scalar (norm q) := by
  rcases q with ⟨x,y,u,v⟩
  simp only [mul, star, scalar, norm, enorm, Prod.mk.injEq, Int.sub_eq_add_neg,
    Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.mul_comm]
  omega

theorem mul_scalar_comm (q : Q) (n : Int) : mul q (scalar n) = mul (scalar n) q := by
  rcases q with ⟨x,y,u,v⟩
  simp [mul, scalar, Int.mul_comm]

theorem scalar_mul_scalar (a b : Int) : mul (scalar a) (scalar b) = scalar (a*b) := by
  simp [mul, scalar]

theorem norm_mul (p q : Q) : norm (mul p q) = norm p * norm q := by
  have h : scalar (norm (mul p q)) = scalar (norm p * norm q) := by
    rw [← mul_star, star_mul, mul_assoc, ← mul_assoc q, mul_star,
        mul_scalar_comm (star p) (norm q) |>.symm, ← mul_assoc, mul_star,
        scalar_mul_scalar]
  exact congrArg Prod.fst h

theorem norm_star (q : Q) : norm (star q) = norm q := by
  rcases q with ⟨x,y,u,v⟩
  simp only [star, norm, enorm, Int.sub_eq_add_neg,
    Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.mul_comm]
  omega

theorem norm_gen (i : Fin 3) : norm (gen i) = 2 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl | rfl | rfl <;> decide

theorem norm_factor (s : Step) : norm (factor s) = 2 := by
  unfold factor
  split <;> simp only [norm_star, norm_gen]

theorem star_star (q : Q) : star (star q) = q := by
  rcases q with ⟨x,y,u,v⟩
  simp only [star, Prod.mk.injEq]
  omega

theorem star_mul_self (q : Q) : mul (star q) q = scalar (norm q) := by
  have h := mul_star (star q)
  rw [star_star, norm_star] at h
  exact h

theorem mul_ident (q : Q) : mul q ident = q := by
  rcases q with ⟨x,y,u,v⟩
  simp [mul, ident, scalar]

theorem ident_mul (q : Q) : mul ident q = q := by
  unfold ident
  rw [← mul_scalar_comm q 1]
  exact mul_ident q

theorem gen_inverse_up_to_two (i : Fin 3) :
    mul (gen i) (star (gen i)) = scalar 2 ∧
    mul (star (gen i)) (gen i) = scalar 2 := by
  rw [mul_star, star_mul_self, norm_gen]
  exact ⟨rfl,rfl⟩

theorem norm_word (L : List Step) : norm (word L) = 2 ^ L.length := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    change norm (mul (factor s) (word L)) = 2 ^ (L.length + 1)
    rw [norm_mul, ih, norm_factor, Int.pow_succ, Int.mul_comm]

theorem sq_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem enorm_double (x y : Int) :
    2 * enorm x y = x*x + y*y + (x-y)*(x-y) := by
  simp only [enorm, Int.sub_eq_add_neg, Int.add_mul, Int.mul_add,
    Int.neg_mul, Int.mul_neg, Int.mul_comm]
  omega

theorem enorm_nonneg (x y : Int) : 0 ≤ enorm x y := by
  have := enorm_double x y
  have := sq_nonneg x
  have := sq_nonneg y
  have := sq_nonneg (x-y)
  omega

theorem enorm_zero (x y : Int) (h : enorm x y = 0) : x = 0 ∧ y = 0 := by
  have := enorm_double x y
  have := sq_nonneg x
  have := sq_nonneg y
  have := sq_nonneg (x-y)
  have hx : x*x = 0 := by omega
  have hy : y*y = 0 := by omega
  exact ⟨(Int.mul_eq_zero.mp hx).elim id id, (Int.mul_eq_zero.mp hy).elim id id⟩

theorem norm_pos (q : Q) (h : q ≠ scalar 0) : 0 < norm q := by
  rcases q with ⟨x,y,u,v⟩
  change 0 < enorm x y + enorm u v
  have := enorm_nonneg x y
  have := enorm_nonneg u v
  by_cases hp : 0 < enorm x y + enorm u v
  · exact hp
  obtain ⟨rfl,rfl⟩ := enorm_zero x y (by omega)
  obtain ⟨rfl,rfl⟩ := enorm_zero u v (by omega)
  exact False.elim (h rfl)

/-- The term that vanishes precisely for integer scalars. -/
def remainder (q : Q) : Int :=
  let (_,y,u,v) := q
  3*(y*y) + 4*enorm u v

theorem trace_identity (q : Q) : 4*norm q = tr q * tr q + remainder q := by
  rcases q with ⟨x,y,u,v⟩
  have h2 : 2*x = x+x := by omega
  simp only [norm, enorm, tr, remainder, h2, Int.sub_eq_add_neg,
    Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.mul_comm]
  omega

theorem trace_factorization (q : Q) (ell : Nat) (h : norm q = 2^(2*ell)) :
    (2^(ell+1) - tr q) * (2^(ell+1) + tr q) = remainder q := by
  have hp : (2 : Int)^(2*ell) = 2^ell * 2^ell := by
    have cast : (2 : Int) = ↑(2 : Nat) := rfl
    rw [cast, ← Int.natCast_pow, ← Int.natCast_pow,
        ← Int.ofNat_mul, Nat.two_mul, Nat.pow_add]
  have hq := trace_identity q
  rw [h, hp] at hq
  rw [Int.pow_succ]
  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul,
    Int.mul_neg, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem word_factorization (L : List Step) (ell : Nat) (hlen : L.length = 2*ell) :
    (2^(ell+1) - tr (word L)) * (2^(ell+1) + tr (word L)) = remainder (word L) :=
  trace_factorization _ ell (by rw [norm_word, hlen])

/-- Scalar closure in the three nonconstant coordinates. -/
def scalarMod (M : Int) (q : Q) : Prop :=
  let (_,y,u,v) := q
  M ∣ y ∧ M ∣ u ∧ M ∣ v

/-- Nonzero reduction in at least one coordinate. -/
def oddCoord (q : Q) : Prop :=
  let (x,y,u,v) := q
  ¬ (2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ u ∧ 2 ∣ v)

theorem square_divides (q : Q) (M : Int) (h : scalarMod M q) :
    M*M ∣ remainder q := by
  rcases q with ⟨x,y,u,v⟩
  change M ∣ y ∧ M ∣ u ∧ M ∣ v at h
  rcases h with ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩
  refine ⟨3*(a*a) + 4*enorm b c, ?_⟩
  simp only [remainder, enorm, Int.sub_eq_add_neg, Int.add_mul, Int.mul_add,
    Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem remainder_pos (q : Q) (heven : 2 ∣ norm q) (hodd : oddCoord q) :
    0 < remainder q := by
  rcases q with ⟨x,y,u,v⟩
  change 0 < 3*(y*y) + 4*enorm u v
  have := sq_nonneg y
  have := enorm_nonneg u v
  by_cases hp : 0 < 3*(y*y) + 4*enorm u v
  · exact hp
  obtain ⟨rfl,rfl⟩ := enorm_zero u v (by omega)
  have hy : y*y = 0 := by omega
  have hy0 := (Int.mul_eq_zero.mp hy).elim id id
  subst y
  simp [oddCoord, norm, enorm] at hodd heven
  rw [Int.dvd_iff_emod_eq_zero, Int.mul_emod] at heven
  rw [Int.dvd_iff_emod_eq_zero] at hodd
  have hx : x % 2 = 1 := by omega
  rw [hx] at heven
  contradiction

theorem even_norm_word (L : List Step) (hlen : L ≠ []) : 2 ∣ norm (word L) := by
  cases L with
  | nil => contradiction
  | cons s L =>
    change 2 ∣ norm (mul (factor s) (word L))
    rw [norm_mul, norm_factor]
    exact Int.dvd_mul_right _ _

theorem five_cancel {a b : Int} (ha : ¬ 5 ∣ a) (hab : 5 ∣ a*b) : 5 ∣ b := by
  rw [Int.dvd_iff_emod_eq_zero] at ha ⊢
  rw [Int.dvd_iff_emod_eq_zero, Int.mul_emod] at hab
  have h : a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  rcases h with h|h|h|h <;> rw [h] at hab <;> omega

theorem five_pow_cancel {a b : Int} (k : Nat) (ha : ¬ 5 ∣ a)
    (hab : 5^k ∣ a*b) : 5^k ∣ b := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ, Int.mul_comm (5^k)] at hab ⊢
    have hb := five_cancel ha (Int.dvd_trans (Int.dvd_mul_right _ _) hab)
    obtain ⟨c,rfl⟩ := hb
    obtain ⟨d,hd⟩ := hab
    rw [Int.mul_left_comm, Int.mul_assoc] at hd
    have hc := Int.eq_of_mul_eq_mul_left (by decide : (5 : Int) ≠ 0) hd
    obtain ⟨e,he⟩ := ih (b := c) ⟨d,hc⟩
    exact ⟨e, by rw [he, Int.mul_assoc]⟩

theorem five_not_dvd_pow_two (k : Nat) : ¬ (5 : Int) ∣ 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Int.pow_succ, Int.mul_comm]
    exact fun h => ih (five_cancel (by decide : ¬ (5 : Int) ∣ 2) h)

theorem positive_factors (a b : Int) (hs : 0 < a+b) (hp : 0 < a*b) : 0 < a ∧ 0 < b := by
  constructor
  · by_cases ha : 0 < a
    · exact ha
    have := Int.mul_nonpos_of_nonpos_of_nonneg (a := a) (b := b) (by omega) (by omega)
    omega
  · by_cases hb : 0 < b
    · exact hb
    have := Int.mul_nonpos_of_nonneg_of_nonpos (a := a) (b := b) (by omega) (by omega)
    omega

theorem power_bound (a b : Int) (k m : Nat) (hs : a+b = 2^m)
    (hp : 0 < a*b) (hd : 5^k ∣ a*b) : (5 : Int)^k < 2^m := by
  have hpos := Int.pow_pos (m := m) (by decide : (0 : Int) < 2)
  obtain ⟨ha,hb⟩ := positive_factors a b (by omega) hp
  by_cases h : 5 ∣ a
  · have hnb : ¬ 5 ∣ b := by
      intro h'
      have := Int.dvd_add h h'
      rw [hs] at this
      exact five_not_dvd_pow_two m this
    rw [Int.mul_comm] at hd
    have := Int.le_of_dvd ha (five_pow_cancel k hnb hd)
    omega
  · have := Int.le_of_dvd hb (five_pow_cancel k h hd)
    omega

/-- Conditional arithmetic end of the no-short-relation argument.
The graph and the source of the two modular hypotheses are external. -/
theorem word_bound (L : List Step) (ell d : Nat) (hne : L ≠ [])
    (hlen : L.length = 2*ell) (hscalar : scalarMod (5^d) (word L))
    (hodd : oddCoord (word L)) :
    (5 : Int)^d * 5^d < 2^(ell+2) := by
  have hsq : (5 : Int)^(2*d) = 5^d * 5^d := by
    have cast : (5 : Int) = ↑(5 : Nat) := rfl
    rw [cast, ← Int.natCast_pow, ← Int.natCast_pow, ← Int.ofNat_mul, Nat.two_mul, Nat.pow_add]
  rw [← hsq]
  have hfac := word_factorization L ell hlen
  apply power_bound (2^(ell+1) - tr (word L)) (2^(ell+1) + tr (word L)) (2*d) (ell+2)
  · rw [Int.pow_succ 2 (ell+1)]
    omega
  · rw [hfac]
    exact remainder_pos _ (even_norm_word L hne) hodd
  · rw [hfac, hsq]
    exact square_divides _ _ hscalar

/-- Natural-number version, with the square written as a product. -/
theorem word_bound_nat (L : List Step) (ell d : Nat) (hne : L ≠ [])
    (hlen : L.length = 2*ell) (hscalar : scalarMod (5^d) (word L))
    (hodd : oddCoord (word L)) :
    (5 : Nat)^d * 5^d < 2^(ell+2) := by
  have h := word_bound L ell d hne hlen hscalar hodd
  apply Int.ofNat_lt.mp
  rw [Int.ofNat_mul, Int.natCast_pow, Int.natCast_pow]
  exact h

/-- At the draft's chosen scale, a closed nonempty word meeting the
coordinate hypotheses must have length strictly greater than t. -/
theorem word_length_gt (L : List Step) (ell d t : Nat) (hne : L ≠ [])
    (hlen : L.length = 2*ell) (hscalar : scalarMod (5^d) (word L))
    (hodd : oddCoord (word L)) (hscale : 2^(t+4) ≤ ((5 : Nat)^d)^4) :
    t < L.length := by
  have hb := word_bound_nat L ell d hne hlen hscalar hodd
  have hs := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (5^d * 5^d) (Nat.le_of_lt hb))
    (Nat.mul_lt_mul_of_pos_left hb (by omega))
  have hfour (a : Nat) : a^4 = (a*a)*(a*a) := by
    change a^(2+2) = _
    rw [Nat.pow_add, Nat.pow_two]
  rw [hfour] at hscale
  rw [← Nat.pow_add 2] at hs
  have hlt := Nat.lt_of_le_of_lt hscale hs
  apply Nat.lt_of_not_ge
  intro hle
  have hbad : (ell+2)+(ell+2) ≤ t+4 := by omega
  exact (Nat.not_le_of_gt hlt) (Nat.pow_le_pow_right (by decide) hbad)

#print axioms mul_assoc
#print axioms star_mul
#print axioms mul_star
#print axioms mul_scalar_comm
#print axioms scalar_mul_scalar
#print axioms norm_mul
#print axioms norm_star
#print axioms norm_gen
#print axioms norm_factor
#print axioms star_star
#print axioms star_mul_self
#print axioms mul_ident
#print axioms ident_mul
#print axioms gen_inverse_up_to_two
#print axioms norm_word
#print axioms sq_nonneg
#print axioms enorm_double
#print axioms enorm_nonneg
#print axioms enorm_zero
#print axioms norm_pos
#print axioms trace_identity
#print axioms trace_factorization
#print axioms word_factorization
#print axioms square_divides
#print axioms remainder_pos
#print axioms even_norm_word
#print axioms five_cancel
#print axioms five_pow_cancel
#print axioms five_not_dvd_pow_two
#print axioms positive_factors
#print axioms power_bound
#print axioms word_bound
#print axioms word_bound_nat
#print axioms word_length_gt

end ConstructionAudit.NormAudit
