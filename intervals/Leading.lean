import DirectFamily

/-!
# An optional integer form of the leading-constant bounds

Use an explicit two-log schedule in the original upper criterion.
All limits are expressed by eventual inequalities on natural numbers.
-/
namespace Direct
open StageZero IntervalLower Tunable
variable {r t : Nat}

def level (r : Nat) := bits r + bits (bits r)
def height (r : Nat) := (2*r*(26+level r) + 526)/511

theorem small_bits (r : Nat) : bits r ≤ r+1 := by
  by_cases h : r = 0
  · subst r; simp [bits,Nat.log2_zero]
  have a := Nat.log2_self_le h
  have b := Nat.lt_two_pow_self (n:=r.log2)
  unfold bits
  omega

theorem fitted (hr : 0 < r) : Fits r (height r) (level r) := by
  have lo : 0 < bits r := Nat.succ_pos _
  have a : r ≤ 2^(bits r) := Nat.le_of_lt Nat.lt_log2_self
  have b : bits r ≤ 2^(bits (bits r)) := Nat.le_of_lt Nat.lt_log2_self
  have wide : r * bits r ≤ 2^(level r) := by
    rw [level,Nat.pow_add]
    exact Nat.mul_le_mul a b
  have k : 26+level r ≤ 29*bits r := by
    have := small_bits (bits r)
    unfold level
    omega
  have m := Nat.mul_le_mul_left (2*r) k
  rw [Nat.mul_mul_mul_comm 2 r 29 (bits r)] at m
  have rp := Nat.mul_pos hr lo
  unfold Fits height
  refine ⟨hr,by omega,?_,by omega⟩
  by_cases small : r * bits r = 1
  · have c := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 1 ≤ level r by unfold level; omega)
    omega
  omega

theorem refined_upper (hr : 2 ≤ r) (least : LeastGirth r t) :
    t ≤ 2048 * height r + 1 := by
  have fit := fitted (by omega : 0 < r)
  have pos := fit.2.1
  apply least.2.2 _ (by omega)
  intro n A g deg high
  rw [Nat.add_sub_cancel] at high
  obtain ⟨e,he,h⟩ := raw_criterion fit n A g high deg
  exact ⟨e,by omega,h⟩

theorem refined_sandwich (hr : 8 ≤ r) :
    ∃ t, LeastGirth r t ∧ 8*r*(r.log2+1) < 3*t ∧
      t ≤ 2048*((2*r*(26 + bits r + bits (bits r)) + 526)/511) + 1 := by
  obtain ⟨t,least,lo,_⟩ := unconditional_sandwich hr
  have hi := refined_upper (by omega) least
  unfold height level at hi
  rw [← Nat.add_assoc 26] at hi
  exact ⟨t,least,lo,hi⟩

theorem finite_coefficients (hr : 8 ≤ r) (least : LeastGirth r t) :
    8*r*(r.log2+1) < 3*t ∧
    511*t ≤ 4096*r*r.log2 + r*(1200000*((bits r).log2+1)) := by
  have hi := refined_upper (by omega) least
  refine ⟨logarithmic least.1 hr (family_at t) least.2.1,?_⟩
  have k : level r = r.log2 + (bits r).log2 + 2 := by unfold level bits; omega
  unfold height at hi
  rw [k] at hi
  rw [Nat.mul_left_comm r 1200000]
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at hi ⊢
  omega

theorem sq_pow (u : Nat) (h : 4 ≤ u) : u*u ≤ 2^u := by
  obtain ⟨v,rfl⟩ : ∃ v, u = 4+v := ⟨u-4,by omega⟩
  clear h
  induction v with
  | zero => decide
  | succ v ih =>
    have a := Nat.mul_le_mul_right (4+v) (by omega : 4 ≤ 4+v)
    rw [← Nat.add_assoc,Nat.pow_succ,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
    omega

theorem log_small (D n : Nat) (hn : 2^(2*D+4) ≤ n) : D*(n.log2+1) < n := by
  have pos : 0 < 2^(2*D+4) := Nat.pow_pos (by decide)
  have a := (Nat.le_log2 (by omega : n ≠ 0)).mpr hn
  have b := sq_pow n.log2 (by omega)
  have c := Nat.log2_self_le (by omega : n ≠ 0)
  have d := Nat.mul_le_mul_right n.log2 a
  rw [Nat.add_mul,Nat.mul_assoc] at d
  rw [Nat.mul_add,Nat.mul_one]
  omega

/-- Integer accuracy parameter k. No floor is needed on the lower comparison
with an upper bound for the real logarithm. -/
theorem eventual (k : Nat) :
    ∃ R : Nat, ∀ r : Nat, R ≤ r →
      ∃ t, LeastGirth r t ∧ 8*r*(r.log2+1) < 3*t ∧
        511*k*t ≤ (4096*k+1)*r*r.log2 := by
  let D := 1200000*k
  let B := 2^(2*D+4)
  refine ⟨2^B+8,?_⟩
  intro r hr
  have r8 : 8 ≤ r := Nat.le_trans (Nat.le_add_left _ _) hr
  have le : B ≤ r.log2 := (Nat.le_log2 (by omega : r ≠ 0)).mpr (by omega)
  have small := log_small D (bits r) (show B ≤ bits r by unfold bits; omega)
  have absorb : k*(1200000*((bits r).log2+1)) ≤ r.log2 := by
    rw [← Nat.mul_assoc,Nat.mul_comm k 1200000]
    change D * _ ≤ r.log2
    change D * _ < r.log2+1 at small
    exact Nat.le_of_lt_succ small
  obtain ⟨t,least,_⟩ := least_exists (by omega : 2 ≤ r)
  obtain ⟨lo,hi⟩ := finite_coefficients (by omega : 8 ≤ r) least
  refine ⟨t,least,lo,?_⟩
  have m := Nat.mul_le_mul_left k hi
  rw [Nat.mul_add,Nat.mul_left_comm k r,←Nat.mul_assoc k 511,Nat.mul_comm k 511,
    ←Nat.mul_assoc k (4096*r),←Nat.mul_assoc k 4096,Nat.mul_comm k 4096] at m
  have a := Nat.mul_le_mul_left r absorb
  rw [Nat.add_mul,Nat.one_mul,Nat.add_mul]
  exact Nat.le_trans m (Nat.add_le_add_left a _)

/-- Every rational upper coefficient strictly above 4096/511 eventually
works even with floor(log₂ r) in the denominator of the ratio. -/
theorem rational_sandwich (p q : Nat) (_hq : 0 < q) (h : 4096*q < 511*p) :
    ∃ R : Nat, ∀ r : Nat, R ≤ r →
      ∃ t, LeastGirth r t ∧ 8*r*(r.log2+1) < 3*t ∧ q*t ≤ p*r*r.log2 := by
  obtain ⟨R,bound⟩ := eventual q
  refine ⟨R,?_⟩
  intro r hr
  obtain ⟨t,least,lo,hi⟩ := bound r hr
  refine ⟨t,least,lo,?_⟩
  have margin : 4096*q+1 ≤ 511*p := by omega
  have le := Nat.le_trans hi (Nat.mul_le_mul_right r.log2 (Nat.mul_le_mul_right r margin))
  simp only [Nat.mul_assoc] at le ⊢
  exact Nat.le_of_mul_le_mul_left le (by decide)

end Direct
#print axioms Direct.level
#print axioms Direct.height
#print axioms Direct.small_bits
#print axioms Direct.fitted
#print axioms Direct.refined_upper
#print axioms Direct.refined_sandwich
#print axioms Direct.finite_coefficients
#print axioms Direct.sq_pow
#print axioms Direct.log_small
#print axioms Direct.eventual
#print axioms Direct.rational_sandwich
