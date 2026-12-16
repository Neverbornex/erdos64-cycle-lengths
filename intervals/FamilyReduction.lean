import IntervalLower

/-!
# Sufficient girth and the separate family hypothesis

The order inequality in FamilyAt is the fourth power of the strict real
order bound. This module never assumes an order inequality for a packing.
-/

namespace StageZero.IntervalLower
open ListForm
open Tunable (interval highFor cutoff)

def FamilyAt (t : Nat) : Prop :=
  ∃ (n : Nat) (A : Graph n), simple A ∧ (∀ v, ListForm.degree A v = 3) ∧
    highFor A (t-1) ∧ n^4 < 2500^4 * 2^(3*t)

def CubicFamily : Prop := ∀ t : Nat, 3 ≤ t → FamilyAt t

def Forces (t r : Nat) : Prop :=
  ∀ (n : Nat) (A : Graph n), simple A → (∀ v, 3 ≤ ListForm.degree A v) →
    highFor A (t-1) → ∃ e : Nat, 2 ≤ e ∧ Flexible.meets A (interval (2^e) r)

theorem upper {r : Nat} (hr : 2 ≤ r) : Forces (cutoff r + 1) r := by
  intro n A g deg high
  rw [Nat.add_sub_cancel] at high
  obtain ⟨e,he,h⟩ := Tunable.raw r (by omega) n A g high deg
  exact ⟨e,by omega,h⟩

theorem comparison {t r : Nat} (ht : 3 ≤ t) (hr : 2 ≤ r)
    (family : FamilyAt t) (suff : Forces t r) :
    t^(8*r) < 10000^4 * 2^(3*t) := by
  obtain ⟨n,A,g,cubic,hg,size⟩ := family
  obtain ⟨e,he,pack⟩ := suff n A g (fun v => Nat.le_of_eq (cubic v).symm) hg
  obtain ⟨lo,hi⟩ := lower n t r e A ht hr he g cubic hg pack
  have left := Nat.pow_le_pow_left (Nat.le_trans lo hi) 4
  rw [← Nat.pow_mul,Nat.mul_pow,show 2*r*4=8*r by omega] at left
  have right := Nat.mul_lt_mul_of_pos_left size (by decide : 0 < 4^4)
  rw [← Nat.mul_assoc,← Nat.mul_pow 4 2500] at right
  exact Nat.lt_of_le_of_lt left right

theorem floor_bound {t r : Nat} (ht : 3 ≤ t) (hr : 2 ≤ r)
    (family : FamilyAt t) (suff : Forces t r) : 8*r*t.log2 < 3*t + 54 := by
  have left := Nat.pow_le_pow_left (Nat.log2_self_le (show t ≠ 0 by omega)) (8*r)
  rw [← Nat.pow_mul,Nat.mul_comm t.log2] at left
  have right := Nat.mul_le_mul_right (2^(3*t)) (by decide : 10000^4 ≤ 2^54)
  rw [← Nat.pow_add,Nat.add_comm] at right
  have lt := Nat.lt_of_le_of_lt left (Nat.lt_of_lt_of_le (comparison ht hr family suff) right)
  exact Nat.lt_of_not_ge (fun bad => Nat.not_le_of_gt lt (Nat.pow_le_pow_right (by decide) bad))

/-- A finite inequality with the full lower leading constant.
The gain from t ≥ 4r absorbs the additive 54 and the rounding of log₂ r. -/
theorem logarithmic {t r : Nat} (ht : 3 ≤ t) (hr : 8 ≤ r)
    (family : FamilyAt t) (suff : Forces t r) : 8*r*(r.log2+1) < 3*t := by
  have h := floor_bound ht (by omega) family suff
  have bound (i : Nat) (le : 2^i ≤ t) : 8*r*i < 3*t + 54 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ ((Nat.le_log2 (by omega : t ≠ 0)).mpr le)) h
  have h1 := bound 1 (by omega)
  have h2 := bound 2 (by omega)
  have h3 := bound 3 (by omega)
  have scale : 4*r ≤ t := by omega
  have le := Nat.mul_le_mul_left 4 (Nat.log2_self_le (by omega : r ≠ 0))
  have b := bound (r.log2+2) (by rw [Nat.pow_add,Nat.mul_comm]; exact Nat.le_trans le scale)
  rw [Nat.mul_add] at b
  rw [Nat.mul_add]
  omega

def LeastGirth (r t : Nat) : Prop :=
  3 ≤ t ∧ Forces t r ∧ ∀ s, 3 ≤ s → Forces s r → t ≤ s

theorem least_exists {r : Nat} (hr : 2 ≤ r) :
    ∃ t, LeastGirth r t ∧ t ≤ cutoff r + 1 := by
  have pos : 0 < Tunable.blocks r := (Tunable.schedule (r:=r) (by omega)).2.1
  have start : 3 ≤ cutoff r + 1 := by unfold cutoff; omega
  have pick (b : Nat) (h : ∃ s, s ≤ b ∧ 3 ≤ s ∧ Forces s r) :
      ∃ t, LeastGirth r t ∧ t ≤ b := by
    induction b with
    | zero =>
      obtain ⟨_,_,_,_⟩ := h
      omega
    | succ b ih =>
      by_cases earlier : ∃ s, s ≤ b ∧ 3 ≤ s ∧ Forces s r
      · obtain ⟨t,least,small⟩ := ih earlier
        exact ⟨t,least,by omega⟩
      obtain ⟨t,small,ht,suff⟩ := h
      refine ⟨t,⟨ht,suff,?_⟩,small⟩
      intro s hs works
      exact Nat.le_of_not_gt (fun lt => earlier ⟨s,by omega,hs,works⟩)
  exact pick _ ⟨_,Nat.le_refl _,start,upper hr⟩

/-- The upper witness is unconditional. The lower inequality in this
sandwich uses only the supplied family at the least sufficient girth. -/
theorem sandwich (family : CubicFamily) {r : Nat} (hr : 8 ≤ r) :
    ∃ t, LeastGirth r t ∧ 8*r*(r.log2+1) < 3*t ∧ t ≤ cutoff r + 1 := by
  obtain ⟨t,least,small⟩ := least_exists (by omega : 2 ≤ r)
  exact ⟨t,least,logarithmic least.1 hr (family t least.1) least.2.1,small⟩

end StageZero.IntervalLower

#print axioms StageZero.IntervalLower.FamilyAt
#print axioms StageZero.IntervalLower.CubicFamily
#print axioms StageZero.IntervalLower.Forces
#print axioms StageZero.IntervalLower.upper
#print axioms StageZero.IntervalLower.comparison
#print axioms StageZero.IntervalLower.floor_bound
#print axioms StageZero.IntervalLower.logarithmic
#print axioms StageZero.IntervalLower.LeastGirth
#print axioms StageZero.IntervalLower.least_exists
#print axioms StageZero.IntervalLower.sandwich
