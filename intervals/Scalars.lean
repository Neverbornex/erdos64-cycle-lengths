import Basic

/-!
# Separation of scale and side from the norm of an image

Modulo five, the two admissible scale residues have squares 1 and 4.
The norm-one side therefore gives residues 1 or 4 and the norm-two
side gives 2 or 3. Once the sides agree, their norms and the sum
of the scales can be cancelled modulo every power of five.
-/

namespace Direct
open ConstructionAudit.NormAudit

theorem scale_side {s t a b : Int}
    (hs : s%5 = 1 ∨ s%5 = 2) (ht : t%5 = 1 ∨ t%5 = 2)
    (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2)
    (h : (s*s*a) % 5 = (t*t*b) % 5) : a = b := by
  rw [Int.mul_emod (s*s), Int.mul_emod (t*t), Int.mul_emod s s, Int.mul_emod t t] at h
  rcases hs with hs|hs <;> rcases ht with ht|ht <;>
    rw [hs,ht] at h <;> rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    first | rfl | exact absurd h (by decide)

theorem scale_unique {d : Nat} (hd : 0 < d) {s t a b : Int}
    (hs : Scale d s) (ht : Scale d t)
    (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2)
    (h : (s*s*a) % (5^d) = (t*t*b) % (5^d)) : a = b ∧ s = t := by
  have div : (5 : Int) ∣ 5^d := by
    rw [show d = d-1+1 by omega, Int.pow_succ, Int.mul_comm]
    exact ⟨_,rfl⟩
  have h5 := congrArg (fun z : Int => z % 5) h
  simp only [Int.emod_emod_of_dvd _ div] at h5
  have side := scale_side hs.2.2 ht.2.2 ha hb h5
  subst b
  have nonzero : ¬ (5 : Int) ∣ a := by omega
  have sum : ¬ (5 : Int) ∣ s+t := by
    have u := hs.2.2
    have v := ht.2.2
    omega
  have diff : 5^d ∣ (s*s*a - t*t*a) :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
  have fac : s*s*a - t*t*a = a*((s+t)*(s-t)) := by
    rw [← Int.sub_mul, Int.mul_comm _ a, Int.add_mul, Int.mul_sub s s t, Int.mul_sub t s t,
      Int.mul_comm t s]
    congr 1
    omega
  rw [fac] at diff
  have eq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.emod_eq_zero_of_dvd (five_pow_cancel d sum (five_pow_cancel d nonzero diff)))
  rw [Int.emod_eq_of_lt hs.1 hs.2.1,Int.emod_eq_of_lt ht.1 ht.2.1] at eq
  exact ⟨rfl,eq⟩

end Direct
#print axioms Direct.scale_side
#print axioms Direct.scale_unique
