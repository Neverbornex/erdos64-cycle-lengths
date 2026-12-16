import NormAudit
import ModTwo

/-!
# Arithmetic behind the proposed construction

The two audits use the same coordinates, product order, generators and
orientation. The graph-to-word implication and order estimate are separate.
-/
namespace ConstructionAudit
open NormAudit

theorem same_word (L : List Step) : word L = ModTwoAudit.word L := rfl

theorem odd_word (L : List Step) (red : ModTwoAudit.Reduced L) : oddCoord (word L) :=
  ModTwoAudit.word_not_all_even L red

theorem reduced_bound (L : List Step) (ell d : Nat) (hne : L ≠ [])
    (hlen : L.length = 2*ell) (red : ModTwoAudit.Reduced L)
    (hscalar : scalarMod (5^d) (word L)) :
    (5 : Nat)^d * 5^d < 2^(ell+2) :=
  word_bound_nat L ell d hne hlen hscalar (odd_word L red)

theorem reduced_length (L : List Step) (ell d t : Nat) (hne : L ≠ [])
    (hlen : L.length = 2*ell) (red : ModTwoAudit.Reduced L)
    (hscalar : scalarMod (5^d) (word L)) (hscale : 2^(t+4) ≤ ((5 : Nat)^d)^4) :
    t < L.length :=
  word_length_gt L ell d t hne hlen hscalar (odd_word L red) hscale

/-- A power of five at the required scale. -/
theorem choose_scale (t : Nat) :
    ∃ d : Nat, 0 < d ∧ 2^(t+4) ≤ (5^d)^4 ∧ (5^d)^4 < 625 * 2^(t+4) := by
  have pick (m : Nat) (ok : 2^(t+4) ≤ (5^m)^4) :
      ∃ d : Nat, 0 < d ∧ 2^(t+4) ≤ (5^d)^4 ∧ (5^d)^4 < 625 * 2^(t+4) := by
    induction m with
    | zero =>
      have := Nat.lt_two_pow_self (n := t+4)
      simp only [Nat.pow_zero,Nat.one_pow] at ok
      omega
    | succ m ih =>
      by_cases prev : 2^(t+4) ≤ (5^m)^4
      · exact ih prev
      refine ⟨m+1, Nat.succ_pos _, ok, ?_⟩
      rw [show 5^(m+1) = 5*5^m from Nat.pow_succ',Nat.mul_pow]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge prev) (by decide)
  apply pick (t+4)
  apply Nat.le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 5) (t+4))
  exact Nat.le_trans (Nat.le_of_eq (Nat.pow_one _).symm)
    (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (by decide : 1 ≤ 4))

/-- Conditional only on the cardinality estimate, after selecting the scale. -/
theorem order_bound (n M t : Nat) (cap : 2*n ≤ 5*M^3)
    (scale : M^4 < 625 * 2^(t+4)) : n^4 < 2500^4 * 2^(3*t) := by
  have left := Nat.pow_le_pow_left cap 4
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,show 3*4=4*3 by decide,Nat.pow_mul M 4 3] at left
  have right := Nat.pow_lt_pow_left scale (by decide : 3 ≠ 0)
  rw [Nat.pow_add,Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul 2 t 3,Nat.mul_comm t 3] at right
  have h := Nat.lt_of_le_of_lt left (Nat.mul_lt_mul_of_pos_left right (by decide : 0 < 5^4))
  omega

end ConstructionAudit
#print axioms ConstructionAudit.same_word
#print axioms ConstructionAudit.odd_word
#print axioms ConstructionAudit.reduced_bound
#print axioms ConstructionAudit.reduced_length
#print axioms ConstructionAudit.choose_scale
#print axioms ConstructionAudit.order_bound
