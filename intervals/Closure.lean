import Moves

/-! Compare an actual walk with its integral word. Every reverse step
contributes one factor of two. A closed walk of length 2ℓ therefore
has product 2^ℓ modulo 5^d, even when it starts on the norm-two side. -/
namespace Direct
open ConstructionAudit NormAudit
variable {d : Nat} {b : Int}

def weight (rev : Bool) : Int := if rev then 2 else 1

def cost : List Step → Int
  | [] => 1
  | a :: L => weight a.2 * cost L

theorem turn_factor (hb : 2*b = 1 + 5^d) (s : Step) :
    red (5^d) (mul (turn b s.2 s.1) (scalar (weight s.2))) = red (5^d) (factor s) := by
  rcases s with ⟨i,rev⟩
  cases rev
  · change red _ (mul (gen i) ident) = red _ (gen i)
    rw [mul_ident]
  · change red _ (mul (mul (star (gen i)) (scalar b)) (scalar 2)) = red _ (star (gen i))
    rw [mul_assoc,scalar_mul_scalar,Int.mul_comm b 2]
    have r : red (5^d) (scalar (2*b)) = red (5^d) ident := red_scalar (half_mod hb)
    rw [left_red _ r,mul_ident]

theorem step_factor (hd : 0 < d) (hb : 2*b = 1 + 5^d) (v : Vertex d) (a : Step)
    (dir : a.2 = side v) :
    red (5^d) (mul v.val (factor a)) =
      red (5^d) (mul (move hd hb v a.1).val (scalar (weight a.2))) := by
  rw [move_val,←dir,right_red (red_red _ _),mul_assoc,left_red _ (turn_factor hb a)]

theorem run_product (hd : 0 < d) (hb : 2*b = 1 + 5^d) (v : Vertex d)
    (L : List Step) (ori : Oriented (actual hd hb) v L) :
    red (5^d) (mul v.val (word L)) =
      red (5^d) (mul (run (actual hd hb) v L).val (scalar (cost L))) := by
  induction L generalizing v with
  | nil => rfl
  | cons a L ih =>
    rw [Oriented] at ori
    have h := ih (move hd hb v a.1) ori.2
    have step := step_factor hd hb v a ori.1
    have eq : word (a :: L) = mul (factor a) (word L) := rfl
    rw [eq,←mul_assoc,right_red step,mul_assoc,←mul_scalar_comm,←mul_assoc,
        right_red h,mul_assoc,scalar_mul_scalar,Int.mul_comm (cost L)]
    rfl

theorem pair_cost {V : Type} (F : Frame V) (v : V) (a c : Step)
    (h : a.2 = F.side v) (k : c.2 = F.side (F.step v a.1)) :
    weight a.2 * weight c.2 = 2 := by
  rw [h,k,F.flip]
  cases F.side v <;> decide

theorem cost_even {V : Type} (F : Frame V) (v : V) (L : List Step) (ell : Nat)
    (ori : Oriented F v L) (hlen : L.length = 2*ell) : cost L = 2^ell := by
  induction ell generalizing v L with
  | zero =>
    have := List.eq_nil_of_length_eq_zero hlen
    rw [this,cost,Int.pow_zero]
  | succ ell ih =>
    cases L with
    | nil => simp at hlen; omega
    | cons a L =>
      cases L with
      | nil => simp at hlen; omega
      | cons c L =>
        rw [Oriented,Oriented] at ori
        simp only [List.length_cons] at hlen
        rw [cost,cost,←Int.mul_assoc,pair_cost F v a c ori.1 ori.2.1,
          ih _ _ ori.2.2 (by omega),Int.pow_succ,Int.mul_comm]

theorem exact_closure (hd : 0 < d) (hb : 2*b = 1 + 5^d) (v : Vertex d)
    (L : List Step) (ell : Nat) (ori : Oriented (actual hd hb) v L)
    (closed : run (actual hd hb) v L = v) (hlen : L.length = 2*ell) :
    red (5^d) (word L) = red (5^d) (scalar (2^ell)) := by
  have h := run_product hd hb v L ori
  rw [closed,cost_even _ _ _ ell ori hlen] at h
  exact cancel_left (norm_unit hd v) h

theorem scalar_of_red (x : Q) (m a : Int)
    (h : red m x = red m (scalar a)) : scalarMod m x := by
  have k := red_iff.mp h
  rcases x with ⟨u,v,w,z⟩
  simp only [Congr,scalar,Int.sub_zero] at k
  exact k.2

end Direct
#print axioms Direct.weight
#print axioms Direct.cost
#print axioms Direct.turn_factor
#print axioms Direct.step_factor
#print axioms Direct.run_product
#print axioms Direct.pair_cost
#print axioms Direct.cost_even
#print axioms Direct.exact_closure
#print axioms Direct.scalar_of_red
