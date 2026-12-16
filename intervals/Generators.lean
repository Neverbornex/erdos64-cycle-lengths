import WordAudit

/-!
# Generator checks over the integers

All congruences mean divisibility of four coordinate differences.
No group quotient or graph is assumed.
-/
namespace ConstructionAudit
open NormAudit

def Congr (M : Int) (p q : Q) : Prop :=
  M ∣ p.1-q.1 ∧ M ∣ p.2.1-q.2.1 ∧ M ∣ p.2.2.1-q.2.2.1 ∧ M ∣ p.2.2.2-q.2.2.2

theorem half (d : Nat) : ∃ b : Int, 2*b = 1 + 5^d := by
  induction d with
  | zero => exact ⟨1,by decide⟩
  | succ d ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨5*b-2,?_⟩
    rw [Int.pow_succ]
    omega

theorem generator_inverse (d : Nat) (i : Fin 3) :
    ∃ q : Q, Congr (5^d) (mul (gen i) q) ident ∧ Congr (5^d) (mul q (gen i)) ident := by
  obtain ⟨b,h⟩ := half d
  obtain ⟨left,right⟩ := gen_inverse_up_to_two i
  have hit : Congr (5^d) (scalar (2*b)) ident := by
    simp [Congr,ident,scalar,h,show (1:Int)+5^d-1=5^d by omega]
  refine ⟨mul (star (gen i)) (scalar b),?_,?_⟩
  · rw [← mul_assoc,left,scalar_mul_scalar]
    exact hit
  · rw [mul_assoc,← mul_scalar_comm,← mul_assoc,right,scalar_mul_scalar]
    exact hit

/-- Even allowing *any* integer scalar, two generators can be identified
modulo a positive power of five only when their labels agree. -/
theorem generator_labels (d : Nat) (hd : 0 < d) (i j : Fin 3) (c : Int)
    (h : Congr (5^d) (gen i) (mul (scalar c) (gen j))) : i = j := by
  have div : (5 : Int) ∣ 5^d := by
    rw [show d=d-1+1 by omega,Int.pow_succ,Int.mul_comm]
    exact ⟨_,rfl⟩
  obtain ⟨x,_,u,v⟩ := h
  have a := Int.dvd_trans div x
  have b := Int.dvd_trans div u
  have f := Int.dvd_trans div v
  have ci : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have cj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases ci with rfl|rfl|rfl <;> rcases cj with rfl|rfl|rfl <;>
    simp [gen,mul,scalar] at a b f ⊢ <;> omega

/-- Without reduction, a length-two word closes to scalar 2 at every modulus. -/
theorem reverse_control (i : Fin 3) (d : Nat) :
    scalarMod (5^d) (word [(i,false),(i,true)]) ∧
    ¬ ModTwoAudit.Reduced [(i,false),(i,true)] := by
  have step : mul (star (gen i)) ident = star (gen i) := by
    generalize star (gen i) = q
    rcases q with ⟨x,y,u,v⟩
    simp [mul,ident,scalar]
  have w : word [(i,false),(i,true)] = scalar 2 := by
    change mul (gen i) (mul (star (gen i)) ident) = scalar 2
    rw [step]
    exact (gen_inverse_up_to_two i).1
  simp [w,scalarMod,scalar,ModTwoAudit.Reduced]

theorem simultaneous_scale (t : Nat) :
    ∃ d : Nat, 0 < d ∧
      (∀ n : Nat, 2*n ≤ 5*(5^d)^3 → n^4 < 2500^4 * 2^(3*t)) ∧
      ∀ (L : List Step) (ell : Nat), L ≠ [] → L.length = 2*ell →
        ModTwoAudit.Reduced L → scalarMod (5^d) (word L) → t < L.length := by
  obtain ⟨d,pos,lo,hi⟩ := choose_scale t
  exact ⟨d,pos,fun n cap => order_bound n (5^d) t cap hi,
    fun L ell hne len red sc => reduced_length L ell d t hne len red sc lo⟩

end ConstructionAudit
#print axioms ConstructionAudit.half
#print axioms ConstructionAudit.generator_inverse
#print axioms ConstructionAudit.generator_labels
#print axioms ConstructionAudit.reverse_control
#print axioms ConstructionAudit.simultaneous_scale
