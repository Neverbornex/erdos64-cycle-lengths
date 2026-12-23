import Odd17

/- Downstream uses of the public results. No new assumptions on growth or parity. -/
namespace Erdos64.Expander.Check17
open Prune07 Build09 Choice06 Passage13 Rows14 Packing15 Growth17
variable {V : Type} {X : List V} {E : Edges V} {s : Side V} {L T : Nat}
variable [DecidableEq V]
set_option exponentiation.threshold 512

/-- Two separate positions in the list really give two disjoint rings.
    The length is on the far side of the old boundary. -/
theorem twice (h : Setup15 X E L) (hit : ¬ Square13 (induced E s))
    (high : X.length < T^7) (even : T%2 = 0)
    (pay : 64*(L^3*(mass X s + 2*T)) ≤ X.length) :
    X.length < T^7 ∧
    ∃ f : Fin 2 → Fin T → V,
      (∀ i a, f i a ∈ X ∧ s (f i a) = false) ∧
      (∀ i a, Adj E (f i a) (f i (next14 a))) ∧
      ∀ i j a b, f i a = f j b → i = j ∧ a = b := by
  let J := scale15 L
  have a := h.large
  obtain ⟨lo,hi,_⟩ := scale_bounds15 a
  have room : J^392 < X.length := by
    have m := Nat.pow_le_pow_left hi 392
    have n := doubleRoom15 a
    have l := window_room a h.window
    unfold J
    omega
  have k : 8192 ≤ J := Nat.le_trans a lo
  have b := (headroom17 k room high).1
  have small : cutoff16 (scale15 L) ≤ T := by
    have y := (cutoff_bounds16 k).2
    have z : J^16 ≤ J^26 := Nat.pow_le_pow_right (by omega) (by decide)
    change cutoff16 J ≤ T
    omega
  let lens := fun _ : Fin 2 => T
  have bill := tallyBound16 lens (H := T) (fun _ => Nat.le_refl _) (alphabet 2)
  rw [alphabet_length] at bill
  have price := Nat.le_trans (Nat.mul_le_mul_left 64 (Nat.mul_le_mul_left (L^3)
    (Nat.add_le_add (Nat.le_refl (mass X s)) bill))) pay
  obtain ⟨f,whereF,closes,inj⟩ := prescribed17 h hit lens price (fun _ => ⟨small,even⟩)
  refine ⟨high,f,whereF,closes,?_⟩
  intro i j p q eq
  obtain ⟨same,pos⟩ := inj i j p q eq
  exact ⟨same,Fin.ext pos⟩

/-- H is the exact floor square root, expressed by adjacent integer inequalities. -/
theorem floorEndpoint (h : Setup15 X E L) (c : Nat) (hc : 1 ≤ c) (hc' : c ≤ 64) :
    ∃ H, cutoff16 (scale15 L) ≤ H ∧ L ≤ H ∧
      c*(L^3*H^2) ≤ X.length ∧ X.length < c*(L^3*(H+1)^2) := by
  let J := scale15 L
  obtain ⟨lo,hi,_⟩ := scale_bounds15 h.large
  have a : 8192 ≤ J := Nat.le_trans h.large lo
  have room : J^392 < X.length := by
    have m := Nat.pow_le_pow_left hi 392
    have n := doubleRoom15 h.large
    have l := window_room h.large h.window
    unfold J
    omega
  have test : c*(L^3*(J^16)^2) ≤ X.length := by
    have t := Nat.mul_le_mul hc' (Nat.mul_le_mul_right ((J^16)^2) (Nat.pow_le_pow_left lo 3))
    change c*(L^3*(J^16)^2) ≤ 64*(J^3*(J^16)^2) at t
    rw [← Nat.pow_mul, ← Nat.pow_add] at t
    rw [← Nat.pow_mul]
    have gap35 : 64*J^(3+16*2) ≤ J^392 := gap a (by decide) (by decide)
    exact Nat.le_trans t (Nat.le_trans gap35 (Nat.le_of_lt room))
  have bound : ∀ z : Nat, c*(L^3*z^2) ≤ X.length → z ≤ X.length := by
    intro z hz
    have nz : 1 ≤ L^3 := Nat.pow_pos (by have := h.large; omega)
    have lower := Nat.mul_le_mul hc (Nat.mul_le_mul nz (show z ≤ z^2 from Nat.le_pow (by decide)))
    simpa using Nat.le_trans lower hz
  obtain ⟨H,ok,best⟩ := attain (fun z : Nat => z) (fun z => c*(L^3*z^2) ≤ X.length)
    ⟨J^16,test⟩ X.length bound
  have large : J^16 ≤ H := best _ test
  refine ⟨H,Nat.le_trans (cutoff_bounds16 a).2 large,
    Nat.le_trans lo (Nat.le_trans (Nat.le_pow (by decide)) large),ok,?_⟩
  exact Nat.lt_of_not_le (fun bad => Nat.not_succ_le_self H (best (H+1) bad))

theorem squareFree (h : Setup15 X E L) (sq : ¬ Cyclic14 X (Adj E) 4) :
    ∃ H, 32*(L^3*H^2) ≤ X.length ∧ X.length < 32*(L^3*(H+1)^2) ∧
      AllThrough17 X E L H (EmptySide V) := by
  obtain ⟨H,low,_,pay,top⟩ := floorEndpoint h 32 (by decide) (by decide)
  have fee := Nat.mul_le_mul_left (L^3) (Nat.mul_le_mul_right H (show 2*(H/2) ≤ H by omega))
  rw [Nat.mul_assoc 2,Nat.mul_left_comm (L^3) 2,← Nat.pow_two] at fee
  refine ⟨H,pay,top,together17 h ?_ low ?_⟩
  · exact fun bad => sq (toCyclic14 h.initial.simple (four_cycle14 bad.lift))
  · rw [empty_mass,Nat.zero_add]
    omega

theorem masked (h : Setup15 X E L) (hit : ¬ Square13 (induced E s))
    (light : 128*(L^3*mass X s) ≤ X.length) :
    ∃ H, 64*(L^3*H^2) ≤ X.length ∧ X.length < 64*(L^3*(H+1)^2) ∧
      AllThrough17 X E L H s ∧
      X.length < (2*H)^7 ∧ Prescribed16 X E s (fun _ : Fin 2 => 2*H) := by
  obtain ⟨H,low,le,pay,top⟩ := floorEndpoint h 64 (by decide) (by decide)
  have big := Nat.le_trans h.large le
  have fee := Nat.mul_le_mul_left (L^3) (Nat.mul_le_mul_right H (show 2*(H/2) ≤ H by omega))
  rw [Nat.mul_assoc 2,Nat.mul_left_comm (L^3) 2,← Nat.pow_two] at fee
  have joint := together17 h hit low (by rw [Nat.mul_add]; omega)
  have high : X.length < (2*H)^7 := by
    have t := Nat.mul_le_mul (Nat.pow_le_pow_left le 3)
      (Nat.pow_le_pow_left (show H+1 ≤ 2*H by omega) 2)
    have u := Nat.mul_le_mul_left 64 t
    rw [productPower15 2 H 2,Nat.mul_left_comm (H^3),← Nat.pow_add,← Nat.mul_assoc 64 (2^2)] at u
    have v : 256*H^5 ≤ H^7 := gap big (by decide) (by decide)
    exact Nat.lt_of_lt_of_le top (Nat.le_trans u
      (Nat.le_trans v (Nat.pow_le_pow_left (by omega) 7)))
  have lowFee : 2*(2*(2*H)) ≤ H^2 := by
    have a := Nat.mul_le_mul_right H (show 8 ≤ H by omega)
    rw [Nat.pow_two]
    omega
  have cmp := Nat.mul_le_mul_left (L^3) lowFee
  rw [Nat.mul_left_comm (L^3) 2] at cmp
  obtain ⟨_,f,inside,edge,inj⟩ := twice h hit high (by omega) (by rw [Nat.mul_add]; omega)
  refine ⟨H,pay,top,joint,high,f,inside,edge,?_⟩
  intro i j a b eq
  have both := inj i j a b eq
  exact ⟨both.1,congrArg Fin.val both.2⟩

#check @twice
#check @floorEndpoint
#check @squareFree
#check @masked
#print axioms twice
#print axioms floorEndpoint
#print axioms squareFree
#print axioms masked
end Erdos64.Expander.Check17
