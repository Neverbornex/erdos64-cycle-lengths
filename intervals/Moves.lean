import Frame
import Residues

/-! On norm one use q_i. On norm two use the conjugate divided by two.
The integer b satisfies 2b = 1 + 5^d. -/
namespace Direct
open ConstructionAudit NormAudit
variable {d : Nat} {b m : Int} {x y : Q}

def side (v : Vertex d) : Bool := decide (norm v.val % 5^d = 2)

theorem norm_side (v : Vertex d) : norm v.val % 5^d = if side v then 2 else 1 := by
  have h := v.property.2
  unfold side
  split <;> simp_all

theorem half_mod (hb : 2*b = 1 + 5^d) : 2*b % (5^d) = 1 % (5^d) := by
  rw [hb,mod_sub,show (1:Int)+5^d-1=5^d by omega]
  exact Int.dvd_refl _

theorem right_red (h : red m x = red m y) (z : Q) :
    red m (mul x z) = red m (mul y z) := red_mul h rfl

theorem left_red (z : Q) (h : red m x = red m y) :
    red m (mul z x) = red m (mul z y) := red_mul rfl h

def turn (b : Int) (rev : Bool) (i : Fin 3) : Q :=
  if rev then mul (star (gen i)) (scalar b) else gen i

theorem turn_inverse (hb : 2*b = 1 + 5^d) (rev : Bool) (i : Fin 3) :
    red (5^d) (mul (turn b rev i) (turn b (!rev) i)) = red (5^d) ident := by
  obtain ⟨l,r⟩ := gen_inverse_up_to_two i
  cases rev
  · change red _ (mul (gen i) (mul (star (gen i)) (scalar b))) = _
    rw [←mul_assoc,l,scalar_mul_scalar]
    exact red_scalar (half_mod hb)
  · change red _ (mul (mul (star (gen i)) (scalar b)) (gen i)) = _
    rw [mul_assoc,←mul_scalar_comm,←mul_assoc,r,scalar_mul_scalar]
    exact red_scalar (half_mod hb)

theorem turn_norm (hd : 0 < d) (hb : 2*b = 1 + 5^d) (v : Vertex d) (i : Fin 3) :
    norm (red (5^d) (mul v.val (turn b (side v) i))) % 5^d = if side v then 1 else 2 := by
  have big := large hd
  have h1 : (1 : Int) % (5^d) = 1 := Int.emod_eq_of_lt (by decide) (by omega)
  have h2 : (2 : Int) % (5^d) = 2 := Int.emod_eq_of_lt (by decide) (by omega)
  rw [red_norm (red_red _ _),norm_mul,Int.mul_emod,norm_side]
  cases side v
  · simp [turn,norm_gen,h2]
  · change (2 * (norm (mul (star (gen i)) (scalar b)) % (5^d))) % (5^d) = 1
    rw [norm_mul,norm_star,norm_gen,scalar_norm]
    have h : (2 : Int)*(2*(b*b)) = (2*b)*(2*b) := by
      rw [Int.mul_assoc (2:Int) b,Int.mul_left_comm b 2 b]
    calc
      _ = 2*(2*(b*b)) % (5^d) := by rw [Int.mul_emod 2 (2*(b*b)),h2]
      _ = (1*1) % (5^d) := by rw [h]; exact mod_mul (half_mod hb) (half_mod hb)
      _ = 1 := by rw [Int.one_mul,h1]

def move (hd : 0 < d) (hb : 2*b = 1 + 5^d) (v : Vertex d) (i : Fin 3) : Vertex d :=
  ⟨red (5^d) (mul v.val (turn b (side v) i)),red_red _ _,by
    rw [turn_norm hd hb]
    split <;> simp⟩

theorem move_flip (hd : 0 < d) (hb : 2*b = 1 + 5^d) (v : Vertex d) (i : Fin 3) :
    side (move hd hb v i) = !(side v) := by
  change decide (norm (red (5^d) (mul v.val (turn b (side v) i))) % 5^d = 2) = _
  rw [turn_norm hd hb]
  cases side v <;> decide

theorem move_val (hd : 0 < d) (hb : 2*b = 1 + 5^d) (v : Vertex d) (i : Fin 3) :
    (move hd hb v i).val = red (5^d) (mul v.val (turn b (side v) i)) := rfl

theorem move_back (hd : 0 < d) (hb : 2*b = 1 + 5^d) (v : Vertex d) (i : Fin 3) :
    move hd hb (move hd hb v i) i = v := by
  apply Subtype.ext
  rw [move_val,move_flip,move_val,right_red (red_red _ _),mul_assoc,
      left_red _ (turn_inverse hb _ _),mul_ident]
  exact v.property.1

theorem forward_sep (hd : 0 < d) (hb : 2*b = 1 + 5^d) (v : Vertex d) (i j : Fin 3)
    (f : side v = false) (h : move hd hb v i = move hd hb v j) : i = j := by
  have eq := congrArg Subtype.val h
  rw [move_val,move_val,f] at eq
  apply generator_labels d hd i j 1
  change Congr _ _ (mul ident _)
  rw [ident_mul]
  exact red_iff.mp (cancel_left (norm_unit hd v) eq)

theorem move_sep (hd : 0 < d) (hb : 2*b = 1 + 5^d) (v : Vertex d) (i j : Fin 3)
    (h : move hd hb v i = move hd hb v j) : i = j := by
  cases s : side v with
  | false => exact forward_sep hd hb v i j s h
  | true =>
    apply forward_sep hd hb (move hd hb v i) i j
    · rw [move_flip,s]; rfl
    · rw [move_back,h,move_back]

def actual (hd : 0 < d) (hb : 2*b = 1 + 5^d) : Frame (Vertex d) where
  side := side
  step := move hd hb
  flip := move_flip hd hb
  back := move_back hd hb
  sep := move_sep hd hb

end Direct
#print axioms Direct.side
#print axioms Direct.norm_side
#print axioms Direct.half_mod
#print axioms Direct.right_red
#print axioms Direct.left_red
#print axioms Direct.turn
#print axioms Direct.turn_inverse
#print axioms Direct.turn_norm
#print axioms Direct.move
#print axioms Direct.move_flip
#print axioms Direct.move_val
#print axioms Direct.move_back
#print axioms Direct.forward_sep
#print axioms Direct.move_sep
#print axioms Direct.actual
