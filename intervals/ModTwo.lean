import Std

/-!
Independent audit of the characteristic-two calculation in the cubic construction.
Coordinates (x,y,u,v) denote x+yω+(u+vω)j, where ω²+ω+1=0, j²=-1 and
jω=ω²j. A step consists of a label and a reversal bit (true means reverse).
All products below are integer products before reduction. There is no graph input.
-/
namespace ModTwoAudit

abbrev Q := Int × Int × Int × Int
abbrev Step := Fin 3 × Bool

def ident : Q := (1, 0, 0, 0)

def mul (p q : Q) : Q :=
  let (x,y,u,v) := p
  let (a,b,c,d) := q
  (x*a-y*b-u*(c-d)-v*d, x*b+y*a-y*b-v*c+u*d,
   x*c-y*d+u*(a-b)+v*b, x*d+y*c-y*d+v*a-u*b)

def star (q : Q) : Q :=
  let (x,y,u,v) := q
  (x-y,-y,-u,-v)

def gen (i : Fin 3) : Q :=
  if i = 0 then (1,0,1,0) else if i = 1 then (1,0,0,1) else (1,0,-1,-1)

def factor (s : Step) : Q := if s.2 then star (gen s.1) else gen s.1

def word (L : List Step) : Q := L.foldr (fun s q => mul (factor s) q) ident

/-- Successive labels must differ, regardless of orientation. -/
def Reduced : List Step → Prop
  | [] => True
  | [_] => True
  | s :: t :: l => s.1 ≠ t.1 ∧ Reduced (t :: l)

abbrev F := Bool × Bool
abbrev Bits := Bool × Bool × Bool × Bool

def bit (a : Int) : Bool := decide (a % 2 = 1)

def reduce (p : Q) : Bits :=
  let (x,y,u,v) := p
  (bit x, bit y, bit u, bit v)

theorem residue (x : Int) : x % 2 = 0 ∨ x % 2 = 1 := by omega

theorem bit_add (x y : Int) : bit (x+y) = (bit x ^^ bit y) := by
  unfold bit
  rw [Int.add_emod]
  rcases residue x with h|h <;> rcases residue y with k|k <;> rw [h,k] <;> decide

theorem bit_sub (x y : Int) : bit (x-y) = (bit x ^^ bit y) := by
  unfold bit
  rw [Int.sub_emod]
  rcases residue x with h|h <;> rcases residue y with k|k <;> rw [h,k] <;> decide

theorem bit_mul (x y : Int) : bit (x*y) = (bit x && bit y) := by
  unfold bit
  rw [Int.mul_emod]
  rcases residue x with h|h <;> rcases residue y with k|k <;> rw [h,k] <;> decide

def mul₂ (p q : Bits) : Bits :=
  let (x,y,u,v) := p
  let (a,b,c,d) := q
  ((x && a) ^^ (y && b) ^^ (u && (c ^^ d)) ^^ (v && d),
   (x && b) ^^ (y && a) ^^ (y && b) ^^ (v && c) ^^ (u && d),
   (x && c) ^^ (y && d) ^^ (u && (a ^^ b)) ^^ (v && b),
   (x && d) ^^ (y && c) ^^ (y && d) ^^ (v && a) ^^ (u && b))

theorem reduce_mul (p q : Q) : reduce (mul p q) = mul₂ (reduce p) (reduce q) := by
  obtain ⟨x,y,u,v⟩ := p
  obtain ⟨a,b,c,d⟩ := q
  simp only [reduce, mul, mul₂, bit_add, bit_sub, bit_mul]

/- Pairs stand for a+bω over the field of two elements. -/
def addF (p q : F) : F := (p.1 ^^ q.1, p.2 ^^ q.2)
def mulF (p q : F) : F :=
  ((p.1 && q.1) ^^ (p.2 && q.2), (p.1 && q.2) ^^ (p.2 && q.1) ^^ (p.2 && q.2))

def act (p : Bits) (z : F) : F :=
  let (x,y,u,v) := p
  addF (mulF (x,y) z) (mulF (u,v) (mulF z z))

def root (i : Fin 3) : F :=
  if i = 0 then (true,false) else if i = 1 then (false,true) else (true,true)

def pole (i : Fin 3) : F :=
  if i = 0 then (true,false) else if i = 1 then (true,true) else (false,true)

def op (i : Fin 3) (z : F) : F := addF z (mulF (root i) (mulF z z))

theorem act_factor (s : Step) (z : F) : act (reduce (factor s)) z = op s.1 z := by
  obtain ⟨i,rev⟩ := s
  obtain ⟨a,b⟩ := z
  revert i rev a b
  decide

theorem act_mul (p q : Bits) (z : F) : act (mul₂ p q) z = act p (act q z) := by
  obtain ⟨x,y,u,v⟩ := p
  obtain ⟨a,b,c,d⟩ := q
  obtain ⟨e,f⟩ := z
  revert x y u v a b c d e f
  decide

theorem act_add (p : Bits) (z w : F) :
    act p (addF z w) = addF (act p z) (act p w) := by
  obtain ⟨x,y,u,v⟩ := p
  obtain ⟨a,b⟩ := z
  obtain ⟨c,d⟩ := w
  revert x y u v a b c d
  decide

def zeroF : F := (false,false)
def zeroBits : Bits := (false,false,false,false)

theorem act_zero (z : F) : act zeroBits z = zeroF := by
  obtain ⟨a,b⟩ := z
  revert a b
  decide

theorem act_one (z : F) : act (reduce ident) z = z := by
  obtain ⟨a,b⟩ := z
  revert a b
  decide

theorem pole_inv : ∀ i, mulF (root i) (pole i) = (true,false) := by decide

theorem pole_ne : ∀ i, pole i ≠ zeroF := by decide

theorem pole_distinct : ∀ i j, i ≠ j → pole i ≠ pole j := by decide

theorem op_kernel (i : Fin 3) (z : F) : op i z = zeroF ↔ z = zeroF ∨ z = pole i := by
  obtain ⟨a,b⟩ := z
  revert i a b
  decide

theorem op_range (i : Fin 3) (z : F) : op i z = zeroF ∨ op i z = pole i := by
  obtain ⟨a,b⟩ := z
  revert i a b
  decide

theorem op_other (i j : Fin 3) (h : i ≠ j) : op i (pole j) = pole i := by
  rcases op_range i (pole j) with he|he
  · rcases (op_kernel _ _).mp he with hz|hp
    · exact False.elim (pole_ne j hz)
    · exact False.elim (pole_distinct i j h hp.symm)
  · exact he

theorem act_cons (s : Step) (L : List Step) (z : F) :
    act (reduce (word (s :: L))) z = op s.1 (act (reduce (word L)) z) := by
  change act (reduce (mul (factor s) (word L))) z = _
  rw [reduce_mul, act_mul, act_factor]

/-- At every suffix, the image contains the nonzero point of its first line. -/
theorem pole_attained (s : Step) (L : List Step) (hr : Reduced (s :: L)) :
    ∃ z, act (reduce (word (s :: L))) z = pole s.1 := by
  induction L generalizing s with
  | nil =>
    let j : Fin 3 := if s.1 = 0 then 1 else 0
    have hd : s.1 ≠ j := by unfold j; split <;> omega
    refine ⟨pole j, ?_⟩
    rw [act_cons]
    change op s.1 (act (reduce ident) (pole j)) = _
    rw [act_one, op_other s.1 j hd]
  | cons t L ih =>
    rw [Reduced] at hr
    obtain ⟨z,hz⟩ := ih t hr.2
    exact ⟨z, by rw [act_cons, hz, op_other s.1 t.1 hr.1]⟩

theorem act_zero_input (p : Bits) : act p zeroF = zeroF := by
  obtain ⟨a,b,c,d⟩ := p
  revert a b c d
  decide

/-- The image of a nonempty reduced word equals its first line. -/
theorem line_image (s : Step) (L : List Step) (hr : Reduced (s :: L)) (w : F) :
    (∃ z, act (reduce (word (s :: L))) z = w) ↔ w = zeroF ∨ w = pole s.1 := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [act_cons]
    exact op_range _ _
  · rintro (rfl|rfl)
    · exact ⟨zeroF, act_zero_input _⟩
    · exact pole_attained s L hr

/-- Nonvanishing of the actual four reduced coordinates for arbitrary word lengths. -/
theorem word_nonzero (L : List Step) (hr : Reduced L) : reduce (word L) ≠ zeroBits := by
  cases L with
  | nil => decide
  | cons s L =>
    obtain ⟨z,hz⟩ := pole_attained s L hr
    intro h
    rw [h, act_zero] at hz
    exact pole_ne s.1 hz.symm

theorem bit_false (a : Int) : bit a = false ↔ 2 ∣ a := by
  rw [Int.dvd_iff_emod_eq_zero]
  unfold bit
  rcases residue a with h|h <;> rw [h] <;> decide

def AllEven (p : Q) : Prop :=
  let (x,y,u,v) := p
  2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ u ∧ 2 ∣ v

theorem reduce_eq_zero (p : Q) : reduce p = zeroBits ↔ AllEven p := by
  obtain ⟨x,y,u,v⟩ := p
  simp only [reduce,zeroBits,AllEven,Prod.mk.injEq,bit_false]

theorem word_not_all_even (L : List Step) (hr : Reduced L) : ¬ AllEven (word L) :=
  fun he => word_nonzero L hr ((reduce_eq_zero _).mpr he)

/-- In particular the putative scalar from equality in the norm estimate is excluded. -/
theorem no_even_scalar (L : List Step) (hr : Reduced L) (m : Int) (hm : 2 ∣ m) :
    word L ≠ (m,0,0,0) := by
  intro h
  apply word_not_all_even L hr
  rw [h]
  exact ⟨hm, by decide, by decide, by decide⟩

theorem no_signed_power (L : List Step) (hr : Reduced L) (ell : Nat) (h : 0 < ell) :
    word L ≠ (2^ell,0,0,0) ∧ word L ≠ (-(2^ell),0,0,0) := by
  cases ell with
  | zero => omega
  | succ k =>
    constructor
    · apply no_even_scalar L hr
      exact ⟨2^k, by rw [Int.pow_succ, Int.mul_comm]⟩
    · apply no_even_scalar L hr
      exact ⟨-(2^k), by rw [Int.mul_neg, Int.pow_succ, Int.mul_comm]⟩

#print axioms residue
#print axioms bit_add
#print axioms bit_sub
#print axioms bit_mul
#print axioms reduce_mul
#print axioms act_factor
#print axioms act_mul
#print axioms act_add
#print axioms act_zero
#print axioms act_one
#print axioms pole_inv
#print axioms pole_ne
#print axioms pole_distinct
#print axioms op_kernel
#print axioms op_range
#print axioms op_other
#print axioms act_cons
#print axioms pole_attained
#print axioms act_zero_input
#print axioms line_image
#print axioms word_nonzero
#print axioms bit_false
#print axioms reduce_eq_zero
#print axioms word_not_all_even
#print axioms no_even_scalar
#print axioms no_signed_power

end ModTwoAudit

