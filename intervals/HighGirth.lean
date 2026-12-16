import Std

/-!
# Packing power-of-two cycles at girth greater than 52

Research preprint, December 2026. This file compiles with Lean 4.19.0
and its bundled Std library. All supporting declarations are included.
No locally built imports, Mathlib, network connection or Python required.

For a quick statement check, start just below this header at ListForm.packing.
It uses lists of distinct vertices, cyclic succession, and undirected edges
as sorted pairs. ListForm.family proves this proposition near the end.
RawLog.power and RawLog.packing spell out the same bounds directly.
Reader.family_check gives the indexed formulation. The last section,
SameShort, proves the unrestricted short-cycle alternative.

Suggested reading order for the main argument:
* RawLog, LogPack and LogWindow for the graph statements and the scale choice
* CountUnion, CountRepeat, CountFamily for simultaneous selection
* LogGain, LogBill and LogStage for the logarithmic last step
* SmallCost, SmallExit and the last-exit argument in the Exit namespace
* MicroFirst and the Low comparison for control from the first threshold
* LegalRec for absent lengths, GlueEnergyGrid for the joining inequality
* Core for finite summation and squared-energy conventions

AI-assisted work. The companion paper gives the credits and limitations.
-/


/-! ## AuditFormal -/
section

namespace ListForm
abbrev Graph (n : Nat) := Fin n → Fin n → Bool
variable {n : Nat}

def degree (A : Graph n) (v : Fin n) := ((List.finRange n).filter (A v)).length

def simple (A : Graph n) := 0 < n ∧ (∀ x, A x x = false) ∧ (∀ x y, A x y = A y x)

def successor (k : Nat) (i : Fin k) : Fin k :=
  if h : i.val + 1 < k then ⟨i.val + 1,h⟩ else ⟨0,by omega⟩

def circuit (A : Graph n) (L : List (Fin n)) :=
  L.Nodup ∧ ∀ i : Fin L.length, A (L.get i) (L.get (successor L.length i)) = true

def high (A : Graph n) :=
  ∀ L : List (Fin n), circuit A L → 3 ≤ L.length → 52 < L.length

def pair (x y : Fin n) := (min x.val y.val,max x.val y.val)
def edges (L : List (Fin n)) : List (Nat × Nat) :=
  List.ofFn (fun i : Fin L.length => pair (L.get i) (L.get (successor L.length i)))

def main : Prop := ∀ (n : Nat) (A : Graph n), simple A → high A →
  (∀ v, 3 ≤ degree A v) → ∃ L, circuit A L ∧ ∃ e : Nat, 11 ≤ e ∧ L.length = 2^e

def budget : Prop := ∀ (n : Nat) (A : Graph n), simple A → high A →
  ((List.finRange n).map (fun v => 3 - degree A v)).sum ≤ n / 1000 →
  ∃ L, circuit A L ∧ ∃ e : Nat, 11 ≤ e ∧ L.length = 2^e ∧ L.length ≤ 1266205*(n.log2+1)

def count (n : Nat) := n / (5064820000*(n.log2+1)) + 1

def packing : Prop := ∀ (n : Nat) (A : Graph n), simple A → high A →
  (∀ v, 3 ≤ degree A v) →
  ∃ (e : Nat) (L : Fin (count n) → List (Fin n)),
    11 ≤ e ∧ 2^e ≤ 1266205*(n.log2+1) ∧
    (∀ i, circuit A (L i) ∧ (L i).length = 2^e) ∧
    (∀ i j, i ≠ j → ∀ p, p ∈ edges (L i) → p ∉ edges (L j)) ∧
    ((∀ v, degree A v = 3) → ∀ i j, i ≠ j → ∀ v, v ∈ L i → v ∉ L j)
end ListForm

end


/-! ## Intended -/
section

/- The intended statements, stated using only Lean's standard library. -/
namespace Reader
abbrev Edges (n : Nat) := Fin n → Fin n → Bool
def step {k : Nat} (p : Fin k) : Fin k :=
  ⟨(p.val + 1) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt)⟩
def ring {k n : Nat} (g : Edges n) (f : Fin k → Fin n) : Prop :=
  (∀ p q, f p = f q → p = q) ∧ ∀ p, g (f p) (f (step p)) = true
def apart {k n : Nat} (f h : Fin k → Fin n) : Prop :=
  ∀ p q, ¬ ((f p = h q ∧ f (step p) = h (step q)) ∨
            (f p = h (step q) ∧ f (step p) = h q))
def high {n : Nat} (g : Edges n) (bound : Nat) : Prop :=
  ∀ k, 3 ≤ k → k ≤ bound → ¬ ∃ f : Fin k → Fin n, ring g f
def neighbors {n : Nat} (g : Edges n) (p : Fin n) : Nat :=
  ((List.finRange n).filter (g p)).length

def Deficit (limit : Nat) : Prop :=
  ∀ (n : Nat) (g : Edges n), 0 < n → (∀ p q, g p q = g q p) → (∀ p, g p p = false) →
    1000 * ((List.finRange n).map (fun p => 3 - neighbors g p)).sum ≤ n →
    high g limit →
    ∃ e : Nat, 11 ≤ e ∧ 2^e ≤ 1266205 * (n.log2 + 1) ∧
      ∃ f : Fin (2^e) → Fin n, ring g f

def Family (limit : Nat) : Prop :=
  ∀ (n : Nat) (g : Edges n), 0 < n → (∀ p q, g p q = g q p) → (∀ p, g p p = false) →
    (∀ p, ∃ x y z, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ g p x = true ∧ g p y = true ∧ g p z = true) →
    high g limit →
    ∃ e m : Nat, 11 ≤ e ∧ 2^e ≤ 1266205 * (n.log2 + 1) ∧
      0 < m ∧ n < 5064820000 * (n.log2 + 1) * m ∧
      ∃ f : Fin m → Fin (2^e) → Fin n,
        (∀ i, ring g (f i)) ∧
        (∀ i j, i ≠ j → apart (f i) (f j)) ∧
        ((∀ p, neighbors g p ≤ 3) → ∀ i j, i ≠ j → ∀ p q, f i p ≠ f j q)
end Reader

end


/-! ## Core -/
section

namespace StageZero
variable {V W : Type}
def sumN (xs : List V) (f : V → Nat) := (xs.map f).sum
abbrev mat (V : Type) := V → V → Nat
def act (xs : List V) (A : mat V) (v : V → Nat) (i : V) := sumN xs (fun j => A i j * v j)
def energy (xs : List V) (v : V → Nat) := sumN xs (fun i => v i * v i)
def Bound (xs : List V) (A : mat V) (L R : Nat) : Prop :=
  ∀ v, L*L*energy xs (act xs A v) ≤ R*R*energy xs v
@[simp] theorem sn_nil (f : V → Nat) : sumN [] f = 0 := rfl
@[simp] theorem sn_cons (x : V) (xs : List V) (f : V → Nat) :
    sumN (x::xs) f = f x + sumN xs f := by simp [sumN]
theorem sn_congr {xs : List V} {f g : V → Nat}
    (h : ∀ i, i ∈ xs → f i = g i) : sumN xs f = sumN xs g := by
  unfold sumN
  rw [List.map_congr_left h]
theorem sn_le {xs : List V} {f g : V → Nat}
    (h : ∀ i, i ∈ xs → f i ≤ g i) : sumN xs f ≤ sumN xs g := by
  induction xs with
  | nil => simp
  | cons i xs ih => exact Nat.add_le_add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))
theorem sn_add (xs : List V) (f g : V → Nat) :
    sumN xs (fun i => f i + g i) = sumN xs f + sumN xs g := by
  induction xs <;> simp_all [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
theorem sn_mul (xs : List V) (f : V → Nat) (c : Nat) :
    sumN xs (fun i => f i * c) = sumN xs f * c := by
  induction xs <;> simp_all [Nat.add_mul]
theorem mul_sn (c : Nat) (xs : List V) (f : V → Nat) :
    sumN xs (fun i => c * f i) = c * sumN xs f := by
  induction xs <;> simp_all [Nat.mul_add]
@[simp] theorem sn_zero (xs : List V) : sumN xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all
theorem sn_swap (xs : List V) (ys : List W) (f : V → W → Nat) :
    sumN xs (fun i => sumN ys (f i)) = sumN ys (fun j => sumN xs (fun i => f i j)) := by
  induction xs <;> simp_all [sn_add]
end StageZero

end


/-! ## LongestReturn -/
section

/-!
Finite words indexed by 0,...,k. The tail beyond k is never used.
There is no condition on the turn joining the last edge to the first.
The graph relation need not be symmetric, as the proof uses only forward steps.
-/
namespace StageZero
variable {V : Type} {E : V → V → Prop} {x : Nat → V} {k t : Nat}

def Walk (E : V → V → Prop) (x : Nat → V) (k : Nat) : Prop :=
  ∀ r, r < k → E (x r) (x (r + 1))

def NB (x : Nat → V) (k : Nat) : Prop :=
  ∀ r, r + 2 ≤ k → x r ≠ x (r + 2)

def Cycle (E : V → V → Prop) (k : Nat) : Prop :=
  3 ≤ k ∧ ∃ x, Walk E x k ∧ x 0 = x k ∧
    ∀ a b, a < b → b < k → x a ≠ x b

def High (E : V → V → Prop) (t : Nat) : Prop :=
  ∀ d, d ≤ t → ¬ Cycle E d

def Gap (x : Nat → V) (k t : Nat) : Prop :=
  ∀ a b, a < b → b ≤ k → x a = x b → t < b - a

def Proper (x : Nat → V) (k i j : Nat) : Prop :=
  i < j ∧ j ≤ k ∧ j - i < k ∧ x i = x j

def Longest (x : Nat → V) (k i j : Nat) : Prop :=
  Proper x k i j ∧ ∀ a b, Proper x k a b → b - a ≤ j - i

theorem sliceWalk (w : Walk E x k) {a d : Nat} (h : a+d ≤ k) :
    Walk E (fun r => x (a+r)) d := by
  intro r hr
  exact w (a+r) (by omega)

theorem sliceNB (w : NB x k) {a d : Nat} (h : a+d ≤ k) :
    NB (fun r => x (a+r)) d := by
  intro r hr
  exact w (a+r) (by omega)

theorem gap_of_girth (ir : ∀ v, ¬ E v v) (g : High E t)
    (w : Walk E x k) (nb : NB x k) : Gap x k t := by
  have aux : ∀ d a, 0 < d → a+d ≤ k → x a = x (a+d) → t < d := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro a hd ha hx
      apply Nat.lt_of_not_ge
      intro small
      have h1 : d ≠ 1 := by
        intro e
        subst d
        have edge := w a (by omega)
        rw [← hx] at edge
        exact ir _ edge
      have h2 : d ≠ 2 := by
        intro e
        subst d
        exact nb a ha hx
      apply g d small
      refine ⟨by omega, fun r => x (a+r), sliceWalk w ha, hx, ?_⟩
      intro i j hij hj eq
      have e : x (a+i) = x (a+i+(j-i)) := by
        rw [show a+i+(j-i) = a+j by omega]
        exact eq
      have h := ih (j-i) (by omega) (a+i) (by omega) (by omega) e
      omega
  intro a b hab hb eq
  exact aux (b-a) a (by omega) (by omega) (by rwa [show a+(b-a)=b by omega])

theorem choose_longest (h : ∃ i j, Proper x k i j) :
    ∃ i j, Longest x k i j := by
  have aux : ∀ d i j, k-(j-i) = d → Proper x k i j → ∃ a b, Longest x k a b := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i j hd hp
      by_cases hmore : ∃ a b, Proper x k a b ∧ j-i < b-a
      · obtain ⟨a,b,hp',hlt⟩ := hmore
        have h := hp.2.2.1
        exact ih (k-(b-a)) (by omega) a b rfl hp'
      · refine ⟨i,j,hp,?_⟩
        intro a b h
        exact Nat.le_of_not_gt (fun e => hmore ⟨a,b,h,e⟩)
  obtain ⟨i,j,hp⟩ := h
  exact aux _ i j rfl hp

def trim (x : Nat → V) (i p r : Nat) : V :=
  if r ≤ i then x r else x (r+p)

theorem trim_left {i p r : Nat} (h : r ≤ i) : trim x i p r = x r :=
  if_pos h

theorem trim_right {i p r : Nat} (eq : x i = x (i+p)) (h : i ≤ r) :
    trim x i p r = x (r+p) := by
  by_cases hr : r ≤ i
  · have e : r=i := by omega
    subst r
    exact (trim_left (Nat.le_refl i)).trans eq
  exact if_neg hr

theorem trim_walk (w : Walk E x k) {i p q : Nat} (len : p+q=k)
    (eq : x i = x (i+p)) : Walk E (trim x i p) q := by
  intro r hr
  by_cases h : r < i
  · rw [trim_left (by omega : r ≤ i),trim_left (by omega : r+1 ≤ i)]
    exact w r (by omega)
  · rw [trim_right eq (by omega : i ≤ r),trim_right eq (by omega : i ≤ r+1),
        show r+1+p = r+p+1 by omega]
    exact w (r+p) (by omega)

theorem trim_nb (nb : NB x k) {i p q : Nat} (len : p+q=k)
    (long : Longest x k i (i+p)) (hne : q ≠ 2) :
    NB (trim x i p) q := by
  have eq := long.1.2.2.2
  intro r hr
  by_cases h : r+2 ≤ i
  · rw [trim_left (by omega : r ≤ i),trim_left h]
    exact nb r (by omega)
  by_cases h' : i ≤ r
  · rw [trim_right eq h',trim_right eq (by omega : i ≤ r+2),
        show r+2+p=r+p+2 by omega]
    exact nb (r+p) (by omega)
  rw [trim_left (by omega : r ≤ i),trim_right eq (by omega : i ≤ r+2)]
  intro repeatEq
  have larger := long.2 r (r+2+p) ⟨by omega,by omega,by omega,repeatEq⟩
  omega

/- The combinatorial split behind (3). The two-edge remainder has a
   unique cut position. In the other case the cut lies in 0,...,q. -/
theorem split_return (ir : ∀ v, ¬ E v v) (g : High E t)
    (ht : 2 ≤ t) (hk : 2*t < k) (absent : ¬ Cycle E k)
    (w : Walk E x k) (nb : NB x k) (closed : x 0 = x k) :
    ∃ i p q, p+q=k ∧ t<p ∧ i≤q ∧ Longest x k i (i+p) ∧
      Walk E (fun r => x (i+r)) p ∧ NB (fun r => x (i+r)) p ∧
      x i = x (i+p) ∧ Walk E (trim x i p) q ∧
      trim x i p 0 = trim x i p q ∧
      ((q=2 ∧ i=1) ∨ (t<q ∧ NB (trim x i p) q)) := by
  have ex : ∃ i j, Proper x k i j := by
    apply Classical.byContradiction
    intro h
    apply absent
    refine ⟨by omega,x,w,closed,?_⟩
    intro a b hab hb eq
    exact h ⟨a,b,hab,by omega,by omega,eq⟩
  obtain ⟨i,j,h⟩ := choose_longest ex
  obtain ⟨hij,hjk,hs,heq⟩ := h.1
  let p := j-i
  let q := k-p
  have ij : i+p=j := by omega
  have len : p+q=k := by omega
  have lng : Longest x k i (i+p) := by rwa [ij]
  have eq : x i = x (i+p) := by rwa [ij]
  have gap := gap_of_girth ir g w nb
  have tw := trim_walk w len eq
  have tc : trim x i p 0 = trim x i p q := by
    rw [trim_left (Nat.zero_le i), trim_right eq (by omega : i≤q),
        show q+p=k by omega]
    exact closed
  refine ⟨i,p,q,len,gap i j hij hjk heq,by omega,lng,sliceWalk w (by omega),
    sliceNB nb (by omega),eq,tw,tc,?_⟩
  by_cases h2 : q=2
  · left
    have left : i ≠ 0 := by
      intro hi
      subst i
      have hshort := gap j k (by omega) (by omega) (heq.symm.trans closed)
      omega
    have right : j ≠ k := by
      intro hj
      have e : x 0 = x i := closed.trans (by rw [← hj]; exact heq.symm)
      have hshort := gap 0 i (by omega) (by omega) e
      omega
    exact ⟨h2,by omega⟩
  · right
    have tn := trim_nb nb len lng h2
    have qgap := gap_of_girth ir g tw tn 0 q (by omega) (by omega) tc
    exact ⟨by omega,tn⟩

/- With the position and the two pieces fixed the original word is
   determined on all of its relevant indices, including both ends. -/
theorem reconstruct {i p q : Nat} {y : Nat → V} (hi : i ≤ q)
    (block : ∀ r, r ≤ p → x (i+r) = y (i+r))
    (rest : ∀ r, r ≤ q → trim x i p r = trim y i p r) :
    ∀ r, r ≤ p+q → x r = y r := by
  intro r hr
  by_cases left : r ≤ i
  · have h := rest r (by omega)
    rw [trim_left left,trim_left left] at h
    exact h
  by_cases mid : r ≤ i+p
  · have h := block (r-i) (by omega)
    rwa [show i+(r-i)=r by omega] at h
  have h := rest (r-p) (by omega)
  have hi' : ¬ r-p ≤ i := by omega
  simp only [trim, if_neg hi', show r-p+p=r by omega] at h
  exact h

end StageZero

end


/-! ## Words -/
section

/-!
Every bounded word is represented by its constant continuation after the last
vertex. The catalogue contains each valid representative exactly once. Its
existence needs only a finite list covering V, which may repeat vertices.
-/
namespace StageZero
variable {V : Type} {E : V → V → Prop} {x y : Nat → V} {v : V} {k t r : Nat}

def Valid (E : V → V → Prop) (v : V) (k : Nat) (x : Nat → V) : Prop :=
  Walk E x k ∧ NB x k ∧ x 0 = v ∧ x k = v

def canon (k : Nat) (x : Nat → V) (r : Nat) := x (min r k)

theorem canon_eval (x : Nat → V) (hr : r ≤ k) : canon k x r = x r := by
  rw [canon, Nat.min_eq_left hr]

theorem canon_idem (k : Nat) (x : Nat → V) : canon k (canon k x) = canon k x := by
  funext i
  exact canon_eval x (Nat.min_le_right i k)

theorem Valid.canon_valid (h : Valid E v k x) : Valid E v k (canon k x) := by
  refine ⟨?_, ?_, (canon_eval x (Nat.zero_le k)).trans h.2.2.1,
    (canon_eval x (Nat.le_refl k)).trans h.2.2.2⟩
  · intro i hi
    rw [canon_eval x (by omega : i ≤ k), canon_eval x (by omega : i+1 ≤ k)]
    exact h.1 i hi
  · intro i hi
    rw [canon_eval x (by omega : i ≤ k), canon_eval x hi]
    exact h.2.1 i hi

structure Catalog (E : V → V → Prop) where
  words : V → Nat → List (Nat → V)
  nd : ∀ v k, (words v k).Nodup
  mem : ∀ v k x, x ∈ words v k ↔ Valid E v k x ∧ canon k x = x

theorem canon_mem (C : Catalog E) (h : Valid E v k x) : canon k x ∈ C.words v k :=
  (C.mem _ _ _).mpr ⟨h.canon_valid, canon_idem k x⟩

theorem word_ext (C : Catalog E) (hx : x ∈ C.words v k) (hy : y ∈ C.words v k)
    (h : ∀ r, r ≤ k → x r = y r) : x = y := by
  rw [← ((C.mem _ _ _).mp hx).2, ← ((C.mem _ _ _).mp hy).2]
  funext i
  exact h _ (Nat.min_le_right i k)

private theorem wordCoverWords (xs : List V) (all : ∀ v, v ∈ xs) (k : Nat) :
    ∃ ys : List (Nat → V), ∀ x : Nat → V, canon k x ∈ ys := by
  induction k with
  | zero =>
    refine ⟨xs.map (fun v _ => v), fun x => List.mem_map.mpr ⟨x 0, all _, ?_⟩⟩
    funext i
    simp [canon]
  | succ k ih =>
    obtain ⟨ys, hy⟩ := ih
    refine ⟨ys.flatMap (fun y => xs.map (fun v i => if i ≤ k then y i else v)), ?_⟩
    intro x
    refine List.mem_flatMap.mpr ⟨canon k x, hy x,
      List.mem_map.mpr ⟨x (k+1), all _, ?_⟩⟩
    funext i
    by_cases hi : i ≤ k
    · rw [if_pos hi, canon_eval x hi, canon_eval x (by omega : i ≤ k+1)]
    · rw [if_neg hi, canon, Nat.min_eq_right (by omega : k+1 ≤ i)]

private theorem selectOnce {A : Type} (p : A → Prop) (xs : List A) :
    ∃ ys : List A, ys.Nodup ∧ ∀ a, a ∈ ys ↔ a ∈ xs ∧ p a := by
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons x xs ih =>
    obtain ⟨ys, nd, h⟩ := ih
    by_cases ok : p x ∧ x ∉ ys
    · refine ⟨x :: ys, List.nodup_cons.mpr ⟨ok.2, nd⟩, ?_⟩
      intro a
      by_cases eq : a = x
      · simp [eq,ok.1]
      · simp [eq,h]
    · refine ⟨ys, nd, ?_⟩
      intro a
      by_cases eq : a = x
      · subst a
        constructor
        · exact fun ha => ⟨by simp, ((h _).mp ha).2⟩
        · exact fun ha => Classical.byContradiction (fun hn => ok ⟨ha.2, hn⟩)
      · simp [eq,h]

private theorem wordList (E : V → V → Prop) (xs : List V) (all : ∀ v, v ∈ xs)
    (v : V) (k : Nat) :
    ∃ ys : List (Nat → V), ys.Nodup ∧ ∀ x, x ∈ ys ↔ Valid E v k x ∧ canon k x = x := by
  obtain ⟨ws, hw⟩ := wordCoverWords xs all k
  obtain ⟨ys, nd, h⟩ := selectOnce (fun x => Valid E v k x ∧ canon k x = x) ws
  refine ⟨ys, nd, ?_⟩
  intro x
  rw [h]
  exact ⟨fun a => a.2, fun a => ⟨a.2 ▸ hw x, a⟩⟩

noncomputable def catalog (E : V → V → Prop) (xs : List V) (all : ∀ v, v ∈ xs) :
    Catalog E where
  words v k := Classical.choose (wordList E xs all v k)
  nd v k := (Classical.choose_spec (wordList E xs all v k)).1
  mem v k := (Classical.choose_spec (wordList E xs all v k)).2

/- A fixed choice, even if several proper returns maximize separation. -/
structure Cut (E : V → V → Prop) (t k : Nat) (x : Nat → V) where
  i : Nat
  p : Nat
  q : Nat
  len : p+q=k
  hp : t<p
  hi : i≤q
  longest : Longest x k i (i+p)
  bw : Walk E (fun r => x (i+r)) p
  bn : NB (fun r => x (i+r)) p
  eq : x i = x (i+p)
  rwk : Walk E (trim x i p) q
  rc : trim x i p 0 = trim x i p q
  alt : (q=2 ∧ i=1) ∨ (t<q ∧ NB (trim x i p) q)

noncomputable def pickCut (ir : ∀ v, ¬ E v v) (g : High E t)
    (ht : 2 ≤ t) (hk : 2*t < k) (absent : ¬ Cycle E k) (h : Valid E v k x) :
    Cut E t k x := by
  apply Classical.choice
  obtain ⟨i,p,q,len,hp,hi,longest,bw,bn,eq,rwk,rc,alt⟩ :=
    split_return ir g ht hk absent h.1 h.2.1 (h.2.2.1.trans h.2.2.2.symm)
  exact ⟨⟨i,p,q,len,hp,hi,longest,bw,bn,eq,rwk,rc,alt⟩⟩

end StageZero

end


/-! ## Weights -/
section

/-!
Integer-weighted words. Each internal vertex contributes one factor, whether
or not that vertex occurs elsewhere in the word. A length-one word has
weight one. There is never a factor for a turn closing the root.

The weight itself does not encode nonbacktracking. The two turn lemmas below
verify precisely the restrictions for the two sides of an inserted return.
-/
namespace StageZero
variable {V : Type}

def wt (w : V → Nat) (x : Nat → V) : Nat → Nat
  | 0 => 1
  | 1 => 1
  | k+2 => wt w x (k+1) * w (x (k+1))

theorem wt_one (w : V → Nat) (x : Nat → V) : wt w x 1 = 1 := by
  rw [wt]

theorem wt_two (w : V → Nat) (x : Nat → V) : wt w x 2 = w (x 1) := by
  rw [wt, wt_one, Nat.one_mul]

theorem wt_succ (w : V → Nat) (x : Nat → V) {k : Nat} (hk : 0 < k) :
    wt w x (k+1) = wt w x k * w (x k) := by
  cases k with
  | zero => omega
  | succ => rw [wt]

theorem wt_congr (w : V → Nat) {x y : Nat → V} {k : Nat}
    (eq : ∀ r, r ≤ k → x r = y r) : wt w x k = wt w y k := by
  induction k with
  | zero => rw [wt, wt]
  | succ k ih =>
    by_cases hk : 0 < k
    · rw [wt_succ w x hk, wt_succ w y hk, eq k (by omega),
          ih (fun r hr => eq r (by omega))]
    · rw [show k = 0 by omega, wt_one, wt_one]

/-- The one turn linking two nonempty words. -/
theorem wt_concat (w : V → Nat) (x : Nat → V) {i p : Nat}
    (hi : 0 < i) (hp : 0 < p) :
    wt w x (i+p) = wt w x i * wt w (fun r => x (i+r)) p * w (x i) := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases h : 0 < p
    · rw [← Nat.add_assoc, wt_succ w x (by omega : 0 < i+p),
          ih h, wt_succ w _ h]
      ac_rfl
    · rw [show p = 0 by omega, wt_succ w x hi, wt_one, Nat.mul_one]

/-- Cutting a closed block from a word leaves one additional turn relative
to the two pieces. An internal cut splits the retained turn into two, even
if the shortened word is an out-and-back. At a boundary there is exactly
one linking turn and none at the closing root. -/
theorem wt_split (w : V → Nat) {x : Nat → V} {i p q : Nat}
    (hp : 0 < p) (hq : 0 < q) (hi : i ≤ q) (eq : x i = x (i+p)) :
    wt w x (p+q) =
      wt w (fun r => x (i+r)) p * wt w (trim x i p) q * w (x i) := by
  by_cases h : i = 0
  · subst i
    have htr : wt w (trim x 0 p) q = wt w (fun r => x (p+r)) q := by
      apply wt_congr
      intro r _
      rw [trim_right eq (Nat.zero_le r), Nat.add_comm]
    rw [wt_concat w x hp hq, htr]
    simp only [Nat.zero_add] at eq ⊢
    rw [eq]
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases hcut : i = q+1
    · subst i
      have htr : wt w (trim x (q+1) p) (q+1) = wt w x (q+1) :=
        wt_congr w (fun _ hr => trim_left hr)
      rw [htr, Nat.add_comm p, wt_concat w x hq hp, Nat.mul_comm (wt w x (q+1))]
    · have hq' : 0 < q := by omega
      rw [← Nat.add_assoc, wt_succ w x (by omega : 0 < p+q),
          ih hq' (by omega), wt_succ w (trim x i p) hq',
          trim_right eq (by omega : i ≤ q), Nat.add_comm q p]
      ac_rfl

variable {x : Nat → V} {i p q : Nat}

theorem turn_in (hp : 0 < p) (hi : 0 < i) (hiq : i ≤ q)
    (nb : NB x (p+q)) : trim x i p (i-1) ≠ x (i+1) := by
  have h := nb (i-1) (by omega)
  rw [show i-1+2 = i+1 by omega] at h
  rwa [trim_left (by omega : i-1 ≤ i)]

theorem turn_out (hp : 0 < p) (hi : i < q)
    (nb : NB x (p+q)) : x (i+(p-1)) ≠ trim x i p (i+1) := by
  have h := nb (i+(p-1)) (by omega)
  rw [show i+(p-1)+2 = i+1+p by omega] at h
  rwa [trim, if_neg (by omega : ¬i+1 ≤ i)]

theorem trim_first (hi : 0 < i) : trim x i p 1 = x 1 :=
  trim_left hi

theorem trim_last (hi : i < q) (eq : x i = x (i+p)) :
    trim x i p (q-1) = x (p+q-1) := by
  rw [trim_right eq (by omega : i ≤ q-1), show q-1+p = p+q-1 by omega]

theorem block_first (x : Nat → V) : x (0+1) = x 1 := rfl

theorem block_last (x : Nat → V) {p : Nat} (q : Nat) (hp : 0 < p) :
    x (q+(p-1)) = x (p+q-1) := by
  rw [show q+(p-1)=p+q-1 by omega]

end StageZero

end


/-! ## Return -/
section

namespace StageZero
variable {V : Type} [DecidableEq V] {E : V → V → Prop}

def entry (w : V → Nat) (k : Nat) (a b : V) (x : Nat → V) : Nat :=
  if x 1 = a ∧ x (k-1) = b then wt w x k else 0

def ret (C : Catalog E) (w : V → Nat) (v : V) (k : Nat) : mat V :=
  fun a b => sumN (C.words v k) (entry w k a b)

structure Frame (E : V → V → Prop) where
  nbr : V → List V
  nd : ∀ v, (nbr v).Nodup
  mem : ∀ v a, a ∈ nbr v ↔ E v a
  symm : ∀ {v a}, E v a → E a v
  ir : ∀ v, ¬ E v v
  w : V → Nat
  D : Nat
  pos : 0 < D
  scale : ∀ v, max 2 ((nbr v).length - 1) * w v = D
end StageZero

end


/-! ## Injections -/
section

/-!
Injections on actual finite catalogues. At a fixed cut the two canonical
pieces identify the whole word. In the exceptional case the block alone
suffices, as the two missing vertices are the prescribed root.
-/
namespace StageZero
variable {V : Type} {E : V → V → Prop} {x y : Nat → V} {v : V}
  {k t i p q : Nat}

theorem canon_agree (h : canon k x = canon k y) (r : Nat) (hr : r ≤ k) :
    x r = y r := by
  have e := congrFun h r
  rwa [canon_eval _ hr, canon_eval _ hr] at e

theorem cut_inj (C : Catalog E) (hx : x ∈ C.words v k) (hy : y ∈ C.words v k)
    (len : p+q=k) (hi : i ≤ q)
    (block : canon p (fun r => x (i+r)) = canon p (fun r => y (i+r)))
    (rest : canon q (trim x i p) = canon q (trim y i p)) : x = y := by
  subst k
  exact word_ext C hx hy (reconstruct hi (canon_agree block) (canon_agree rest))

theorem short_inj (C : Catalog E) (hx : x ∈ C.words v k) (hy : y ∈ C.words v k)
    (len : p+2=k)
    (block : canon p (fun r => x (1+r)) = canon p (fun r => y (1+r))) :
    x = y := by
  have a := ((C.mem _ _ _).mp hx).1.2.2
  have b := ((C.mem _ _ _).mp hy).1.2.2
  apply word_ext C hx hy
  intro r hr
  by_cases h0 : r = 0
  · subst r
    exact a.1.trans b.1.symm
  by_cases hk : r = k
  · subst r
    exact a.2.trans b.2.symm
  have h : x (1+(r-1)) = y (1+(r-1)) := canon_agree block (r-1) (by omega)
  rwa [show 1+(r-1) = r by omega] at h

theorem short_empty (C : Catalog E) (v : V) (ir : ∀ v, ¬ E v v)
    (g : High E t) (hk : 0 < k) (ht : k ≤ t) : C.words v k = [] := by
  cases h : C.words v k with
  | nil => rfl
  | cons x xs =>
    have mem : x ∈ C.words v k := by simp [h]
    obtain ⟨w, nb, a, b⟩ := ((C.mem _ _ _).mp mem).1
    have d := gap_of_girth ir g w nb 0 k hk (Nat.le_refl k) (a.trans b.symm)
    omega

end StageZero

end


/-! ## Charge -/
section

namespace StageZero
variable {X Y Z : Type}

theorem sn_one {xs : List X} {x : X} (hx : x ∈ xs) (f : X → Nat) :
    f x ≤ sumN xs f := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [sn_cons]
    rcases List.mem_cons.mp hx with h|h
    · rw [h]; omega
    · have := ih h; omega

theorem sn_single {xs : List X} (nd : xs.Nodup) (f : X → Nat) (r : Nat)
    (b : ∀ x, x ∈ xs → f x ≤ r)
    (u : ∀ x, x ∈ xs → f x ≠ 0 → ∀ y, y ∈ xs → f y ≠ 0 → x = y) :
    sumN xs f ≤ r := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [sn_cons]
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    by_cases h : f x = 0
    · rw [h,Nat.zero_add]
      exact ih ht (fun y hy => b y (by simp [hy]))
        (fun y hy fy z hz fz => u y (by simp [hy]) fy z (by simp [hz]) fz)
    have e : sumN xs f = sumN xs (fun _ => 0) := by
      apply sn_congr
      intro y hy
      exact Classical.byContradiction (fun h' => hn
        ((u y (by simp [hy]) h' x (by simp) h) ▸ hy))
    rw [e,sn_zero,Nat.add_zero]
    exact b x (by simp)

theorem sn_const (xs : List X) (c : Nat) : sumN xs (fun _ => c) = xs.length * c := by
  induction xs <;> simp_all [Nat.add_mul,Nat.add_comm]

/-- Nonzero source weights inject into a possibly dependent pair of lists. -/
theorem charge {xs : List X} (nd : xs.Nodup) (ys : List Y) (zs : Y → List Z)
    (f : X → Nat) (g : Y → Z → Nat) (a : X → Y) (b : X → Z)
    (ok : ∀ x, x ∈ xs → f x ≠ 0 → a x ∈ ys ∧ b x ∈ zs (a x) ∧ f x ≤ g (a x) (b x))
    (inj : ∀ x, x ∈ xs → ∀ y, y ∈ xs → a x = a y → b x = b y → x = y) :
    sumN xs f ≤ sumN ys (fun y => sumN (zs y) (g y)) := by
  classical
  let H := fun (x : X) (y : Y) (z : Z) => if a x = y ∧ b x = z then f x else 0
  calc
    _ ≤ sumN xs (fun x => sumN ys (fun y => sumN (zs y) (H x y))) := by
      apply sn_le
      intro x hx
      by_cases h : f x = 0
      · simp [h]
      obtain ⟨ha,hb,_⟩ := ok x hx h
      apply Nat.le_trans _ (sn_one ha _)
      apply Nat.le_trans _ (sn_one hb _)
      simp [H]
    _ ≤ _ := by
      rw [sn_swap xs ys]
      apply sn_le
      intro y _
      rw [sn_swap xs (zs y)]
      apply sn_le
      intro z _
      apply sn_single nd
      · intro x hx
        by_cases h : f x = 0
        · simp [H,h]
        unfold H
        split
        · next he =>
          rw [← he.1,← he.2]
          exact (ok x hx h).2.2
        · omega
      · intro x hx h x' hx' h'
        have h1 : a x = y ∧ b x = z := Classical.byContradiction fun hn => h (if_neg hn)
        have h2 : a x' = y ∧ b x' = z := Classical.byContradiction fun hn => h' (if_neg hn)
        exact inj x hx x' hx' (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)
end StageZero

end


/-! ## Select -/
section

namespace StageZero
variable {V : Type} {E : V → V → Prop} {k t i p q : Nat} {v : V} {x : Nat → V}

structure Window (E : V → V → Prop) (t k : Nat) : Prop where
  ir : ∀ v, ¬ E v v
  g : High E t
  ht : 2 ≤ t
  hk : 2*t < k
  absent : ¬ Cycle E k

noncomputable def route (W : Window E t k) (v : V) (x : Nat → V) : Nat × Nat := by
  classical
  exact if h : Valid E v k x then
    let c := pickCut W.ir W.g W.ht W.hk W.absent h
    (c.q,c.i)
  else (0,0)

def lengths (t k : Nat) := (List.range k).filter (fun q => decide (t < q ∧ t < k-q))

theorem len_mem : q ∈ lengths t k ↔ t < q ∧ t < k-q := by
  simp only [lengths, List.mem_filter,List.mem_range,decide_eq_true_eq]
  omega

theorem sn_select {X : Type} [DecidableEq X] {xs : List X} (nd : xs.Nodup) (a : X)
    (f : X → Nat) : sumN xs (fun x => if a = x then f x else 0) =
      if a ∈ xs then f a else 0 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hn,hy⟩ := List.nodup_cons.mp nd
    rw [sn_cons,ih hy]
    by_cases h : a = y
    · simp [h,hn]
    · simp [h]

theorem route_sum (W : Window E t k) (h : Valid E v k x) (c : Nat) :
    c = (if route W v x = (2,1) then c else 0) +
      sumN (lengths t k) (fun d => sumN (List.range (d+1))
        (fun j => if route W v x = (d,j) then c else 0)) := by
  let u := pickCut W.ir W.g W.ht W.hk W.absent h
  have er : route W v x = (u.q,u.i) := by simp only [route,dif_pos h]; rfl
  rw [er]
  have hs : ∀ d, sumN (List.range (d+1))
        (fun j => if (u.q,u.i) = (d,j) then c else 0) =
        if u.q = d then c else 0 := by
    intro d
    by_cases e : u.q = d
    · subst d
      have hm : u.i ∈ List.range (u.q+1) := List.mem_range.mpr (Nat.lt_succ_of_le u.hi)
      simpa [hm] using (sn_select (xs := List.range (u.q+1)) List.nodup_range u.i (fun _ => c))
    · simp [e]
  conv =>
    rhs
    arg 2
    arg 2
    ext d
    rw [hs]
  have nd : (lengths t k).Nodup := List.Pairwise.filter _ List.nodup_range
  rw [sn_select nd u.q (fun _ => c)]
  simp only [len_mem]
  have ht := W.ht
  have hp := u.hp
  have len := u.len
  rcases u.alt with h2|hl
  · simp [h2.1,h2.2,show ¬t<2 by omega]
  · have := hl.1
    simp [show u.q ≠ 2 by omega,hl.1,show t < k-u.q by omega]

variable [DecidableEq V]

noncomputable def portion (W : Window E t k) (w : V → Nat) (v : V)
    (q i : Nat) (a b : V) (x : Nat → V) :=
  if route W v x = (q,i) then entry w k a b x else 0

noncomputable def part (W : Window E t k) (C : Catalog E) (w : V → Nat)
    (v : V) (q i : Nat) : mat V :=
  fun a b => sumN (C.words v k) (portion W w v q i a b)

theorem partition (W : Window E t k) (C : Catalog E) (w : V → Nat) (v a b : V) :
    ret C w v k a b = part W C w v 2 1 a b +
      sumN (lengths t k) (fun q => sumN (List.range (q+1)) (fun i => part W C w v q i a b)) := by
  unfold ret part
  conv =>
    rhs
    arg 2
    arg 2
    ext q
    rw [sn_swap (List.range (q+1)) (C.words v k)]
  rw [sn_swap (lengths t k) (C.words v k), ← sn_add]
  apply sn_congr
  intro y hy
  exact route_sum W ((C.mem _ _ _).mp hy).1 _

structure Facts (E : V → V → Prop) (w : V → Nat) (t i p q : Nat) (v a b : V)
    (x : Nat → V) (cost : Nat) : Prop where
  val : Valid E v (p+q) x
  first : x 1 = a
  last : x (p+q-1) = b
  eq : x i = x (i+p)
  block : Valid E (x i) p (fun r => x (i+r))
  rest : t < q → Valid E v q (trim x i p)
  weight : cost = wt w (fun r => x (i+r)) p * wt w (trim x i p) q * w (x i)

theorem facts {W : Window E t (p+q)} {w : V → Nat} {a b : V} (C : Catalog E)
    (hx : x ∈ C.words v (p+q)) (h : portion W w v q i a b x ≠ 0) :
    Facts E w t i p q v a b x (portion W w v q i a b x) := by
  have H := ((C.mem _ _ _).mp hx).1
  have rt : route W v x = (q,i) := Classical.byContradiction (fun hn => h (if_neg hn))
  have ab : x 1 = a ∧ x (p+q-1) = b := by
    rw [portion,if_pos rt,entry] at h
    exact Classical.byContradiction (fun hn => h (if_neg hn))
  unfold portion
  rw [if_pos rt,entry,if_pos ab]
  simp only [route,dif_pos H] at rt
  generalize pickCut W.ir W.g W.ht W.hk W.absent H = u at rt
  obtain ⟨j,d,e,len,hp,hi,_,bw,bn,eq,rwk,rc,alt⟩ := u
  simp only [Prod.mk.injEq] at rt
  obtain ⟨rfl,rfl⟩ := rt
  have dp : d=p := by omega
  subst d
  refine ⟨H,ab.1,ab.2,eq,⟨bw,bn,rfl,eq.symm⟩,?_,?_⟩
  · intro hq
    have ht := W.ht
    have fst : trim x j p 0 = v := (trim_left (Nat.zero_le _)).trans H.2.2.1
    exact ⟨rwk,(alt.resolve_left (by omega)).2,fst,rc.symm.trans fst⟩
  · exact wt_split w (by omega) (by omega) hi eq

omit [DecidableEq V] in
theorem wt_can (w : V → Nat) (x : Nat → V) (p : Nat) :
    wt w (canon p x) p = wt w x p := wt_congr w (fun _ h => canon_eval x h)
end StageZero

end


/-! ## Norm -/
section

/-!
Rational Euclidean upper certificates for nonnegative integer matrices.
All arguments work directly with squared lengths and natural-number
test vectors. Lists may have repetitions unless Nodup is explicit.
-/

namespace StageZero
variable {V W : Type}
variable {xs : List V} {A B : mat V} {L R K T : Nat}

namespace EuclidNat

theorem young (x y : Nat) : 2*(x*y) ≤ x*x + y*y := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm,
      Nat.mul_two, Nat.two_mul]
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm,
      Nat.mul_two, Nat.two_mul]
    omega

theorem root {x y : Nat} (h : x*x ≤ y*y) : x ≤ y :=
  Nat.le_of_not_lt fun e => Nat.not_lt_of_ge h (Nat.mul_lt_mul_of_lt_of_lt e e)

theorem product (xs : List V) (f g : V → Nat) :
    sumN xs f * sumN xs g = sumN xs (fun i => sumN xs (fun j => f i * g j)) := by
  simp only [mul_sn, sn_mul]

theorem cauchy (xs : List V) (u v : V → Nat) :
    sumN xs (fun i => u i * v i) * sumN xs (fun i => u i * v i) ≤ energy xs u * energy xs v := by
  let f := fun i => u i * v i
  let a := fun i => u i * u i
  let b := fun i => v i * v i
  apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
  calc
    2 * (sumN xs f * sumN xs f) =
        sumN xs (fun i => sumN xs (fun j => 2 * (f i * f j))) := by
          simp only [mul_sn, sn_mul]
    _ ≤ sumN xs (fun i => sumN xs (fun j => a i * b j + b i * a j)) := by
          apply sn_le
          intro i _
          apply sn_le
          intro j _
          dsimp [a,b,f]
          have h := young (u i * v j) (v i * u j)
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at h ⊢
          exact h
    _ = 2 * (energy xs u * energy xs v) := by
          simp only [sn_add, mul_sn, sn_mul, energy, Nat.two_mul]
          unfold a b
          rw [Nat.mul_comm (sumN xs (fun i => v i * v i))]


theorem energy_add (xs : List V) (u v : V → Nat) :
    energy xs (fun i => u i + v i) =
      energy xs u + energy xs v + 2 * sumN xs (fun i => u i * v i) := by
  unfold energy
  rw [← mul_sn, ← sn_add, ← sn_add]
  apply sn_congr
  intro i _
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm, Nat.mul_two, Nat.two_mul]
  omega

/-- The cross term in the triangle inequality, without dividing by either bound. -/
theorem cross {u v : V → Nat} {e : Nat}
    (hu : L*L*energy xs u ≤ R*R*e) (hv : L*L*energy xs v ≤ T*T*e) :
    L*L*sumN xs (fun i => u i * v i) ≤ R*T*e := by
  apply root
  let z := sumN xs (fun i => u i * v i)
  calc
    L * L * z * (L * L * z) = L * L * (L * L) * (z * z) := by ac_rfl
    _ ≤ L * L * (L * L) * (energy xs u * energy xs v) := Nat.mul_le_mul_left _ (cauchy xs u v)
    _ = L*L*energy xs u * (L*L*energy xs v) := by ac_rfl
    _ ≤ R*R*e * (T*T*e) := Nat.mul_le_mul hu hv
    _ = R*T*e * (R*T*e) := by ac_rfl

theorem triangle {u v : V → Nat} {e : Nat}
    (hu : L*L*energy xs u ≤ R*R*e) (hv : L*L*energy xs v ≤ T*T*e) :
    L*L*energy xs (fun i => u i + v i) ≤ (R+T)*(R+T)*e := by
  rw [energy_add, Nat.mul_add, Nat.mul_add]
  calc
    _ ≤ R*R*e + T*T*e + 2*(R*T*e) := by
      rw [Nat.mul_left_comm (L * L) 2]
      exact Nat.add_le_add (Nat.add_le_add hu hv) (Nat.mul_le_mul_left _ (cross hu hv))
    _ = _ := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm,
        Nat.mul_two, Nat.two_mul]
      omega

theorem energy_mono {u v : V → Nat} (h : ∀ i, i ∈ xs → u i ≤ v i) :
    energy xs u ≤ energy xs v :=
  sn_le fun i hi => Nat.mul_le_mul (h i hi) (h i hi)

theorem energy_scale (xs : List V) (v : V → Nat) (c : Nat) :
    energy xs (fun i => c * v i) = c*c*energy xs v := by
  unfold energy
  rw [← mul_sn]
  apply sn_congr
  intro i _
  dsimp only
  ac_rfl

theorem act_scale (xs : List V) (A : mat V) (v : V → Nat) (c : Nat) :
    act xs (fun i j => c * A i j) v = fun i => c * act xs A v i := by
  funext i
  simp only [act, Nat.mul_assoc, mul_sn]

theorem act_comp (xs : List V) (A B : mat V) (v : V → Nat) :
    act xs (fun i j => sumN xs (fun m => A i m * B m j)) v = act xs A (act xs B v) := by
  funext i
  unfold act
  simp only [← sn_mul, ← mul_sn, Nat.mul_assoc]
  exact sn_swap xs xs (fun j m => A i m * (B m j * v j))

theorem act_add (xs : List V) (A B : mat V) (v : V → Nat) :
    act xs (fun i j => A i j + B i j) v = fun i => act xs A v i + act xs B v i := by
  funext i
  simp only [act, Nat.add_mul, sn_add]

theorem diag_act [DecidableEq V] (d : V → Nat) (v : V → Nat) (nd : xs.Nodup)
    (i : V) (hi : i ∈ xs) :
    act xs (fun i j => if i = j then d i else 0) v i = d i * v i := by
  simp only [act]
  induction xs with
  | nil => simp at hi
  | cons a xs ih =>
    obtain ⟨ha,hx⟩ := List.nodup_cons.mp nd
    rw [sn_cons]
    by_cases e : i = a
    · subst a
      rw [if_pos rfl]
      have h : sumN xs (fun j => (if i = j then d i else 0) * v j) = sumN xs (fun _ => 0) := by
        apply sn_congr
        intro j hj
        rw [if_neg (show i ≠ j from fun h => ha (h.symm ▸ hj)), Nat.zero_mul]
      rw [h, sn_zero, Nat.add_zero]
    · rw [if_neg e, Nat.zero_mul, Nat.zero_add]
      exact ih hx ((List.mem_cons.mp hi).resolve_left e)

end EuclidNat
open EuclidNat

theorem Bound.of_le (h : ∀ i, i ∈ xs → ∀ j, j ∈ xs → A i j ≤ B i j)
    (b : Bound xs B L R) : Bound xs A L R := by
  intro v
  apply Nat.le_trans _ (b v)
  apply Nat.mul_le_mul_left
  apply energy_mono
  intro i hi
  exact sn_le fun j hj => Nat.mul_le_mul_right _ (h i hi j hj)

theorem Bound.comp (a : Bound xs A L R) (b : Bound xs B K T) :
    Bound xs (fun i j => sumN xs (fun m => A i m * B m j)) (L*K) (R*T) := by
  intro v
  rw [act_comp]
  calc
    _ = K*K * (L*L*energy xs (act xs A (act xs B v))) := by ac_rfl
    _ ≤ K*K * (R*R*energy xs (act xs B v)) := Nat.mul_le_mul_left _ (a _)
    _ = R*R * (K*K*energy xs (act xs B v)) := by ac_rfl
    _ ≤ R*R * (T*T*energy xs v) := Nat.mul_le_mul_left _ (b _)
    _ = _ := by ac_rfl

theorem Bound.add (a : Bound xs A L R) (b : Bound xs B L T) :
    Bound xs (fun i j => A i j + B i j) L (R+T) := by
  intro v
  rw [act_add]
  exact triangle (a v) (b v)

theorem Bound.diag [DecidableEq V] {d : V → Nat}
    (nd : xs.Nodup) (h : ∀ i, i ∈ xs → L * d i ≤ R) :
    Bound xs (fun i j => if i = j then d i else 0) L R := by
  intro v
  unfold energy
  rw [← mul_sn, ← mul_sn]
  apply sn_le
  intro i hi
  dsimp only
  rw [diag_act d v nd i hi]
  calc
    _ = L*d i * (L*d i) * (v i * v i) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (h i hi) (h i hi))

theorem Bound.sum (ys : List W) (A : W → mat V) (r : W → Nat)
    (h : ∀ y, y ∈ ys → Bound xs (A y) L (r y)) :
    Bound xs (fun i j => sumN ys (fun y => A y i j)) L (sumN ys r) := by
  induction ys with
  | nil =>
    intro v
    simp [energy, act]
  | cons y ys ih =>
    simp only [sn_cons]
    exact (h y List.mem_cons_self).add (ih fun z hz => h z (List.mem_cons_of_mem y hz))

theorem Bound.scale (a : Bound xs A L R) (c : Nat) :
    Bound xs (fun i j => c * A i j) L (c*R) := by
  intro v
  rw [act_scale, energy_scale]
  calc
    _ = c*c * (L*L*energy xs (act xs A v)) := by ac_rfl
    _ ≤ c*c * (R*R*energy xs v) := Nat.mul_le_mul_left _ (a v)
    _ = _ := by ac_rfl

theorem Bound.rescale (a : Bound xs A L R) (c : Nat) : Bound xs A (c*L) (c*R) := by
  intro v
  calc
    _ = c*c * (L*L*energy xs (act xs A v)) := by ac_rfl
    _ ≤ c*c * (R*R*energy xs v) := Nat.mul_le_mul_left _ (a v)
    _ = _ := by ac_rfl

theorem Bound.bilin (a : Bound xs A L R) (u v : V → Nat) :
    2*L*sumN xs (fun i => u i * act xs A v i) ≤ R*(energy xs u+energy xs v) := by
  let z := sumN xs (fun i => u i * act xs A v i)
  let e := energy xs u
  let f := energy xs v
  have y : 2 * (2 * (e * f)) ≤ (e+f)*(e+f) := by
    have h := young e f
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm f e]
    omega
  apply root
  calc
    2*L*z * (2*L*z) = 2*2 * (L*L * (z*z)) := by ac_rfl
    _ ≤ 2*2 * (L*L * (e*energy xs (act xs A v))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (cauchy _ _ _))
    _ = 2*2*e * (L*L * energy xs (act xs A v)) := by ac_rfl
    _ ≤ 2*2*e * (R*R * f) := Nat.mul_le_mul_left _ (a v)
    _ = R*R * (2 * (2 * (e*f))) := by ac_rfl
    _ ≤ R*R * ((e+f)*(e+f)) := Nat.mul_le_mul_left _ y
    _ = R*(e+f) * (R*(e+f)) := by ac_rfl

end StageZero

end


/-! ## Turn -/
section

/-!
For a block with outgoing neighbours xs, turn w is the off-diagonal turn
matrix in integer units. There is no turn at a word's root. The two factors
in the filling estimate are the turns at the two ends of an inserted word.
-/
namespace StageZero
variable {V : Type} {xs : List V} {A : mat V} {w D L R : Nat} {e f : V}

private theorem t_young (x y : Nat) : x*y + y*x ≤ x*x + y*y := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add, Nat.add_mul]
    omega

private theorem t_weighted (a b x y : Nat) :
    a*x * (b*y) + b*y * (a*x) ≤ a*(x*x)*b + a*(b*(y*y)) := by
  have h := Nat.mul_le_mul_left (a*b) (t_young x y)
  rw [Nat.mul_add, Nat.mul_add] at h
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

theorem weighted_square (xs : List V) (a v : V → Nat) :
    sumN xs (fun i => a i * v i) * sumN xs (fun i => a i * v i) ≤
    sumN xs a * sumN xs (fun i => a i * (v i * v i)) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have cross := sn_le (xs := xs) (fun j _ => t_weighted (a i) (a j) (v i) (v j))
    rw [sn_add, sn_add, sn_mul, mul_sn, mul_sn, mul_sn] at cross
    have h : a i * v i * (a i * v i) = a i * (a i * (v i * v i)) := by
      ac_rfl
    simp only [sn_cons, Nat.add_mul, Nat.mul_add]
    rw [Nat.mul_comm (sumN xs a) (a i * (v i * v i))]
    omega

/-- A nonnegative matrix with row and column sums at most D acts on
    Euclidean vectors with upper bound D. All inequalities are squared. -/
theorem row_col_bound
    (row : ∀ i, i ∈ xs → sumN xs (A i) ≤ D)
    (col : ∀ j, j ∈ xs → sumN xs (fun i => A i j) ≤ D) :
    Bound xs A 1 D := by
  intro v
  simp only [Nat.one_mul, energy, act]
  calc
    _ ≤ sumN xs (fun i => D * sumN xs (fun j => A i j * (v j * v j))) := by
      apply sn_le
      intro i hi
      exact Nat.le_trans (weighted_square xs (A i) v)
        (Nat.mul_le_mul_right _ (row i hi))
    _ = D * sumN xs (fun j => sumN xs (fun i => A i j) * (v j * v j)) := by
      rw [mul_sn, sn_swap xs xs (fun i j => A i j * (v j * v j))]
      simp only [sn_mul]
    _ ≤ D * sumN xs (fun j => D * (v j * v j)) := by
      exact Nat.mul_le_mul_left _ (sn_le (fun j hj => Nat.mul_le_mul_right _ (col j hj)))
    _ = _ := by rw [mul_sn, Nat.mul_assoc]

variable [DecidableEq V]

def turn (w : Nat) (i j : V) := if i = j then 0 else w

theorem turn_symm (w : Nat) (i j : V) : turn w i j = turn w j i := by
  simp only [turn, eq_comm]

private theorem t_absent (w : Nat) (h : e ∉ xs) :
    sumN xs (turn w e) = xs.length * w := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.mem_cons, not_or] at h
    rw [sn_cons, ih h.2, List.length_cons, Nat.succ_mul, Nat.add_comm]
    simp [turn, h.1]

theorem turn_sum (w : Nat) (nd : xs.Nodup) (he : e ∈ xs) :
    sumN xs (turn w e) = (xs.length-1)*w := by
  induction xs with
  | nil => simp at he
  | cons i xs ih =>
    obtain ⟨hn, nt⟩ := List.nodup_cons.mp nd
    rw [sn_cons, List.length_cons, Nat.add_sub_cancel]
    rcases List.mem_cons.mp he with h | h
    · subst i
      rw [t_absent w hn]
      simp [turn]
    · have ne : e ≠ i := fun eq => hn (eq ▸ h)
      have len := List.length_pos_of_mem h
      have eq : (xs.length-1) * w + w = xs.length * w := by
        rw [← Nat.succ_mul, show (xs.length - 1).succ = xs.length by omega]
      rw [ih nt h, Nat.add_comm]
      simp only [turn, if_neg ne]
      exact eq

theorem turn_energy (w : Nat) (nd : xs.Nodup) (he : e ∈ xs) :
    energy xs (turn w e) = (xs.length-1)*w*w := by
  unfold energy
  calc
    _ = sumN xs (fun i => turn w e i * w) := by
      apply sn_congr
      intro i _
      by_cases h : e = i <;> simp [turn, h]
    _ = _ := by rw [sn_mul, turn_sum w nd he]

theorem turn_bound (nd : xs.Nodup) (hd : (xs.length-1)*w ≤ D) :
    Bound xs (turn w) 1 D := by
  apply row_col_bound
  · intro i hi
    rw [turn_sum w nd hi]
    exact hd
  · intro j hj
    rw [sn_congr (g := turn w j) (fun i _ => turn_symm w i j), turn_sum w nd hj]
    exact hd

/-- Sharp two-turn estimate. For w = D/q, dividing the two turns by
    D each yields the factor (d-1)/q². Even e=f is permitted. -/
theorem filling_sharp (a : Bound xs A L R)
    (nd : xs.Nodup) (he : e ∈ xs) (hf : f ∈ xs) :
    L * sumN xs (fun i => sumN xs (fun j => turn w e i * A i j * turn w j f))
      ≤ R*((xs.length-1)*w)*w := by
  have h := a.bilin (turn w e) (turn w f)
  rw [turn_energy w nd he, turn_energy w nd hf, Nat.mul_add, ← Nat.mul_assoc R,
      Nat.mul_assoc 2] at h
  have eq : sumN xs (fun i => sumN xs (fun j => turn w e i * A i j * turn w j f))
      = sumN xs (fun i => turn w e i * act xs A (turn w f) i) := by
    apply sn_congr
    intro i _
    rw [act, ← mul_sn]
    apply sn_congr
    intro j _
    rw [Nat.mul_assoc, turn_symm w j f]
  rw [eq]
  omega

/-- Restores one joining weight after scaling. The separate assumption
    2*w ≤ D gives the exceptional diagonal charge with no closing turn. -/
theorem filling
    (a : Bound xs A L R)
    (nd : xs.Nodup) (hd : (xs.length-1)*w ≤ D)
    (he : e ∈ xs) (hf : f ∈ xs) :
    L * sumN xs (fun i => sumN xs (fun j => turn w e i * A i j * turn w j f))
      ≤ R*D*w :=
  Nat.le_trans (filling_sharp (w := w) a nd he hf)
    (Nat.mul_le_mul_right w (Nat.mul_le_mul_left R hd))

end StageZero

end


/-! ## End -/
section

/-!
Regroup all valid words by their root indices. No nonbacktracking test
couples the last and first neighbours of a single return. A boundary splice
uses just one turn between two returns. The internal sum uses both turns.
-/
namespace StageZero
variable {V : Type}

def mult (xs : List V) (A B : mat V) : mat V :=
  fun i j => sumN xs (fun m => A i m * B m j)

private theorem support_one {xs : List V} {z : V} (nd : xs.Nodup) (mem : z ∈ xs)
    (f : V → Nat) (vanish : ∀ i, i ≠ z → f i = 0) : sumN xs f = f z := by
  induction xs with
  | nil => simp at mem
  | cons i xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    rw [sn_cons]
    rcases List.mem_cons.mp mem with h|h
    · subst i
      have hz : sumN xs f = 0 := by
        rw [sn_congr (g := fun _ => 0)
          (fun j hj => vanish j (fun e => hn (e ▸ hj))), sn_zero]
      rw [hz, Nat.add_zero]
    · have ne : i ≠ z := fun e => hn (e ▸ h)
      rw [vanish i ne, Nat.zero_add, ih ht h]

variable [DecidableEq V] {E : V → V → Prop} (F : Frame E) (C : Catalog E)
  (v a b : V) {p q : Nat}

omit [DecidableEq V] in
theorem end_mem (hp : 0 < p) {x : Nat → V} (h : x ∈ C.words v p) :
    x 1 ∈ F.nbr v ∧ x (p-1) ∈ F.nbr v := by
  obtain ⟨⟨walk, _, start, finish⟩, _⟩ := (C.mem v p x).mp h
  constructor
  · apply (F.mem v _).mpr
    rw [← start]
    exact walk 0 hp
  · apply (F.mem v _).mpr
    apply F.symm
    have e := walk (p-1) (by omega)
    rwa [show p-1+1=p by omega, finish] at e

theorem ret_row (hp : 0 < p) (f : V → Nat) :
    sumN (F.nbr v) (fun j => ret C F.w v p a j * f j) =
    sumN (C.words v p) (fun x =>
      if x 1 = a then wt F.w x p * f (x (p-1)) else 0) := by
  simp only [ret, ← sn_mul]
  rw [sn_swap (F.nbr v) (C.words v p)
    (fun j x => entry F.w p a j x * f j)]
  apply sn_congr
  intro x hx
  rw [support_one (F.nd v) (end_mem F C v hp hx).2]
  · by_cases e : x 1 = a <;> simp [entry, e]
  · intro j hj
    simp [entry, Ne.symm hj]

theorem ret_col (hp : 0 < p) (f : V → Nat) :
    sumN (F.nbr v) (fun i => f i * ret C F.w v p i b) =
    sumN (C.words v p) (fun x =>
      if x (p-1) = b then f (x 1) * wt F.w x p else 0) := by
  simp only [ret, ← mul_sn]
  rw [sn_swap (F.nbr v) (C.words v p)
    (fun i x => f i * entry F.w p i b x)]
  apply sn_congr
  intro x hx
  rw [support_one (F.nd v) (end_mem F C v hp hx).1]
  · by_cases e : x (p-1) = b <;> simp [entry, e]
  · intro i hi
    simp [entry, Ne.symm hi]

theorem ends (hp : 0 < p) (hq : 0 < q) :
    sumN (C.words v p) (fun x => sumN (C.words v q) (fun y =>
      if x 1 = a ∧ x (p-1) ≠ y 1 ∧ y (q-1) = b
      then wt F.w x p * wt F.w y q * F.w v else 0)) =
    mult (F.nbr v) (mult (F.nbr v) (ret C F.w v p) (turn (F.w v)))
      (ret C F.w v q) a b := by
  let g := fun (x : Nat → V) (i : V) =>
    if x 1 = a then wt F.w x p * turn (F.w v) (x (p-1)) i else 0
  symm
  calc
    _ = sumN (F.nbr v) (fun i =>
          sumN (C.words v p) (fun x => g x i * ret C F.w v q i b)) := by
        unfold mult
        apply sn_congr
        intro i _
        rw [sn_mul, ret_row F C v a hp (fun j => turn (F.w v) j i)]
    _ = sumN (C.words v p) (fun x =>
          sumN (F.nbr v) (fun i => g x i * ret C F.w v q i b)) :=
        sn_swap _ _ (fun i x => g x i * ret C F.w v q i b)
    _ = _ := by
        apply sn_congr
        intro x _
        rw [ret_col F C v b hq (g x)]
        apply sn_congr
        intro y _
        by_cases ha : x 1 = a <;> by_cases he : x (p-1) = y 1 <;>
          by_cases hb : y (q-1) = b <;>
          simp [g, turn, ha, he, hb, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem middle (hp : 0 < p) :
    sumN (C.words v p) (fun x =>
      if a ≠ x 1 ∧ x (p-1) ≠ b then wt F.w x p * F.w v * F.w v else 0) =
    sumN (F.nbr v) (fun i => sumN (F.nbr v) (fun j =>
      turn (F.w v) a i * ret C F.w v p i j * turn (F.w v) j b)) := by
  let g := fun (i : V) (x : Nat → V) =>
    turn (F.w v) a i *
      (if x 1 = i then wt F.w x p * turn (F.w v) (x (p-1)) b else 0)
  symm
  calc
    _ = sumN (F.nbr v) (fun i => sumN (C.words v p) (g i)) := by
        apply sn_congr
        intro i _
        simp only [g, Nat.mul_assoc, mul_sn]
        rw [ret_row F C v i hp (fun j => turn (F.w v) j b)]
    _ = sumN (C.words v p) (fun x => sumN (F.nbr v) (fun i => g i x)) :=
        sn_swap _ _ g
    _ = _ := by
        apply sn_congr
        intro x hx
        rw [support_one (F.nd v) (end_mem F C v hp hx).1]
        · by_cases ha : a = x 1 <;> by_cases hb : x (p-1) = b <;>
            simp [g, turn, ha, hb, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        · intro i hi
          simp [g, Ne.symm hi]

end StageZero

end


/-! ## Frame -/
section

/-!
A covering list may repeat vertices. Deduplicate before taking degrees.
Choose a common denominator as the product of the local denominators.
-/
namespace StageZero.Frame
variable {V : Type} {E : V → V → Prop}

private theorem uniqueList (xs : List V) :
    ∃ ys : List V, ys.Nodup ∧ ∀ a, a ∈ ys ↔ a ∈ xs := by
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons i xs ih =>
    obtain ⟨ys, nd, hm⟩ := ih
    by_cases hi : i ∈ ys
    · refine ⟨ys, nd, fun a => ?_⟩
      rw [List.mem_cons, ← hm]
      exact ⟨Or.inr, fun h => h.elim (fun e => e.symm ▸ hi) id⟩
    · refine ⟨i::ys, List.nodup_cons.mpr ⟨hi,nd⟩, fun a => ?_⟩
      rw [List.mem_cons, List.mem_cons, hm]

private def denom (q : V → Nat) : List V → Nat
  | [] => 1
  | i::xs => q i * denom q xs

private theorem denom_pos (q : V → Nat) (hq : ∀ i, 0 < q i) (xs : List V) :
    0 < denom q xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons i _ ih => exact Nat.mul_pos (hq i) ih

private theorem divides_denom (q : V → Nat) {xs : List V} {v : V} (hv : v ∈ xs) :
    q v ∣ denom q xs := by
  induction xs with
  | nil => simp at hv
  | cons i xs ih =>
    rw [denom]
    rcases List.mem_cons.mp hv with h | h
    · subst i
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)

/-- A frame needs only a finite cover, symmetric adjacency and no loops.
    In particular the weight assumptions impose no extra graph hypotheses. -/
noncomputable def ofList (xs : List V) (full : ∀ v, v ∈ xs)
    (symm : ∀ {v a}, E v a → E a v) (ir : ∀ v, ¬ E v v) : Frame E := by
  classical
  let ys := Classical.choose (uniqueList xs)
  have nd : ys.Nodup := (Classical.choose_spec (uniqueList xs)).1
  have all : ∀ v, v ∈ ys :=
    fun v => ((Classical.choose_spec (uniqueList xs)).2 v).mpr (full v)
  let nbr := fun v => ys.filter (fun a => decide (E v a))
  let q := fun v => max 2 ((nbr v).length-1)
  let D := denom q ys
  exact {
    nbr := nbr
    nd := fun _ => List.Nodup.sublist List.filter_sublist nd
    mem := by
      intro v a
      simp [nbr, all a]
    symm := symm
    ir := ir
    w := fun v => D / q v
    D := D
    pos := denom_pos q (fun i => Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left 2 _)) ys
    scale := fun v => Nat.mul_div_cancel' (divides_denom q (all v)) }

theorem two_le (F : Frame E) (v : V) : 2 * F.w v ≤ F.D :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)) (Nat.le_of_eq (F.scale v))

theorem degree_le (F : Frame E) (v : V) : ((F.nbr v).length-1) * F.w v ≤ F.D :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)) (Nat.le_of_eq (F.scale v))

theorem weight_pos (F : Frame E) (v : V) : 0 < F.w v := by
  have h := F.pos
  rw [← F.scale v] at h
  apply Nat.pos_of_ne_zero
  intro hz
  rw [hz, Nat.mul_zero] at h
  exact Nat.lt_irrefl _ h

end StageZero.Frame

end


/-! ## Boundary -/
section

namespace StageZero
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {p q t i : Nat}
    (F : Frame E) (C : Catalog E) (v a b : V)

def link (p q : Nat) : mat V :=
  mult (F.nbr v) (mult (F.nbr v) (ret C F.w v p) (turn (F.w v))) (ret C F.w v q)

theorem left_charge (W : Window E t (p+q)) (hp : 0 < p) (hq : t < q) :
    part W C F.w v q 0 a b ≤ link F C v p q a b := by
  unfold link part
  rw [← ends F C v a b hp (show 0 < q by omega)]
  apply charge (C.nd v (p+q)) (C.words v p) (fun _ => C.words v q) _ _
    (fun x => canon p (fun r => x (0+r))) (fun x => canon q (trim x 0 p))
  · intro x hx h
    have z := facts C hx h
    have e := z.val.2.2.1
    have m := canon_mem C z.block
    rw [e] at m
    refine ⟨m,canon_mem C (z.rest hq),?_⟩
    rw [canon_eval _ (show 1 ≤ p by omega),canon_eval _ (show p-1 ≤ p by omega),
        canon_eval _ (show 1 ≤ q by omega), canon_eval _ (show q-1 ≤ q by omega),
        if_pos ⟨z.first,turn_out hp (by omega : 0 < q) z.val.2.1,
          (trim_last (by omega : 0 < q) z.eq).trans z.last⟩,wt_can,wt_can,z.weight,e]
    exact Nat.le_refl _
  · intro x hx y hy h1 h2
    exact cut_inj C hx hy rfl (Nat.zero_le q) h1 h2

theorem right_charge (W : Window E t (p+q)) (hp : 0 < p) (hq : t < q) :
    part W C F.w v q q a b ≤ link F C v q p a b := by
  unfold link part
  rw [← ends F C v a b (show 0 < q by omega) hp]
  apply charge (C.nd v (p+q)) (C.words v q) (fun _ => C.words v p) _ _
    (fun x => canon q (trim x q p)) (fun x => canon p (fun r => x (q+r)))
  · intro x hx h
    have z := facts C hx h
    have e : x q = v := z.eq.trans (by rw [Nat.add_comm];exact z.val.2.2.2)
    have m := canon_mem C z.block
    rw [e] at m
    refine ⟨canon_mem C (z.rest hq),m,?_⟩
    rw [canon_eval _ (show 1 ≤ q by omega),canon_eval _ (show q-1 ≤ q by omega),
        canon_eval _ (show 1 ≤ p by omega), canon_eval _ (show p-1 ≤ p by omega),
        if_pos ⟨(trim_first (by omega : 0 < q)).trans z.first,
          turn_in hp (by omega : 0 < q) (Nat.le_refl q) z.val.2.1,
          (block_last x q hp).trans z.last⟩,wt_can,wt_can,z.weight,e,Nat.mul_comm (wt _ _ p)]
    exact Nat.le_refl _
  · intro x hx y hy h1 h2
    exact cut_inj C hx hy rfl (Nat.le_refl q) h2 h1

theorem link_bound {L R T : Nat} (hp : Bound (F.nbr v) (ret C F.w v p) L R)
    (hq : Bound (F.nbr v) (ret C F.w v q) L T) :
    Bound (F.nbr v) (link F C v p q) (L*L) (R*F.D*T) := by
  have h := (hp.comp (turn_bound (F.nd v) (F.degree_le v))).comp hq
  rw [Nat.mul_one] at h
  exact h

end StageZero

end


/-! ## Interior -/
section

namespace StageZero
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {p q t i L R : Nat}
    (F : Frame E) (C : Catalog E) (v a b : V)

def insertCost (p : Nat) (x : Nat → V) :=
  if a ≠ x 1 ∧ x (p-1) ≠ b then wt F.w x p * F.w v else 0

theorem insert_bound (hp : 0 < p) (h : Bound (F.nbr v) (ret C F.w v p) L R)
    (ha : a ∈ F.nbr v) (hb : b ∈ F.nbr v) :
    L * sumN (C.words v p) (insertCost F v a b p) ≤ R*F.D := by
  apply Nat.le_of_mul_le_mul_right _ (F.weight_pos v)
  rw [Nat.mul_assoc,← sn_mul]
  have u := filling h (F.nd v) (F.degree_le v) ha hb
  rw [← middle F C v a b hp] at u
  apply Nat.le_trans _ u
  apply Nat.mul_le_mul_left
  apply sn_le
  intro x _
  unfold insertCost
  split <;> simp

def joinCost (p q i : Nat) (y x : Nat → V) :=
  entry F.w q a b y * insertCost F (y i) (y (i-1)) (y (i+1)) p x

theorem inner_charge (W : Window E t (p+q)) (hp : 0 < p) (hq : t < q)
    (hi : 0 < i) (hj : i < q) :
    part W C F.w v q i a b ≤ sumN (C.words v q) (fun y =>
      sumN (C.words (y i) p) (joinCost F a b p q i y)) := by
  unfold part
  apply charge (C.nd v (p+q)) (C.words v q) (fun y => C.words (y i) p) _ _
    (fun x => canon q (trim x i p)) (fun x => canon p (fun r => x (i+r)))
  · intro x hx h
    have z := facts C hx h
    refine ⟨canon_mem C (z.rest hq),?_,?_⟩
    · rw [canon_eval _ (show i ≤ q by omega),trim_left (Nat.le_refl i)]
      exact canon_mem C z.block
    unfold joinCost entry insertCost
    rw [canon_eval _ (show 1 ≤ q by omega),canon_eval _ (show q-1 ≤ q by omega),
      if_pos ⟨(trim_first hi).trans z.first,(trim_last hj z.eq).trans z.last⟩,
      canon_eval _ (show i-1 ≤ q by omega),canon_eval _ (show i+1 ≤ q by omega),
      canon_eval _ (show 1 ≤ p by omega),canon_eval _ (show p-1 ≤ p by omega),
      if_pos ⟨turn_in hp hi (by omega) z.val.2.1,turn_out hp hj z.val.2.1⟩,
      canon_eval _ (show i ≤ q by omega),trim_left (Nat.le_refl i),wt_can,wt_can,z.weight]
    exact Nat.le_of_eq (by ac_rfl)
  · intro x hx y hy h1 h2
    exact cut_inj C hx hy rfl (Nat.le_of_lt hj) h2 h1

theorem inner_dom (W : Window E t (p+q)) (hp : 0 < p) (hq : t < q)
    (hi : 0 < i) (hj : i < q)
    (B : ∀ u, Bound (F.nbr u) (ret C F.w u p) L R) :
    L * part W C F.w v q i a b ≤ R*F.D * ret C F.w v q a b := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (inner_charge F C v a b W hp hq hi hj))
  unfold ret
  rw [← mul_sn,← mul_sn]
  apply sn_le
  intro y hy
  have val := ((C.mem _ _ _).mp hy).1
  have back : y (i-1) ∈ F.nbr (y i) := by
    apply (F.mem _ _).mpr
    apply F.symm
    have hw := val.1 (i-1) (by omega)
    rwa [show i-1+1=i by omega] at hw
  have fwd := (F.mem _ _).mpr (val.1 i hj)
  have h := insert_bound F C _ _ _ hp (B (y i)) back fwd
  unfold joinCost
  rw [mul_sn,Nat.mul_left_comm,Nat.mul_comm (R*F.D)]
  exact Nat.mul_le_mul_left _ h
end StageZero

end


/-! ## Exceptional -/
section

namespace StageZero
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {p t L R : Nat}
    (F : Frame E) (C : Catalog E) (v a b : V)

theorem short_charge (W : Window E t (p+2)) (hp : 0 < p) :
    part W C F.w v 2 1 a b ≤
      if a = b then sumN (C.words a p) (insertCost F a v v p) * F.w a else 0 := by
  by_cases e : a = b
  · subst b
    rw [if_pos rfl,← sn_mul]
    let g := fun y (_ : Unit) => insertCost F a v v p y * F.w a
    have h : part W C F.w v 2 1 a a ≤
        sumN (C.words a p) (fun y => sumN [()] (g y)) := by
      unfold part
      apply charge (C.nd v (p+2)) (C.words a p) (fun _ => [()]) _ g
        (fun x => canon p (fun r => x (1+r))) (fun _ => ())
      · intro x hx hx'
        have z := facts C hx hx'
        have m := canon_mem C z.block
        rw [z.first] at m
        refine ⟨m,by simp,?_⟩
        have u : trim x 1 p 0 = v := (trim_left (Nat.zero_le _)).trans z.val.2.2.1
        have w : trim x 1 p 2 = v := by
          rw [trim_right z.eq (by decide : 1 ≤ 2), Nat.add_comm]
          exact z.val.2.2.2
        have d := turn_in hp (by decide : 0 < 1) (by decide : 1 ≤ 2) z.val.2.1
        have f := turn_out hp (by decide : 1 < 2) z.val.2.1
        change trim x 1 p 0 ≠ x (1+1) at d
        rw [u] at d
        rw [w] at f
        unfold g insertCost
        rw [canon_eval _ (show 1 ≤ p by omega),canon_eval _ (show p-1 ≤ p by omega),
            if_pos ⟨d,f⟩,wt_can,z.weight,wt_two,trim_first (by decide : 0 < 1),z.first]
        exact Nat.le_refl _
      · intro x hx y hy h1 _
        exact short_inj C hx hy rfl h1
    simpa only [g,sn_cons,sn_nil,Nat.add_zero] using h
  · rw [if_neg e]
    unfold part
    apply Nat.le_of_eq
    apply Eq.trans _ (sn_zero (C.words v (p+2)))
    apply sn_congr
    intro x hx
    apply Classical.byContradiction
    intro h
    have z := facts C hx h
    have r : x 1 = x (p+2-1) := z.eq.trans (by rw [show p+2-1=1+p by omega])
    exact e (z.first.symm.trans (r.trans z.last))

theorem short_dom (W : Window E t (p+2)) (hp : 0 < p)
    (B : ∀ u, Bound (F.nbr u) (ret C F.w u p) L R) (ha : a ∈ F.nbr v) :
    2*L * part W C F.w v 2 1 a b ≤ if a = b then R*F.D*F.D else 0 := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (short_charge F C v a b W hp))
  by_cases e : a = b
  · rw [if_pos e,if_pos e]
    have hv := (F.mem _ _).mpr (F.symm ((F.mem _ _).mp ha))
    have h := insert_bound F C a v v hp (B a) hv hv
    apply Nat.le_trans _ (Nat.mul_le_mul h (F.two_le a))
    exact Nat.le_of_eq (by ac_rfl)
  · simp [e]

end StageZero

end


/-! ## Cuts -/
section

/-!
Nonnegative real magnitudes as closed rational upper cuts.

'upper L R' means that the magnitude is at most R/L. Only L>0
is interpreted. Rounding upward on the 1/L grid has an exact
least numerator. In the matrix case there is an integer-vector
witness against the next smaller numerator, unless the norm is zero.
-/
namespace StageZero
variable {V W : Type} {L R K T D : Nat} {xs : List V} {A : mat V}

structure NNcut where
  upper : Nat → Nat → Prop
  exists_one : ∃ R, upper 1 R
  mono : ∀ {L R K T : Nat}, 0 < L → 0 < K → R*K ≤ T*L → upper L R → upper K T
  closed : ∀ {L R : Nat}, 0 < L → (∀ n : Nat, 0 < n → upper (n*L) (n*R+1)) → upper L R

namespace NNcut
variable {X Y : NNcut}

theorem rescale (h : X.upper L R) (hl : 0 < L) (hk : 0 < K) :
    X.upper (K*L) (K*R) :=
  X.mono hl (Nat.mul_pos hk hl) (Nat.le_of_eq (by ac_rfl)) h

theorem exists_upper (X : NNcut) (L : Nat) (hl : 0 < L) : ∃ R, X.upper L R := by
  obtain ⟨r,h⟩ := X.exists_one
  exact ⟨r*L, X.mono (by decide) hl (by simp) h⟩

private theorem least {p : Nat → Prop} (ex : ∃ r, p r) :
    ∃ r, p r ∧ ∀ t, p t → r ≤ t := by
  obtain ⟨r,hr⟩ := ex
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases h : ∃ t, t < r ∧ p t
    · obtain ⟨t,ht,pt⟩ := h
      exact ih t ht pt
    · exact ⟨r,hr,fun t pt => Nat.le_of_not_lt (fun ht => h ⟨t,ht,pt⟩)⟩

noncomputable def grid (X : NNcut) (L : Nat) (hl : 0 < L) : Nat :=
  Classical.choose (least (X.exists_upper L hl))

theorem grid_upper (X : NNcut) (L : Nat) (hl : 0 < L) : X.upper L (X.grid L hl) :=
  (Classical.choose_spec (least (X.exists_upper L hl))).1

theorem grid_le (X : NNcut) (hl : 0 < L) (h : X.upper L R) : X.grid L hl ≤ R :=
  (Classical.choose_spec (least (X.exists_upper L hl))).2 R h

theorem upper_iff (X : NNcut) (hl : 0 < L) : X.upper L R ↔ X.grid L hl ≤ R :=
  ⟨X.grid_le hl, fun h => X.mono hl hl (Nat.mul_le_mul_right _ h) (X.grid_upper L hl)⟩

def Le (X Y : NNcut) : Prop := ∀ {L R : Nat}, 0 < L → Y.upper L R → X.upper L R

theorem le_iff_grid : X.Le Y ↔ ∀ L (hl : 0 < L), X.grid L hl ≤ Y.grid L hl := by
  constructor
  · exact fun h L hl => X.grid_le hl (h hl (Y.grid_upper _ hl))
  · intro h L R hl hr
    exact (X.upper_iff hl).mpr (Nat.le_trans (h L hl) (Y.grid_le hl hr))

/-- A bounded absolute error in the numerator on every grid vanishes. -/
theorem le_of_grid_error (c : Nat)
    (h : ∀ L (hl : 0 < L), X.grid L hl ≤ Y.grid L hl + c) : X.Le Y := by
  intro L R hl hr
  apply X.closed hl
  intro n hn
  let m := c+1
  let K := n*L
  have hm : 0 < m := Nat.succ_pos _
  have hk : 0 < K := Nat.mul_pos hn hl
  have hmK : 0 < m*K := Nat.mul_pos hm hk
  have y : Y.upper (m*K) (m*(n*R)) := rescale (rescale hr hl hn) hk hm
  have u : X.upper (m*K) (m*(n*R+1)) := by
    apply (X.upper_iff hmK).mpr
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.le_trans (h _ hmK) (Nat.add_le_add (Y.grid_le hmK y) (Nat.le_succ _))
  exact X.mono hmK hk (Nat.le_of_eq (by unfold K; ac_rfl)) u

end NNcut

theorem Bound.mono (a : Bound xs A L R) (hl : 0 < L) (h : R*K ≤ T*L) :
    Bound xs A K T := by
  intro v
  apply Nat.le_of_mul_le_mul_left (c := L*L) _ (Nat.mul_pos hl hl)
  calc
    _ = K*K*(L*L*energy xs (act xs A v)) := by ac_rfl
    _ ≤ K*K*(R*R*energy xs v) := Nat.mul_le_mul_left _ (a v)
    _ = R*K*(R*K)*energy xs v := by ac_rfl
    _ ≤ T*L*(T*L)*energy xs v := Nat.mul_le_mul_right _ (Nat.mul_le_mul h h)
    _ = _ := by ac_rfl

def frobSq (xs : List V) (A : mat V) := sumN xs (fun i => energy xs (A i))

theorem Bound.frob (xs : List V) (A : mat V) : Bound xs A 1 (frobSq xs A + 1) := by
  intro v
  simp only [Nat.one_mul]
  calc
    _ ≤ sumN xs (fun i => energy xs (A i) * energy xs v) :=
      sn_le fun i _ => EuclidNat.cauchy xs (A i) v
    _ = frobSq xs A * energy xs v := sn_mul _ _ _
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      rw [Nat.mul_add, Nat.mul_one]
      omega

private theorem squeeze {a b v d : Nat}
    (h : ∀ n : Nat, 0 < n → n*n*a ≤ (n*b+d)*(n*b+d)*v) : a ≤ b*b*v := by
  let C := b*d*v + d*b*v + d*d*v
  let n := C+1
  have hn : 0 < n := Nat.succ_pos _
  have e : (n*b+d)*(n*b+d)*v = n*n*(b*b*v) + n*(b*d*v) + n*(d*b*v) + d*d*v := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    omega
  have pad : d*d*v ≤ n*(d*d*v) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (d*d*v) (show 1 ≤ n from hn)
  have g : n*n*a ≤ n*n*(b*b*v) + n*C := by
    apply Nat.le_trans (h n hn)
    rw [e]
    unfold C
    rw [Nat.mul_add n (b*d*v + d*b*v), Nat.mul_add n (b*d*v)]
    omega
  apply Nat.le_of_not_lt
  intro hbad
  have f := Nat.mul_le_mul_left (n*n) (show b*b*v + 1 ≤ a from hbad)
  rw [Nat.mul_add, Nat.mul_one] at f
  have bad := Nat.mul_lt_mul_of_pos_left (show C < n from Nat.lt_succ_self _) hn
  omega

theorem Bound.closed (h : ∀ n : Nat, 0 < n → Bound xs A (n*L) ((n*R+1)*D)) :
    Bound xs A L (R*D) := by
  intro v
  apply squeeze (d := D)
  intro n hn
  have g := h n hn v
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc n R D] at g
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) g

private theorem sum_dom {f : V → Nat} {i : V} (hi : i ∈ xs) : f i ≤ sumN xs f := by
  induction xs with
  | nil => simp at hi
  | cons a xs ih =>
    rw [sn_cons]
    rcases List.mem_cons.mp hi with h|h
    · subst a
      omega
    · have := ih h
      omega

/-- Maximum over a finite cover of blocks, all divided by D.
The test uses the actual index list of each block independently. -/
def blockCut (xs : List V) (all : ∀ i, i ∈ xs)
    (N : V → List W) (A : V → mat W) (D : Nat) (pos : 0 < D) : NNcut where
  upper L R := ∀ i, Bound (N i) (A i) L (R*D)
  exists_one := by
    let F := fun i => frobSq (N i) (A i) + 1
    refine ⟨sumN xs F, ?_⟩
    intro i
    apply (Bound.frob _ _).mono (by decide)
    simp only [Nat.mul_one]
    have h := sum_dom (f := F) (all i)
    exact Nat.le_trans h (by simpa using Nat.mul_le_mul_left (sumN xs F) (show 1 ≤ D from pos))
  mono := by
    intro l r k t hl _ h a i
    apply (a i).mono hl
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_right D h
  closed := by
    intro l r _ h i
    exact Bound.closed (fun n hn => h n hn i)

theorem blockCut_upper (xs : List V) (all : ∀ i, i ∈ xs)
    (N : V → List W) (A : V → mat W) (D : Nat) (pos : 0 < D) :
    (blockCut xs all N A D pos).upper L R ↔ ∀ i, Bound (N i) (A i) L (R*D) := Iff.rfl

theorem blockCut_sharp (xs : List V) (all : ∀ i, i ∈ xs)
    (N : V → List W) (A : V → mat W) (D : Nat) (pos : 0 < D) (L : Nat) (hl : 0 < L) :
    let R := (blockCut xs all N A D pos).grid L hl
    (∀ i, Bound (N i) (A i) L (R*D)) ∧
      (R = 0 ∨ ∃ i v, 0 < energy (N i) v ∧
        ((R-1)*D)*((R-1)*D)*energy (N i) v <
          L*L*energy (N i) (act (N i) (A i) v)) := by
  let X := blockCut xs all N A D pos
  let R := X.grid L hl
  refine ⟨X.grid_upper L hl, ?_⟩
  by_cases hr : R = 0
  · exact Or.inl hr
  right
  apply Classical.byContradiction
  intro habs
  have h : X.upper L (R-1) := by
    intro i v
    apply Nat.le_of_not_lt
    intro hv
    apply habs
    refine ⟨i,v,?_,hv⟩
    have a := (show ∀ i, Bound (N i) (A i) L (R*D) from X.grid_upper L hl) i v
    by_cases he : energy (N i) v = 0
    · rw [he, Nat.mul_zero] at a
      omega
    · omega
  have g : R ≤ R-1 := X.grid_le hl h
  omega

namespace NNcut
variable {I : Type} {X Y : NNcut}

/-- Rational value a/d. -/
def rat (a d : Nat) (hd : 0 < d) : NNcut where
  upper L R := a*L ≤ R*d
  exists_one := ⟨a, Nat.mul_le_mul_left _ hd⟩
  mono := by
    intro l r k t hl _ h g
    apply Nat.le_of_mul_le_mul_right (c := l) _ hl
    calc
      _ = a*l*k := by ac_rfl
      _ ≤ r*d*k := Nat.mul_le_mul_right _ g
      _ = r*k*d := by ac_rfl
      _ ≤ t*l*d := Nat.mul_le_mul_right _ h
      _ = _ := by ac_rfl
  closed := by
    intro l r _ h
    have g := h (d+1) (Nat.succ_pos _)
    rw [Nat.add_mul ((d+1)*r) 1, Nat.one_mul, Nat.mul_left_comm a, Nat.mul_assoc (d+1)] at g
    apply Nat.le_of_not_lt
    intro bad
    have z := Nat.mul_le_mul_left (d+1) (show r*d+1 ≤ a*l from bad)
    rw [Nat.mul_add, Nat.mul_one] at z
    omega

theorem le_rat {a d : Nat} {hd : 0 < d} : X.Le (rat a d hd) ↔ X.upper d a := by
  constructor
  · intro h
    exact h hd (show a*d ≤ a*d from Nat.le_refl _)
  · intro h l r hl hu
    exact X.mono hd hl hu h

/-- Infimum of a nonempty family. A rational upper endpoint can be
approached arbitrarily closely by one member from above. -/
def inf (F : I → NNcut) (i₀ : I) : NNcut where
  upper L R := ∀ n, 0 < n → ∃ i, (F i).upper (n*L) (n*R+1)
  exists_one := by
    obtain ⟨a,h⟩ := (F i₀).exists_one
    refine ⟨a, fun n hn => ⟨i₀, ?_⟩⟩
    exact (F i₀).mono (Nat.mul_pos hn (by decide)) (Nat.mul_pos hn (by decide))
      (Nat.mul_le_mul_right _ (Nat.le_succ _)) (rescale h (by decide) hn)
  mono := by
    intro l r k t hl hk h u n hn
    have hm := Nat.mul_pos hn hk
    obtain ⟨i,v⟩ := u (n*k) hm
    refine ⟨i, (F i).mono (Nat.mul_pos hm hl) hm ?_ v⟩
    have e : n*k*r + 1 ≤ (n*t+1)*l := by
      rw [Nat.add_mul, Nat.one_mul]
      apply Nat.add_le_add _ hl
      simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left n h
    exact Nat.le_trans (Nat.mul_le_mul_right (n*k) e) (Nat.le_of_eq (by ac_rfl))
  closed := by
    intro l r hl u n hn
    have hm := Nat.mul_pos (show 0 < 2 by decide) hn
    obtain ⟨i,v⟩ := u (2*n) hm 2 (by decide)
    refine ⟨i, (F i).mono (Nat.mul_pos (by decide) (Nat.mul_pos hm hl)) (Nat.mul_pos hn hl) ?_ v⟩
    have e : 2*(2*n*r+1)+1 ≤ 2*(2*(n*r+1)) := by
      rw [Nat.mul_assoc 2 n r]
      omega
    exact Nat.le_trans (Nat.mul_le_mul_right (n*l) e) (Nat.le_of_eq (by ac_rfl))

theorem le_inf {F : I → NNcut} {i₀ : I} : X.Le (inf F i₀) ↔ ∀ i, X.Le (F i) := by
  constructor
  · intro h i l r hl u
    apply h hl
    intro n hn
    exact ⟨i, (F i).mono (Nat.mul_pos hn hl) (Nat.mul_pos hn hl)
      (Nat.mul_le_mul_right _ (Nat.le_succ _)) (rescale u hl hn)⟩
  · intro h l r hl u
    apply X.closed hl
    intro n hn
    obtain ⟨i,v⟩ := u n hn
    exact h i (Nat.mul_pos hn hl) v

/-- Infimum of rational evaluations on the least common-grid upper
approximants. Suitable for continuous increasing rational expressions.
The positivity of the evaluation denominator is explicit. -/
noncomputable def gridInf (F : I → NNcut) (den : Nat → Nat)
    (num : Nat → (I → Nat) → Nat) (hd : ∀ L, 0 < L → 0 < den L) : NNcut :=
  inf (fun L : {l : Nat // 0 < l} =>
    rat (num L.val (fun i => (F i).grid L.val L.property)) (den L.val) (hd _ L.property))
      ⟨1,by decide⟩

theorem le_gridInf {F : I → NNcut} {den : Nat → Nat} {num : Nat → (I → Nat) → Nat}
    {hd : ∀ L, 0 < L → 0 < den L} :
    X.Le (gridInf F den num hd) ↔
    ∀ L (hl : 0 < L), X.upper (den L) (num L (fun i => (F i).grid L hl)) := by
  unfold gridInf
  rw [le_inf]
  exact ⟨fun h L hl => le_rat.mp (h ⟨L,hl⟩), fun h L => le_rat.mpr (h _ L.property)⟩
end NNcut

namespace NNcut

/-- The numerator at scale 2 L² of half the (k−2) term plus
the sum of (q+1) times the (k−q) and q terms multiplied together. -/
def chargeNum (k : Nat) (qs : List Nat) (L : Nat) (r : Nat → Nat) :=
  L * r (k-2) + 2 * sumN qs (fun q => (q+1) * r (k-q) * r q)

/-- Closed-cut evaluation of the right side of (3).
Each variable is approached from above on the same rational grid.
The next theorem shows that this equals the infimum over *all*
choices of rational upper bounds on all common grids. -/
noncomputable def chargeCut (F : Nat → NNcut) (k : Nat) (qs : List Nat) : NNcut :=
  gridInf F (fun L => 2*L*L) (chargeNum k qs) (fun _ h => Nat.mul_pos (Nat.mul_pos (by decide) h) h)

theorem le_chargeCut {X : NNcut} {F : Nat → NNcut} {k : Nat} {qs : List Nat} :
    X.Le (chargeCut F k qs) ↔
    ∀ L, 0 < L → ∀ r, (∀ p, (F p).upper L (r p)) → X.upper (2*L*L) (chargeNum k qs L r) := by
  unfold chargeCut
  rw [le_gridInf]
  constructor
  · intro h L hl r hr
    have hd : 0 < 2*L*L := Nat.mul_pos (Nat.mul_pos (by decide) hl) hl
    have m : ∀ p, (F p).grid L hl ≤ r p := fun p => (F p).grid_le hl (hr p)
    apply X.mono hd hd _ (h L hl)
    apply Nat.mul_le_mul_right
    unfold chargeNum
    refine Nat.add_le_add (Nat.mul_le_mul_left _ (m _)) (Nat.mul_le_mul_left _ ?_)
    exact sn_le fun q _ => Nat.mul_le_mul (Nat.mul_le_mul_left _ (m _)) (m _)
  · intro h L hl
    exact h L hl _ fun p => (F p).grid_upper L hl

end NNcut

/-- Integer test vectors of either sign. Common denominators are
irrelevant to the homogeneous inequality. -/
def signedAct (xs : List V) (A : mat V) (v : V → Int) (i : V) : Int :=
  (xs.map (fun j => (A i j : Int) * v j)).sum

def mag (v : V → Int) : V → Nat := fun i => (v i).natAbs

theorem signedAct_le (xs : List V) (A : mat V) (v : V → Int) (i : V) :
    mag (signedAct xs A v) i ≤ act xs A (mag v) i := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons j xs ih =>
    simp only [mag, signedAct, act, List.map_cons, List.sum_cons, sn_cons] at ih ⊢
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul, Int.natAbs_ofNat]
    exact Nat.add_le_add (Nat.le_refl _) ih

theorem Bound.signed (h : Bound xs A L R) (v : V → Int) :
    L*L*energy xs (mag (signedAct xs A v)) ≤ R*R*energy xs (mag v) :=
  Nat.le_trans (Nat.mul_le_mul_left _ (EuclidNat.energy_mono fun i _ => signedAct_le xs A v i)) (h _)

/-- For a real matrix the real and imaginary parts act separately.
Thus the same cut tests all Gaussian-integer inputs, including vectors
with arbitrary rational real and imaginary parts after clearing denominators. -/
theorem Bound.gaussian_iff :
    Bound xs A L R ↔ ∀ u v : V → Int,
      L*L*(energy xs (mag (signedAct xs A u)) + energy xs (mag (signedAct xs A v))) ≤
      R*R*(energy xs (mag u) + energy xs (mag v)) := by
  constructor
  · intro h u v
    rw [Nat.mul_add, Nat.mul_add (R*R)]
    exact Nat.add_le_add (h.signed u) (h.signed v)
  · intro h v
    have lift : ∀ w : V → Nat, mag (signedAct xs A (fun i => (w i : Int))) = act xs A w := by
      intro w
      funext i
      have e : ∀ ys : List V, signedAct ys A (fun i => (w i : Int)) i = (act ys A w i : Int) := by
        intro ys
        induction ys with
        | nil => rfl
        | cons j ys ih =>
          simp only [signedAct, List.map_cons, List.sum_cons, act, sn_cons, Int.ofNat_add,
            Int.ofNat_mul] at ih ⊢
          rw [ih]
      unfold mag
      rw [e, Int.natAbs_ofNat]
    have g := h (fun i => (v i : Int)) (fun i => ((fun _ => 0 : V → Nat) i : Int))
    rw [lift v, lift (fun _ => 0)] at g
    simpa [mag,energy,act] using g

namespace NNcut

theorem grid_lower (X : NNcut) (hl : 0 < L) (hk : 0 < K) (h : X.upper K T) :
    (X.grid L hl - 1) * K ≤ T * L := by
  by_cases z : X.grid L hl = 0
  · simp [z]
  apply Nat.le_of_not_lt
  intro e
  have bad := X.grid_le hl (X.mono hk hl (Nat.le_of_lt e) h)
  omega

theorem chargeNum_mono {k : Nat} {qs : List Nat} {r s : Nat → Nat}
    (h : ∀ p, r p * K ≤ s p * L) :
    chargeNum k qs L r * (2*K*K) ≤ chargeNum k qs K s * (2*L*L) := by
  unfold chargeNum
  rw [Nat.add_mul, Nat.add_mul (K * s (k-2))]
  apply Nat.add_le_add
  · simpa only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using
      Nat.mul_le_mul_left (2*L*K) (h (k-2))
  · simp only [← mul_sn, ← sn_mul]
    apply sn_le
    intro q _
    simpa only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using
      Nat.mul_le_mul_left (2*2*(q+1)) (Nat.mul_le_mul (h (k-q)) (h q))

theorem chargeCut_sandwich (F : Nat → NNcut) (k : Nat) (qs : List Nat) (L : Nat) (hl : 0 < L) :
    let r := fun p => (F p).grid L hl
    (rat (chargeNum k qs L (fun p => r p - 1)) (2*L*L)
        (Nat.mul_pos (Nat.mul_pos (by decide) hl) hl)).Le (chargeCut F k qs) ∧
    (chargeCut F k qs).upper (2*L*L) (chargeNum k qs L r) := by
  constructor
  · apply le_chargeCut.mpr
    intro K hk s hs
    exact chargeNum_mono fun p => (F p).grid_lower hl hk (hs p)
  · have h : (chargeCut F k qs).Le (chargeCut F k qs) := fun _ u => u
    exact le_chargeCut.mp h L hl _ (fun p => (F p).grid_upper L hl)

end NNcut

namespace NNcut

private theorem subproduct (a b : Nat) :
    a*b ≤ (a-1)*(b-1)+(a+b) := by
  cases a with
  | zero => simp
  | succ a =>
    cases b with
    | zero => simp
    | succ b =>
      simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ]
      omega

/-- At common denominator 2 L² the bracketing numerators differ by
at most L times a fixed finite constant. -/
theorem chargeCut_gap (F : Nat → NNcut) (k : Nat) (qs : List Nat) (L : Nat) (hl : 0 < L) :
    let r := fun p => (F p).grid L hl
    let a := fun p => (F p).grid 1 (by decide)
    chargeNum k qs L r ≤ chargeNum k qs L (fun p => r p - 1) +
      L*(1+2*sumN qs (fun q => (q+1)*(a (k-q) + a q))) := by
  let r := fun p => (F p).grid L hl
  let a := fun p => (F p).grid 1 (by decide)
  have g : ∀ i, r i ≤ L*a i := by
    intro i
    apply (F i).grid_le hl
    simpa using rescale ((F i).grid_upper 1 (by decide)) (by decide) hl
  have p : sumN qs (fun q => (q+1)*r (k-q)*r q) ≤
      sumN qs (fun q => (q+1)*(r (k-q)-1)*(r q-1)) +
      L * sumN qs (fun q => (q+1)*(a (k-q)+a q)) := by
    rw [← mul_sn, ← sn_add]
    apply sn_le
    intro q _
    dsimp only
    calc
      _ = (q+1)*(r (k-q)*r q) := by ac_rfl
      _ ≤ (q+1)*((r (k-q)-1)*(r q-1) + (r (k-q)+r q)) :=
        Nat.mul_le_mul_left _ (subproduct _ _)
      _ ≤ (q+1)*((r (k-q)-1)*(r q-1) + (L*a (k-q)+L*a q)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add (g _) (g _)))
      _ = _ := by rw [← Nat.mul_add L, Nat.mul_add (q+1)]; ac_rfl
  have j := Nat.mul_le_mul_left L (show r (k-2) ≤ r (k-2)-1+1 by omega)
  rw [Nat.mul_add, Nat.mul_one] at j
  dsimp only [chargeNum]
  rw [Nat.mul_add L 1, Nat.mul_one, Nat.mul_left_comm L 2]
  unfold r a at p
  unfold r at j
  omega

end NNcut
end StageZero

end


/-! ## Power -/
section

/-!
The full matrix has a row and a column for every ordered vertex pair.
Nonedge rows and columns vanish for the one-step matrix. At exponent
zero, the initial pair is required to be an edge.

The proof groups a finite list of completed words by the next vertex
after a prescribed prefix. It does not count continuations at the root.
-/
namespace StageZero
open Classical
noncomputable section

variable {V : Type} {E : V → V → Prop}

def stepP (E : V → V → Prop) (w : V → Nat) : mat (V × V) :=
  fun (u,v) (y,z) => if v = y ∧ E u v ∧ E v z ∧ u ≠ z then w v else 0

def matPow (xs : List V) (P : mat (V × V)) : Nat → mat (V × V)
  | 0 => fun i j => if i = j then 1 else 0
  | n+1 => fun i j =>
    sumN xs fun y => sumN xs fun z => P i (y,z) * matPow xs P n (y,z) j

private theorem only_mem_sum {xs : List V} {a : V} {f : V → Nat}
    (nd : xs.Nodup) (ha : a ∈ xs)
    (hn : ∀ y, y ∈ xs → y ≠ a → f y = 0) :
    sumN xs f = f a := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    obtain ⟨hb, ht⟩ := List.nodup_cons.mp nd
    rw [sn_cons]
    rcases List.mem_cons.mp ha with h|h
    · subst b
      have h0 : sumN xs f = sumN xs (fun _ => 0) := by
        apply sn_congr
        intro y hy
        exact hn y (List.mem_cons_of_mem _ hy) (fun e => hb (e ▸ hy))
      rw [h0,sn_zero,Nat.add_zero]
    · rw [hn b (by simp) (fun e => hb (e.symm ▸ h)),Nat.zero_add]
      exact ih ht h (fun y hy => hn y (List.mem_cons_of_mem _ hy))

private theorem scatter {W : Type} {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (ys : List W) (sel : W → V) (f : W → Nat) :
    sumN ys f =
      sumN xs (fun z => sumN ys (fun y => if sel y = z then f y else 0)) := by
  rw [sn_swap]
  apply sn_congr
  intro y _
  rw [only_mem_sum nd (all (sel y)) (fun z _ ne => if_neg (Ne.symm ne)), if_pos rfl]

theorem step_power {xs : List V} (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (w : V → Nat) {u v : V} (huv : E u v) (target : V × V) (n : Nat) :
    matPow xs (stepP E w) (n+1) (u,v) target =
    sumN xs (fun z => if E v z ∧ u ≠ z then
      w v * matPow xs (stepP E w) n (v,z) target else 0) := by
  simp only [matPow]
  refine Eq.trans (only_mem_sum nd (all v) ?_) ?_
  · intro y _ h
    simp [stepP,Ne.symm h]
  · apply sn_congr
    intro z _
    by_cases h : E v z ∧ u ≠ z
    · simp [stepP,huv,h]
    · simp [stepP,huv,h]

private def extend (x : Nat → V) (d : Nat) (z : V) (r : Nat) :=
  if r ≤ d then x r else z

private theorem extend_ok {x : Nat → V} {d : Nat} {z : V}
    (wx : Walk E x d) (nb : NB x d) (h : E (x d) z ∧ x (d-1) ≠ z) :
    Walk E (extend x d z) (d+1) ∧ NB (extend x d z) (d+1) := by
  constructor
  · intro r hr
    by_cases e : r = d
    · subst r
      simpa [extend,show ¬d+1 ≤ d by omega] using h.1
    simp only [extend, if_pos (by omega : r ≤ d),if_pos (by omega : r+1 ≤ d)]
    exact wx r (by omega)
  · intro r hr
    by_cases e : r+2 = d+1
    · rw [extend, extend, if_pos (by omega : r ≤ d),if_neg (by omega : ¬r+2 ≤ d),
        show r = d-1 by omega]
      exact h.2
    simp only [extend, if_pos (by omega : r ≤ d),if_pos (by omega : r+2 ≤ d)]
    exact nb r (by omega)

private def Match (x : Nat → V) (d k : Nat) (b : V) (y : Nat → V) :=
  (∀ r, r ≤ d → y r = x r) ∧ y (k-1) = b

private theorem extend_match {x y : Nat → V} {d k : Nat} {z b : V} :
    Match (extend x d z) (d+1) k b y ↔ y (d+1) = z ∧ Match x d k b y := by
  constructor
  · rintro ⟨h, hb⟩
    refine ⟨by simpa [extend,show ¬d+1 ≤ d by omega] using h (d+1) (by omega), ?_,hb⟩
    intro r hr
    simpa [extend,hr] using h r (by omega)
  · rintro ⟨hz,h,hb⟩
    refine ⟨?_,hb⟩
    intro r hr
    rcases Nat.eq_or_lt_of_le hr with e | l
    · rw [e]
      simpa [extend,show ¬d+1 ≤ d by omega] using hz
    · exact (h r (by omega)).trans (if_pos (by omega : r ≤ d)).symm




private theorem terminal_mass (C : Catalog E) (w : V → Nat) {xs : List V}
    {v b : V} {x : Nat → V} {d : Nat}
    (wx : Walk E x d) (nb : NB x d) (root : x 0 = v) :
    sumN (C.words v d) (fun y => if Match x d d b y then wt w y d else 0) =
    wt w x d * matPow xs (stepP E w) 0 (x (d-1), x d) (b,v) := by
  simp only [matPow]
  by_cases h : (x (d-1), x d) = (b,v)
  · obtain ⟨hb,hv⟩ := Prod.mk.inj h
    have hx := canon_mem (x := x) (k := d) (v := v) C ⟨wx,nb,root,hv⟩
    have hm : Match x d d b (canon d x) :=
      ⟨fun _ hr => canon_eval x hr, (canon_eval x (by omega : d-1 ≤ d)).trans hb⟩
    rw [if_pos h, Nat.mul_one]
    refine Eq.trans (only_mem_sum (C.nd v d) hx ?_) ?_
    · intro y hy ne
      apply if_neg
      intro eq
      apply ne
      apply word_ext C hy hx
      intro r hr
      exact (eq.1 r hr).trans (canon_eval x hr).symm
    · rw [if_pos hm]
      exact wt_congr w (fun _ hr => canon_eval x hr)
  · rw [if_neg h,Nat.mul_zero]
    refine Eq.trans ?_ (sn_zero (C.words v d))
    apply sn_congr
    intro y hy
    apply if_neg
    intro eq
    have hyv := ((C.mem _ _ _).mp hy).1.2.2.2
    exact h (Prod.ext ((eq.1 (d-1) (by omega)).symm.trans eq.2)
      ((eq.1 d (by omega)).symm.trans hyv))

private theorem prefix_mass (C : Catalog E) (w : V → Nat)
    {xs : List V} (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    {v b : V} {x : Nat → V} {d k : Nat}
    (n : Nat) (len : d+n = k) (hd : 0 < d)
    (wx : Walk E x d) (nb : NB x d) (root : x 0 = v) :
    sumN (C.words v k) (fun y => if Match x d k b y then wt w y k else 0) =
    wt w x d * matPow xs (stepP E w) n (x (d-1), x d) (b,v) := by
  induction n generalizing d x with
  | zero =>
    rw [Nat.add_zero] at len
    subst k
    exact terminal_mass C w wx nb root
  | succ n ih =>
    have he : E (x (d-1)) (x d) := by
      have h := wx (d-1) (by omega)
      rwa [show d-1+1 = d by omega] at h
    rw [step_power nd all w he, ← mul_sn,
      scatter nd all _ (fun (y : Nat → V) => y (d+1))]
    apply sn_congr
    intro z _
    by_cases h : E (x d) z ∧ x (d-1) ≠ z
    · rw [if_pos h]
      obtain ⟨wn,nn⟩ := extend_ok wx nb h
      have root' : extend x d z 0 = v := by simp [extend,root]
      have next := ih (x := extend x d z) (d := d+1) (by omega) (by omega) wn nn root'
      have wg : wt w (extend x d z) (d+1) = wt w x d * w (x d) := by
        rw [wt_succ w _ hd, wt_congr (x := extend x d z) (y := x) w
          (fun r hr => if_pos hr)]
        simp [extend]
      rw [wg, show d+1-1 = d by omega, show extend x d z d = x d by simp [extend],
        show extend x d z (d+1) = z by exact if_neg (by omega : ¬d+1 ≤ d), Nat.mul_assoc] at next
      refine Eq.trans ?_ next
      apply sn_congr
      intro y _
      by_cases e : y (d+1) = z <;> simp [extend_match,e]
    · rw [if_neg h, Nat.mul_zero]
      refine Eq.trans ?_ (sn_zero (C.words v k))
      apply sn_congr
      intro y hy
      by_cases e : y (d+1) = z
      · rw [if_pos e]
        apply if_neg
        intro m
        have valid := ((C.mem _ _ _).mp hy).1
        have hey := valid.1 d (by omega)
        have ney := valid.2.1 (d-1) (by omega)
        rw [m.1 d (by omega),e] at hey
        rw [m.1 (d-1) (by omega),show d-1+2 = d+1 by omega,e] at ney
        exact h ⟨hey,ney⟩
      · exact if_neg e

/-- The outgoing index at the right names the reverse of the final edge.
Only the initial edge needs to be specified as valid, since all subsequent
ones are enforced by the transition and the identity at exponent zero. -/
theorem return_power [DecidableEq V] (C : Catalog E) (w : V → Nat)
    (xs : List V) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    {v a b : V} {k : Nat} (hk : 0 < k) (ha : E v a) :
    ret C w v k a b = matPow xs (stepP E w) (k-1) (v,a) (b,v) := by
  let x : Nat → V := fun r => if r = 0 then v else a
  have wx : Walk E x 1 := by
    intro i hi
    rw [show i = 0 by omega]
    exact ha
  have nb : NB x 1 := by intro i hi; omega
  have h := prefix_mass (v := v) (b := b) (k := k) C w nd all (k-1)
    (by omega : 1 + (k-1) = k) (by omega) wx nb rfl
  rw [wt_one,Nat.one_mul,show x (1-1) = v by rfl,show x 1 = a by rfl] at h
  refine Eq.trans ?_ h
  apply sn_congr
  intro y hy
  have root := ((C.mem _ _ _).mp hy).1.2.2.1
  have test : Match x 1 k b y ↔ y 1 = a ∧ y (k-1) = b := by
    constructor
    · exact fun hh => ⟨hh.1 1 (by omega),hh.2⟩
    · rintro ⟨e,ey⟩
      refine ⟨?_,ey⟩
      intro r hr
      rcases (show r=0 ∨ r=1 by omega) with e'|e' <;> subst r
      · exact root
      · exact e
  simp [entry, test]

end
end StageZero

end


/-! ## Assembly -/
section

namespace StageZero
variable {V : Type} {xs : List V} {A : mat V} {c L R : Nat}
theorem Bound.pull (h : Bound xs (fun i j => c * A i j) L R) :
    Bound xs A (c*L) R := by
  intro u
  have hu := h u
  rw [EuclidNat.act_scale,EuclidNat.energy_scale] at hu
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hu

variable [DecidableEq V] {E : V → V → Prop} {p q t k i : Nat}
    (F : Frame E) (C : Catalog E) (v : V)

theorem short_bound (W : Window E t (p+2)) (hp : 0 < p)
    (B : ∀ u, Bound (F.nbr u) (ret C F.w u p) L R) :
    Bound (F.nbr v) (part W C F.w v 2 1) (2*L) (R*F.D*F.D) := by
  have h : Bound (F.nbr v) (fun a b => if a = b then R*F.D*F.D else 0) 1 (R*F.D*F.D) :=
    Bound.diag (d := fun _ => R*F.D*F.D) (F.nd v) (by simp)
  have g := Bound.of_le (A := fun a b => 2*L*part W C F.w v 2 1 a b)
    (fun a ha b _ => short_dom F C v a b W hp B ha) h
  simpa only [Nat.mul_one] using Bound.pull (A := part W C F.w v 2 1) g

theorem place_bound {T : Nat} (W : Window E t (p+q)) (hp : 0 < p)
    (hq : t < q) (hi : i ≤ q)
    (B : ∀ u, Bound (F.nbr u) (ret C F.w u p) L R)
    (H : Bound (F.nbr v) (ret C F.w v q) L T) :
    Bound (F.nbr v) (part W C F.w v q i) (L*L) (R*F.D*T) := by
  by_cases z : i=0
  · subst i
    exact Bound.of_le (fun a _ b _ => left_charge F C v a b W hp hq)
      (link_bound F C v (B v) H)
  by_cases e : i=q
  · subst i
    rw [show R*F.D*T=T*F.D*R by ac_rfl]
    exact Bound.of_le (fun a _ b _ => right_charge F C v a b W hp hq)
      (link_bound F C v H (B v))
  exact Bound.pull (Bound.of_le (fun a _ b _ =>
    inner_dom F C v a b W hp hq (by omega : 0 < i) (by omega) B) (H.scale (R*F.D)))

def Control (L : Nat) (r : Nat → Nat) (k : Nat) :=
  ∀ u, Bound (F.nbr u) (ret C F.w u k) L (r k * F.D^(k-1))

theorem scaled_short (W : Window E t k) (r : Nat → Nat)
    (h : Control F C L r (k-2)) :
    Bound (F.nbr v) (part W C F.w v 2 1) (2*L*L) (L*r (k-2)*F.D^(k-1)) := by
  have ht := W.ht
  have hk := W.hk
  obtain ⟨p,hp,e⟩ : ∃ p, 0 < p ∧ k=p+2 := ⟨k-2,by omega,by omega⟩
  subst k
  simp only [Nat.add_sub_cancel] at h ⊢
  have b := (short_bound F C v W hp h).rescale L
  rw [show L*(2*L)=2*L*L by ac_rfl] at b
  rw [show p+2-1=p-1+1+1 by omega,Nat.pow_succ,Nat.pow_succ]
  simpa only [Nat.mul_assoc] using b

theorem scaled_long (W : Window E t k) (r : Nat → Nat) (hq : q ∈ lengths t k)
    (h : Control F C L r (k-q)) (g : Control F C L r q) :
    Bound (F.nbr v)
      (fun a b => sumN (List.range (q+1)) (fun j => part W C F.w v q j a b))
      (2*L*L) (2*((q+1)*r (k-q)*r q)*F.D^(k-1)) := by
  obtain ⟨ht,hu⟩ := len_mem.mp hq
  obtain ⟨p,hp,e⟩ : ∃ p, 0 < p ∧ k=p+q := ⟨k-q,by omega,by omega⟩
  subst k
  simp only [Nat.add_sub_cancel] at h ⊢
  have b := (Bound.sum (List.range (q+1)) (part W C F.w v q)
    (fun _ => r p*F.D^(p-1)*F.D*(r q*F.D^(q-1)))
    (fun j hj => place_bound F C v W hp ht (Nat.le_of_lt_succ (List.mem_range.mp hj)) h (g v))).rescale 2
  rw [sn_const,List.length_range, ← Nat.mul_assoc 2 L L] at b
  rw [show p+q-1=(p-1+1)+(q-1) by omega, Nat.pow_add,Nat.pow_succ]
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using b

/-- Equation (3), usable on rational certificates at any precision. -/
theorem transfer (W : Window E t k) (r : Nat → Nat)
    (h : ∀ j, 0 < j → j < k → Control F C L r j) :
    Bound (F.nbr v) (ret C F.w v k) (2*L*L)
      (NNcut.chargeNum k (lengths t k) L r * F.D^(k-1)) := by
  have ht := W.ht
  have hk := W.hk
  have sh := scaled_short F C v W r (h _ (by omega) (by omega))
  have lo := Bound.sum (xs := F.nbr v) (L := 2*L*L) (lengths t k)
    (fun q a b => sumN (List.range (q+1)) (fun j => part W C F.w v q j a b))
    (fun q => 2*((q+1)*r (k-q)*r q)*F.D^(k-1)) (by
      intro q hq
      have := len_mem.mp hq
      exact scaled_long F C v W r hq (h _ (by omega) (by omega)) (h _ (by omega) (by omega)))
  rw [sn_mul,mul_sn] at lo
  rw [NNcut.chargeNum,Nat.add_mul]
  exact Bound.of_le (fun a _ b _ => Nat.le_of_eq (partition W C F.w v a b)) (sh.add lo)

def radius (xs : List V) (all : ∀ i, i ∈ xs) (j : Nat) : NNcut :=
  blockCut xs all F.nbr (fun u => ret C F.w u j) (F.D^(j-1)) (Nat.pow_pos F.pos)

theorem eq3 (W : Window E t k) (xs : List V) (all : ∀ i, i ∈ xs) :
    (radius F C xs all k).Le (NNcut.chargeCut (radius F C xs all) k (lengths t k)) := by
  apply NNcut.le_chargeCut.mpr
  intro l _ r h u
  exact transfer F C u W r (fun j _ _ => h j)

noncomputable def powerRadius (xs : List V) (all : ∀ i, i ∈ xs) (j : Nat) : NNcut :=
  blockCut xs all F.nbr
    (fun u a b => matPow xs (stepP E F.w) (j-1) (u,a) (b,u))
    (F.D^(j-1)) (Nat.pow_pos F.pos)

theorem power_control (xs : List V) (nd : xs.Nodup) (all : ∀ i, i ∈ xs)
    (j : Nat) (hj : 0 < j) (l r : Nat) :
    (powerRadius F xs all j).upper l r ↔ (radius F C xs all j).upper l r := by
  constructor
  · intro h u
    exact Bound.of_le (fun a ha b _ => Nat.le_of_eq
      (return_power C F.w xs nd all (v := u) (a := a) (b := b) hj ((F.mem _ _).mp ha))) (h u)
  · intro h u
    exact Bound.of_le (fun a ha b _ => Nat.le_of_eq
      (return_power C F.w xs nd all (v := u) (a := a) (b := b) hj ((F.mem _ _).mp ha)).symm) (h u)

omit [DecidableEq V] in
theorem equation_three (xs : List V) (nd : xs.Nodup) (all : ∀ i, i ∈ xs)
    (g : High E t) (ht : 2 ≤ t) (hk : 2*t < k) (absent : ¬ Cycle E k) :
    (powerRadius F xs all k).Le
      (NNcut.chargeCut (powerRadius F xs all) k (lengths t k)) := by
  classical
  let C := catalog E xs all
  let W : Window E t k := ⟨F.ir,g,ht,hk,absent⟩
  apply NNcut.le_chargeCut.mpr
  intro l _ r h
  apply (power_control F C xs nd all k (by omega) _ _).mpr
  intro u
  exact transfer F C u W r (fun j hj _ => (power_control F C xs nd all j hj _ _).mp (h j))

end StageZero

end


/-! ## LegalRecWords -/
section

/-!
At stages above zero one cannot apply the girth hypothesis at the new
cutoff T. Inside a return we forbid every short repeat except possibly
the pair of endpoints. For lengths exceeding T this is ordinary legality.
For lengths from 3 through T this is exactly simple-cycle support.
The two-edge exception is kept separate, as before.
-/
namespace StageZero.LegalRec
open Classical
noncomputable section
variable {V : Type} {E : V → V → Prop} {x y : Nat → V} {v : V}
    {k T i p q : Nat}

def Loose (x : Nat → V) (k T : Nat) :=
  ∀ a b, Proper x k a b → T < b-a

theorem gap_iff (hk : T < k) : Loose x k T ↔ Gap x k T := by
  constructor
  · intro h a b hab hb e
    by_cases hp : b-a < k
    · exact h a b ⟨hab,hb,hp,e⟩
    · omega
  · intro h a b r
    exact h a b r.1 r.2.1 r.2.2.2

theorem simple_iff (hk : k ≤ T) (hc : x 0 = x k) :
    Loose x k T ↔ ∀ a b, a < b → b < k → x a ≠ x b := by
  constructor
  · intro h a b hab hb e
    have := h a b ⟨hab,by omega,by omega,e⟩
    omega
  · intro h a b r
    obtain ⟨hab,hb,hp,e⟩ := r
    by_cases z : b=k
    · subst b
      exact False.elim (h 0 a (by omega) hab (hc.trans e.symm))
    exact False.elim (h a b hab (by omega) e)

theorem loose_canon (h : Loose x k T) : Loose (canon k x) k T := by
  intro a b r
  obtain ⟨hab,hb,hp,e⟩ := r
  rw [canon_eval x (by omega : a ≤ k),canon_eval x hb] at e
  exact h a b ⟨hab,hb,hp,e⟩

theorem loose_block (h : Loose x k T) (len : p+q=k) (hi : i ≤ q) :
    Loose (fun r => x (i+r)) p T := by
  intro a b r
  obtain ⟨hab,hb,hp,e⟩ := r
  have g := h (i+a) (i+b) ⟨by omega,by omega,by omega,e⟩
  omega

theorem loose_trim (h : Loose x k T) (len : p+q=k) (lng : Longest x k i (i+p)) :
    Loose (trim x i p) q T := by
  intro a b r
  obtain ⟨hab,hb,hp,e⟩ := r
  by_cases l : b ≤ i
  · rw [trim_left (by omega : a ≤ i),trim_left l] at e
    exact h a b ⟨hab,by omega,by omega,e⟩
  by_cases r : i ≤ a
  · rw [trim_right lng.1.2.2.2 r,trim_right lng.1.2.2.2 (by omega : i ≤ b)] at e
    have g := h (a+p) (b+p) ⟨by omega,by omega,by omega,e⟩
    omega
  rw [trim_left (by omega : a ≤ i),trim_right lng.1.2.2.2 (by omega : i ≤ b)] at e
  have g := lng.2 a (b+p) ⟨by omega,by omega,by omega,e⟩
  omega

theorem legal_places (h : Loose x k T) (hc : x 0 = x k)
    (len : p+q=k) (lng : Longest x k i (i+p)) :
    T < p ∧ i ≤ q ∧ (T < q ∨ (0 < i ∧ i < q)) := by
  obtain ⟨hi,hk,hs,e⟩ := lng.1
  have hb := h _ _ lng.1
  refine ⟨by omega,by omega,?_⟩
  by_cases l : i=0
  · subst i
    have g := h (0+p) k ⟨by omega,by omega,by omega,e.symm.trans hc⟩
    omega
  by_cases r : i=q
  · have g := h 0 i ⟨by omega,by omega,by omega,
      hc.trans (by rw [show k=i+p by omega]; exact e.symm)⟩
    omega
  omega

structure Book (E : V → V → Prop) (T : Nat) where
  base : Catalog E

namespace Book
variable (C : Book E T)
def words (v : V) (k : Nat) :=
  (C.base.words v k).filter (fun x => decide (Loose x k T))
theorem nd (v : V) (k : Nat) : (C.words v k).Nodup :=
  List.Pairwise.filter _ (C.base.nd v k)
theorem mem (v : V) (k : Nat) (x : Nat → V) :
    x ∈ C.words v k ↔ (Valid E v k x ∧ canon k x = x) ∧ Loose x k T := by
  simp only [words,List.mem_filter,decide_eq_true_eq,C.base.mem]
theorem sub (h : x ∈ C.words v k) : x ∈ C.base.words v k :=
  (List.mem_filter.mp h).1
end Book

theorem canon_mem (C : Book E T) (h : Valid E v k x) (l : Loose x k T) :
    canon k x ∈ C.words v k :=
  (C.mem _ _ _).mpr ⟨⟨h.canon_valid,canon_idem _ _⟩,loose_canon l⟩

theorem cut_inj (C : Book E T) (hx : x ∈ C.words v k) (hy : y ∈ C.words v k)
    (len : p+q=k) (hi : i ≤ q)
    (block : canon p (fun r => x (i+r)) = canon p (fun r => y (i+r)))
    (rest : canon q (trim x i p) = canon q (trim y i p)) : x = y :=
  StageZero.cut_inj C.base (C.sub hx) (C.sub hy) len hi block rest

theorem short_inj (C : Book E T) (hx : x ∈ C.words v k) (hy : y ∈ C.words v k)
    (len : p+2=k)
    (block : canon p (fun r => x (1+r)) = canon p (fun r => y (1+r))) :
    x = y := StageZero.short_inj C.base (C.sub hx) (C.sub hy) len block

variable [DecidableEq V]

def ret (C : Book E T) (w : V → Nat) (v : V) (k : Nat) : mat V :=
  fun a b => sumN (C.words v k) (entry w k a b)

def part (W : Window E 2 k) (C : Book E T) (w : V → Nat)
    (v : V) (q i : Nat) : mat V :=
  fun a b => sumN (C.words v k) (portion W w v q i a b)

structure Split (E : V → V → Prop) (w : V → Nat) (T i p q : Nat) (v a b : V)
    (x : Nat → V) (cost : Nat) : Prop extends Facts E w 2 i p q v a b x cost where
  bl : Loose (fun r => x (i+r)) p T
  rl : Loose (trim x i p) q T

theorem facts {W : Window E 2 (p+q)} {w : V → Nat} {a b : V} (C : Book E T)
    (hx : x ∈ C.words v (p+q)) (h : portion W w v q i a b x ≠ 0) :
    Split E w T i p q v a b x (portion W w v q i a b x) := by
  have z := StageZero.facts C.base (C.sub hx) h
  have rt : route W v x = (q,i) := Classical.byContradiction (fun hn => h (if_neg hn))
  simp only [route,dif_pos z.val] at rt
  generalize pickCut W.ir W.g W.ht W.hk W.absent z.val = u at rt
  obtain ⟨j,d,e,len,_,hi,lng,_⟩ := u
  simp only [Prod.mk.injEq] at rt
  obtain ⟨rfl,rfl⟩ := rt
  have dp : d=p := by omega
  subst d
  have l := ((C.mem _ _ _).mp hx).2
  exact ⟨z,loose_block l rfl hi,loose_trim l rfl lng⟩

end
end StageZero.LegalRec

end


/-! ## LegalRecFill -/
section

/-!
The endpoint and filling estimates of Equation (3) on the restricted
catalogue. The proofs adapt End, Boundary, Interior and Exceptional.
All words are canonical, including both pieces of a nonzero summand.
An interior insertion pays two incoming/outgoing turns while the
reduced list pays one. The root is left free as in the original proof.
-/
namespace StageZero.LegalRec
noncomputable section
variable {V : Type} {T : Nat}
private theorem support_one {xs : List V} {z : V} (nd : xs.Nodup) (mem : z ∈ xs)
    (f : V → Nat) (vanish : ∀ i, i ≠ z → f i = 0) : sumN xs f = f z := by
  induction xs with
  | nil => simp at mem
  | cons i xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    rw [sn_cons]
    rcases List.mem_cons.mp mem with h|h
    · subst i
      have hz : sumN xs f = 0 := by
        rw [sn_congr (g := fun _ => 0)
          (fun j hj => vanish j (fun e => hn (e ▸ hj))), sn_zero]
      rw [hz, Nat.add_zero]
    · have ne : i ≠ z := fun e => hn (e ▸ h)
      rw [vanish i ne, Nat.zero_add, ih ht h]

variable [DecidableEq V] {E : V → V → Prop} (F : Frame E) (C : Book E T)
  (v a b : V) {p q : Nat}

omit [DecidableEq V] in
theorem end_mem (hp : 0 < p) {x : Nat → V} (h : x ∈ C.words v p) :
    x 1 ∈ F.nbr v ∧ x (p-1) ∈ F.nbr v := by
  exact StageZero.end_mem F C.base v hp (C.sub h)

theorem ret_row (hp : 0 < p) (f : V → Nat) :
    sumN (F.nbr v) (fun j => ret C F.w v p a j * f j) =
    sumN (C.words v p) (fun x =>
      if x 1 = a then wt F.w x p * f (x (p-1)) else 0) := by
  simp only [ret, ← sn_mul]
  rw [sn_swap (F.nbr v) (C.words v p)
    (fun j x => entry F.w p a j x * f j)]
  apply sn_congr
  intro x hx
  rw [support_one (F.nd v) (end_mem F C v hp hx).2]
  · by_cases e : x 1 = a <;> simp [entry, e]
  · intro j hj
    simp [entry, Ne.symm hj]

theorem ret_col (hp : 0 < p) (f : V → Nat) :
    sumN (F.nbr v) (fun i => f i * ret C F.w v p i b) =
    sumN (C.words v p) (fun x =>
      if x (p-1) = b then f (x 1) * wt F.w x p else 0) := by
  simp only [ret, ← mul_sn]
  rw [sn_swap (F.nbr v) (C.words v p)
    (fun i x => f i * entry F.w p i b x)]
  apply sn_congr
  intro x hx
  rw [support_one (F.nd v) (end_mem F C v hp hx).1]
  · by_cases e : x (p-1) = b <;> simp [entry, e]
  · intro i hi
    simp [entry, Ne.symm hi]

theorem ends (hp : 0 < p) (hq : 0 < q) :
    sumN (C.words v p) (fun x => sumN (C.words v q) (fun y =>
      if x 1 = a ∧ x (p-1) ≠ y 1 ∧ y (q-1) = b
      then wt F.w x p * wt F.w y q * F.w v else 0)) =
    mult (F.nbr v) (mult (F.nbr v) (ret C F.w v p) (turn (F.w v)))
      (ret C F.w v q) a b := by
  let g := fun (x : Nat → V) (i : V) =>
    if x 1 = a then wt F.w x p * turn (F.w v) (x (p-1)) i else 0
  symm
  calc
    _ = sumN (F.nbr v) (fun i =>
          sumN (C.words v p) (fun x => g x i * ret C F.w v q i b)) := by
        unfold mult
        apply sn_congr
        intro i _
        rw [sn_mul, ret_row F C v a hp (fun j => turn (F.w v) j i)]
    _ = sumN (C.words v p) (fun x =>
          sumN (F.nbr v) (fun i => g x i * ret C F.w v q i b)) :=
        sn_swap _ _ (fun i x => g x i * ret C F.w v q i b)
    _ = _ := by
        apply sn_congr
        intro x _
        rw [ret_col F C v b hq (g x)]
        apply sn_congr
        intro y _
        by_cases ha : x 1 = a <;> by_cases he : x (p-1) = y 1 <;>
          by_cases hb : y (q-1) = b <;>
          simp [g, turn, ha, he, hb, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem middle (hp : 0 < p) :
    sumN (C.words v p) (fun x =>
      if a ≠ x 1 ∧ x (p-1) ≠ b then wt F.w x p * F.w v * F.w v else 0) =
    sumN (F.nbr v) (fun i => sumN (F.nbr v) (fun j =>
      turn (F.w v) a i * ret C F.w v p i j * turn (F.w v) j b)) := by
  let g := fun (i : V) (x : Nat → V) =>
    turn (F.w v) a i *
      (if x 1 = i then wt F.w x p * turn (F.w v) (x (p-1)) b else 0)
  symm
  calc
    _ = sumN (F.nbr v) (fun i => sumN (C.words v p) (g i)) := by
        apply sn_congr
        intro i _
        simp only [g, Nat.mul_assoc, mul_sn]
        rw [ret_row F C v i hp (fun j => turn (F.w v) j b)]
    _ = sumN (C.words v p) (fun x => sumN (F.nbr v) (fun i => g i x)) :=
        sn_swap _ _ g
    _ = _ := by
        apply sn_congr
        intro x hx
        rw [support_one (F.nd v) (end_mem F C v hp hx).1]
        · by_cases ha : a = x 1 <;> by_cases hb : x (p-1) = b <;>
            simp [g, turn, ha, hb, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        · intro i hi
          simp [g, Ne.symm hi]


variable {i L R k : Nat}
def link (p q : Nat) : mat V :=
  mult (F.nbr v) (mult (F.nbr v) (ret C F.w v p) (turn (F.w v))) (ret C F.w v q)

theorem left_charge (W : Window E 2 (p+q)) (hp : 0 < p) (hq : 2 < q) :
    part W C F.w v q 0 a b ≤ link F C v p q a b := by
  unfold link part
  rw [← ends F C v a b hp (show 0 < q by omega)]
  apply charge (C.nd v (p+q)) (C.words v p) (fun _ => C.words v q) _ _
    (fun x => canon p (fun r => x (0+r))) (fun x => canon q (trim x 0 p))
  · intro x hx h
    have z := facts C hx h
    have e := z.val.2.2.1
    have m := canon_mem C z.block z.bl
    rw [e] at m
    refine ⟨m,canon_mem C (z.rest hq) z.rl,?_⟩
    rw [canon_eval _ (show 1 ≤ p by omega),canon_eval _ (show p-1 ≤ p by omega),
        canon_eval _ (show 1 ≤ q by omega), canon_eval _ (show q-1 ≤ q by omega),
        if_pos ⟨z.first,turn_out hp (by omega : 0 < q) z.val.2.1,
          (trim_last (by omega : 0 < q) z.eq).trans z.last⟩,wt_can,wt_can,z.weight,e]
    exact Nat.le_refl _
  · intro x hx y hy h1 h2
    exact cut_inj C hx hy rfl (Nat.zero_le q) h1 h2

theorem right_charge (W : Window E 2 (p+q)) (hp : 0 < p) (hq : 2 < q) :
    part W C F.w v q q a b ≤ link F C v q p a b := by
  unfold link part
  rw [← ends F C v a b (show 0 < q by omega) hp]
  apply charge (C.nd v (p+q)) (C.words v q) (fun _ => C.words v p) _ _
    (fun x => canon q (trim x q p)) (fun x => canon p (fun r => x (q+r)))
  · intro x hx h
    have z := facts C hx h
    have e : x q = v := z.eq.trans (by rw [Nat.add_comm];exact z.val.2.2.2)
    have m := canon_mem C z.block z.bl
    rw [e] at m
    refine ⟨canon_mem C (z.rest hq) z.rl,m,?_⟩
    rw [canon_eval _ (show 1 ≤ q by omega),canon_eval _ (show q-1 ≤ q by omega),
        canon_eval _ (show 1 ≤ p by omega), canon_eval _ (show p-1 ≤ p by omega),
        if_pos ⟨(trim_first (by omega : 0 < q)).trans z.first,
          turn_in hp (by omega : 0 < q) (Nat.le_refl q) z.val.2.1,
          (block_last x q hp).trans z.last⟩,wt_can,wt_can,z.weight,e,Nat.mul_comm (wt _ _ p)]
    exact Nat.le_refl _
  · intro x hx y hy h1 h2
    exact cut_inj C hx hy rfl (Nat.le_refl q) h2 h1

theorem link_bound {L R U : Nat} (hp : Bound (F.nbr v) (ret C F.w v p) L R)
    (hq : Bound (F.nbr v) (ret C F.w v q) L U) :
    Bound (F.nbr v) (link F C v p q) (L*L) (R*F.D*U) := by
  have h := (hp.comp (turn_bound (F.nd v) (F.degree_le v))).comp hq
  rw [Nat.mul_one] at h
  exact h

theorem insert_bound (hp : 0 < p) (h : Bound (F.nbr v) (ret C F.w v p) L R)
    (ha : a ∈ F.nbr v) (hb : b ∈ F.nbr v) :
    L * sumN (C.words v p) (insertCost F v a b p) ≤ R*F.D := by
  apply Nat.le_of_mul_le_mul_right _ (F.weight_pos v)
  rw [Nat.mul_assoc,← sn_mul]
  have u := filling h (F.nd v) (F.degree_le v) ha hb
  rw [← middle F C v a b hp] at u
  apply Nat.le_trans _ u
  apply Nat.mul_le_mul_left
  apply sn_le
  intro x _
  unfold insertCost
  split <;> simp

theorem inner_charge (W : Window E 2 (p+q)) (hp : 0 < p) (hq : 2 < q)
    (hi : 0 < i) (hj : i < q) :
    part W C F.w v q i a b ≤ sumN (C.words v q) (fun y =>
      sumN (C.words (y i) p) (joinCost F a b p q i y)) := by
  unfold part
  apply charge (C.nd v (p+q)) (C.words v q) (fun y => C.words (y i) p) _ _
    (fun x => canon q (trim x i p)) (fun x => canon p (fun r => x (i+r)))
  · intro x hx h
    have z := facts C hx h
    refine ⟨canon_mem C (z.rest hq) z.rl,?_,?_⟩
    · rw [canon_eval _ (show i ≤ q by omega),trim_left (Nat.le_refl i)]
      exact canon_mem C z.block z.bl
    unfold joinCost entry insertCost
    rw [canon_eval _ (show 1 ≤ q by omega),canon_eval _ (show q-1 ≤ q by omega),
      if_pos ⟨(trim_first hi).trans z.first,(trim_last hj z.eq).trans z.last⟩,
      canon_eval _ (show i-1 ≤ q by omega),canon_eval _ (show i+1 ≤ q by omega),
      canon_eval _ (show 1 ≤ p by omega),canon_eval _ (show p-1 ≤ p by omega),
      if_pos ⟨turn_in hp hi (by omega) z.val.2.1,turn_out hp hj z.val.2.1⟩,
      canon_eval _ (show i ≤ q by omega),trim_left (Nat.le_refl i),wt_can,wt_can,z.weight]
    exact Nat.le_of_eq (by ac_rfl)
  · intro x hx y hy h1 h2
    exact cut_inj C hx hy rfl (Nat.le_of_lt hj) h2 h1

theorem inner_dom (W : Window E 2 (p+q)) (hp : 0 < p) (hq : 2 < q)
    (hi : 0 < i) (hj : i < q)
    (B : ∀ u, Bound (F.nbr u) (ret C F.w u p) L R) :
    L * part W C F.w v q i a b ≤ R*F.D * ret C F.w v q a b := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (inner_charge F C v a b W hp hq hi hj))
  unfold ret
  rw [← mul_sn,← mul_sn]
  apply sn_le
  intro y hy
  have val := ((C.mem _ _ _).mp hy).1.1
  have back : y (i-1) ∈ F.nbr (y i) := by
    apply (F.mem _ _).mpr
    apply F.symm
    have hw := val.1 (i-1) (by omega)
    rwa [show i-1+1=i by omega] at hw
  have fwd := (F.mem _ _).mpr (val.1 i hj)
  have h := insert_bound F C _ _ _ hp (B (y i)) back fwd
  unfold joinCost
  rw [mul_sn,Nat.mul_left_comm,Nat.mul_comm (R*F.D)]
  exact Nat.mul_le_mul_left _ h
theorem short_charge (W : Window E 2 (p+2)) (hp : 0 < p) :
    part W C F.w v 2 1 a b ≤
      if a = b then sumN (C.words a p) (insertCost F a v v p) * F.w a else 0 := by
  by_cases e : a = b
  · subst b
    rw [if_pos rfl,← sn_mul]
    let g := fun y (_ : Unit) => insertCost F a v v p y * F.w a
    have h : part W C F.w v 2 1 a a ≤
        sumN (C.words a p) (fun y => sumN [()] (g y)) := by
      unfold part
      apply charge (C.nd v (p+2)) (C.words a p) (fun _ => [()]) _ g
        (fun x => canon p (fun r => x (1+r))) (fun _ => ())
      · intro x hx hx'
        have z := facts C hx hx'
        have m := canon_mem C z.block z.bl
        rw [z.first] at m
        refine ⟨m,by simp,?_⟩
        have u : trim x 1 p 0 = v := (trim_left (Nat.zero_le _)).trans z.val.2.2.1
        have w : trim x 1 p 2 = v := by
          rw [trim_right z.eq (by decide : 1 ≤ 2), Nat.add_comm]
          exact z.val.2.2.2
        have d := turn_in hp (by decide : 0 < 1) (by decide : 1 ≤ 2) z.val.2.1
        have f := turn_out hp (by decide : 1 < 2) z.val.2.1
        change trim x 1 p 0 ≠ x (1+1) at d
        rw [u] at d
        rw [w] at f
        unfold g insertCost
        rw [canon_eval _ (show 1 ≤ p by omega),canon_eval _ (show p-1 ≤ p by omega),
            if_pos ⟨d,f⟩,wt_can,z.weight,wt_two,trim_first (by decide : 0 < 1),z.first]
        exact Nat.le_refl _
      · intro x hx y hy h1 _
        exact short_inj C hx hy rfl h1
    simpa only [g,sn_cons,sn_nil,Nat.add_zero] using h
  · rw [if_neg e]
    unfold part
    apply Nat.le_of_eq
    apply Eq.trans _ (sn_zero (C.words v (p+2)))
    apply sn_congr
    intro x hx
    apply Classical.byContradiction
    intro h
    have z := facts C hx h
    have r : x 1 = x (p+2-1) := z.eq.trans (by rw [show p+2-1=1+p by omega])
    exact e (z.first.symm.trans (r.trans z.last))

theorem short_dom (W : Window E 2 (p+2)) (hp : 0 < p)
    (B : ∀ u, Bound (F.nbr u) (ret C F.w u p) L R) (ha : a ∈ F.nbr v) :
    2*L * part W C F.w v 2 1 a b ≤ if a = b then R*F.D*F.D else 0 := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (short_charge F C v a b W hp))
  by_cases e : a = b
  · rw [if_pos e,if_pos e]
    have hv := (F.mem _ _).mpr (F.symm ((F.mem _ _).mp ha))
    have h := insert_bound F C a v v hp (B a) hv hv
    apply Nat.le_trans _ (Nat.mul_le_mul h (F.two_le a))
    exact Nat.le_of_eq (by ac_rfl)
  · simp [e]

theorem short_bound (W : Window E 2 (p+2)) (hp : 0 < p)
    (B : ∀ u, Bound (F.nbr u) (ret C F.w u p) L R) :
    Bound (F.nbr v) (part W C F.w v 2 1) (2*L) (R*F.D*F.D) := by
  have h : Bound (F.nbr v) (fun a b => if a = b then R*F.D*F.D else 0) 1 (R*F.D*F.D) :=
    Bound.diag (d := fun _ => R*F.D*F.D) (F.nd v) (by simp)
  have g := Bound.of_le (A := fun a b => 2*L*part W C F.w v 2 1 a b)
    (fun a ha b _ => short_dom F C v a b W hp B ha) h
  simpa only [Nat.mul_one] using Bound.pull (A := part W C F.w v 2 1) g

theorem place_bound {U : Nat} (W : Window E 2 (p+q)) (hp : 0 < p)
    (hq : 2 < q) (hi : i ≤ q)
    (B : ∀ u, Bound (F.nbr u) (ret C F.w u p) L R)
    (H : Bound (F.nbr v) (ret C F.w v q) L U) :
    Bound (F.nbr v) (part W C F.w v q i) (L*L) (R*F.D*U) := by
  by_cases z : i=0
  · subst i
    exact Bound.of_le (fun a _ b _ => left_charge F C v a b W hp hq)
      (link_bound F C v (B v) H)
  by_cases e : i=q
  · subst i
    rw [show R*F.D*U=U*F.D*R by ac_rfl]
    exact Bound.of_le (fun a _ b _ => right_charge F C v a b W hp hq)
      (link_bound F C v H (B v))
  exact Bound.pull (Bound.of_le (fun a _ b _ =>
    inner_dom F C v a b W hp hq (by omega : 0 < i) (by omega) B) (H.scale (R*F.D)))

def Control (L : Nat) (r : Nat → Nat) (k : Nat) :=
  ∀ u, Bound (F.nbr u) (ret C F.w u k) L (r k * F.D^(k-1))

theorem scaled_short (W : Window E 2 k) (r : Nat → Nat)
    (h : Control F C L r (k-2)) :
    Bound (F.nbr v) (part W C F.w v 2 1) (2*L*L) (L*r (k-2)*F.D^(k-1)) := by
  have ht := W.ht
  have hk := W.hk
  obtain ⟨p,hp,e⟩ : ∃ p, 0 < p ∧ k=p+2 := ⟨k-2,by omega,by omega⟩
  subst k
  simp only [Nat.add_sub_cancel] at h ⊢
  have b := (short_bound F C v W hp h).rescale L
  rw [show L*(2*L)=2*L*L by ac_rfl] at b
  rw [show p+2-1=p-1+1+1 by omega,Nat.pow_succ,Nat.pow_succ]
  simpa only [Nat.mul_assoc] using b


end
end StageZero.LegalRec

end


/-! ## LegalRecSum -/
section

/-!
The same single chosen route is used for every entry of a word.
The two-edge remainder has one placement. Short cycles have q-1.
A complement longer than T has at most q+1.
-/
namespace StageZero.LegalRec
noncomputable section
variable {V : Type} {E : V → V → Prop} {x : Nat → V} {v : V}
    {k T i p q L : Nat}

def small (T : Nat) := (List.range (T+1)).filter (fun q => decide (2 < q))
def inside (q : Nat) := (List.range (q-1)).map Nat.succ

theorem mem_small : q ∈ small T ↔ 2 < q ∧ q ≤ T := by
  simp only [small,List.mem_filter,List.mem_range,decide_eq_true_eq]
  omega

theorem mem_inside : i ∈ inside q ↔ 0 < i ∧ i < q := by
  simp only [inside,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨j,h,rfl⟩
    omega
  · intro h
    exact ⟨i-1,by omega,by omega⟩

private theorem select_pair {ds : List Nat} {f : Nat → List Nat}
    (nd : ds.Nodup) (nf : ∀ d, (f d).Nodup)
    (q i c : Nat) :
    sumN ds (fun d => sumN (f d)
      (fun j => if (q,i) = (d,j) then c else 0)) =
        if q ∈ ds then (if i ∈ f q then c else 0) else 0 := by
  refine Eq.trans ?_ (sn_select nd q (fun d => if i ∈ f d then c else 0))
  apply sn_congr
  intro d _
  by_cases e : q = d
  · subst d
    simpa using (sn_select (nf q) i (fun _ => c))
  · simp [e]

theorem route_sum (W : Window E 2 k) (ht : 2 ≤ T) (h : Valid E v k x)
    (l : Loose x k T) (c : Nat) :
    c = (if route W v x = (2,1) then c else 0) +
      sumN (small T) (fun d => sumN (inside d)
        (fun j => if route W v x = (d,j) then c else 0)) +
      sumN (lengths T k) (fun d => sumN (List.range (d+1))
        (fun j => if route W v x = (d,j) then c else 0)) := by
  let u := pickCut W.ir W.g W.ht W.hk W.absent h
  have er : route W v x = (u.q,u.i) := by simp only [route,dif_pos h]; rfl
  have nd : (small T).Nodup := List.Pairwise.filter _ List.nodup_range
  have aux : ∀ ds : List Nat, ds.Nodup → (ds.map Nat.succ).Nodup := by
    intro ds
    induction ds with
    | nil => simp
    | cons d ds ih =>
      intro hd
      obtain ⟨hn,nd'⟩ := List.nodup_cons.mp hd
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih nd'⟩
      intro he
      obtain ⟨j,hj,e⟩ := List.mem_map.mp he
      exact hn (Nat.succ.inj e ▸ hj)
  have ni : ∀ d, (inside d).Nodup := fun _ => aux _ List.nodup_range
  have nl : (lengths T k).Nodup := List.Pairwise.filter _ List.nodup_range
  rw [er,select_pair nd ni,select_pair nl (f := fun d => List.range (d+1))
    (fun _ => List.nodup_range)]
  simp only [mem_small,mem_inside,len_mem,List.mem_range]
  obtain ⟨hp,hi,alt⟩ := legal_places l (h.2.2.1.trans h.2.2.2.symm) u.len u.longest
  have len := u.len
  rcases u.alt with h2|hl
  · simp [h2.1,h2.2,show ¬T<2 by omega]
  · have := hl.1
    by_cases hlq : T < u.q
    · simp [show u.q ≠ 2 by omega, hlq,show ¬u.q ≤ T by omega,
        show T < k-u.q by omega,show u.i < u.q+1 by omega]
    · have z := alt.resolve_left hlq
      simp [show u.q ≠ 2 by omega,hlq,show u.q ≤ T by omega,hl.1,z.1,z.2]

variable [DecidableEq V]

theorem partition (W : Window E 2 k) (ht : 2 ≤ T) (C : Book E T)
    (w : V → Nat) (v a b : V) :
    ret C w v k a b = part W C w v 2 1 a b +
      sumN (small T) (fun q => sumN (inside q) (fun i => part W C w v q i a b)) +
      sumN (lengths T k) (fun q => sumN (List.range (q+1)) (fun i => part W C w v q i a b)) := by
  unfold ret part
  conv =>
    rhs
    arg 1
    arg 2
    arg 2
    ext q
    rw [sn_swap (inside q) (C.words v k)]
  conv =>
    rhs
    arg 2
    arg 2
    ext q
    rw [sn_swap (List.range (q+1)) (C.words v k)]
  rw [sn_swap (small T) (C.words v k),sn_swap (lengths T k) (C.words v k),
    ← sn_add,← sn_add]
  apply sn_congr
  intro y hy
  have z := (C.mem _ _ _).mp hy
  exact route_sum W ht z.1.1 z.2 _

variable (F : Frame E) (C : Book E T) (v : V)

theorem scaled (W : Window E 2 k) (r : Nat → Nat)
    (hq : 2 < q) (hu : q < k) (is : List Nat) (hi : ∀ i, i ∈ is → i ≤ q)
    (h : Control F C L r (k-q)) (g : Control F C L r q) :
    Bound (F.nbr v)
      (fun a b => sumN is (fun j => part W C F.w v q j a b))
      (2*L*L) (2*(is.length*r (k-q)*r q)*F.D^(k-1)) := by
  obtain ⟨p,hp,e⟩ : ∃ p, 0 < p ∧ k=p+q := ⟨k-q,by omega,by omega⟩
  subst k
  simp only [Nat.add_sub_cancel] at h ⊢
  have b := (Bound.sum is (part W C F.w v q)
    (fun _ => r p*F.D^(p-1)*F.D*(r q*F.D^(q-1)))
    (fun j hj => place_bound F C v W hp hq (hi j hj) h (g v))).rescale 2
  rw [sn_const, ← Nat.mul_assoc 2 L L] at b
  rw [show p+q-1=(p-1+1)+(q-1) by omega, Nat.pow_add,Nat.pow_succ]
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using b

def num (T k L : Nat) (r : Nat → Nat) :=
  L*r (k-2) + 2*sumN (small T) (fun q => (q-1)*r (k-q)*r q) +
    2*sumN (lengths T k) (fun q => (q+1)*r (k-q)*r q)

theorem transfer (W : Window E 2 k) (ht : 2 ≤ T) (hk : 2*T < k) (r : Nat → Nat)
    (h : ∀ j, 2 < j → j < k → Control F C L r j) :
    Bound (F.nbr v) (ret C F.w v k) (2*L*L) (num T k L r * F.D^(k-1)) := by
  have sh := scaled_short F C v W r (h _ (by omega) (by omega))
  have sm := Bound.sum (xs := F.nbr v) (L := 2*L*L) (small T)
    (fun q a b => sumN (inside q) (fun j => part W C F.w v q j a b))
    (fun q => 2*((q-1)*r (k-q)*r q)*F.D^(k-1)) (by
      intro q hq
      have := mem_small.mp hq
      have b := scaled F C v W r this.1 (by omega) (inside q)
        (fun _ hj => Nat.le_of_lt (mem_inside.mp hj).2)
        (h _ (by omega) (by omega)) (h _ (by omega) (by omega))
      simpa only [inside,List.length_map,List.length_range] using b)
  have lo := Bound.sum (xs := F.nbr v) (L := 2*L*L) (lengths T k)
    (fun q a b => sumN (List.range (q+1)) (fun j => part W C F.w v q j a b))
    (fun q => 2*((q+1)*r (k-q)*r q)*F.D^(k-1)) (by
      intro q hq
      have := len_mem.mp hq
      have b := scaled F C v W r (by omega : 2 < q) (by omega) (List.range (q+1))
        (fun _ hj => Nat.le_of_lt_succ (List.mem_range.mp hj))
        (h _ (by omega) (by omega)) (h _ (by omega) (by omega))
      simpa only [List.length_range] using b)
  rw [sn_mul,mul_sn] at sm lo
  rw [num,Nat.add_mul,Nat.add_mul]
  exact Bound.of_le (fun a _ b _ => Nat.le_of_eq (partition W ht C F.w v a b)) ((sh.add sm).add lo)

end
end StageZero.LegalRec

end


/-! ## PathWeights -/
section

/-!
Open nonbacktracking words. The catalogue extends Words and the
prefix proof extends Power to an arbitrary last directed edge.
There is no transition at either endpoint.
-/
namespace StageZero.Path
open Classical

variable {V : Type} {E : V → V → Prop} {x y : Nat → V} {v : V} {k t r : Nat}

def Valid (E : V → V → Prop) (v : V) (k : Nat) (x : Nat → V) : Prop :=
  Walk E x k ∧ NB x k ∧ x 0 = v

theorem Valid.canon_valid (h : Valid E v k x) : Valid E v k (canon k x) := by
  refine ⟨?_, ?_, (canon_eval x (Nat.zero_le k)).trans h.2.2⟩
  · intro i hi
    rw [canon_eval x (by omega : i ≤ k), canon_eval x (by omega : i+1 ≤ k)]
    exact h.1 i hi
  · intro i hi
    rw [canon_eval x (by omega : i ≤ k), canon_eval x hi]
    exact h.2.1 i hi

structure Catalog (E : V → V → Prop) where
  words : V → Nat → List (Nat → V)
  nd : ∀ v k, (words v k).Nodup
  mem : ∀ v k x, x ∈ words v k ↔ Valid E v k x ∧ canon k x = x

theorem canon_mem (C : Catalog E) (h : Valid E v k x) : canon k x ∈ C.words v k :=
  (C.mem _ _ _).mpr ⟨h.canon_valid, canon_idem k x⟩

theorem word_ext (C : Catalog E) (hx : x ∈ C.words v k) (hy : y ∈ C.words v k)
    (h : ∀ r, r ≤ k → x r = y r) : x = y := by
  rw [← ((C.mem _ _ _).mp hx).2, ← ((C.mem _ _ _).mp hy).2]
  funext i
  exact h _ (Nat.min_le_right i k)

private theorem wordCoverPathWeights (xs : List V) (all : ∀ v, v ∈ xs) (k : Nat) :
    ∃ ys : List (Nat → V), ∀ x : Nat → V, canon k x ∈ ys := by
  induction k with
  | zero =>
    refine ⟨xs.map (fun v _ => v), fun x => List.mem_map.mpr ⟨x 0, all _, ?_⟩⟩
    funext i
    simp [canon]
  | succ k ih =>
    obtain ⟨ys, hy⟩ := ih
    refine ⟨ys.flatMap (fun y => xs.map (fun v i => if i ≤ k then y i else v)), ?_⟩
    intro x
    refine List.mem_flatMap.mpr ⟨canon k x, hy x,
      List.mem_map.mpr ⟨x (k+1), all _, ?_⟩⟩
    funext i
    by_cases hi : i ≤ k
    · rw [if_pos hi, canon_eval x hi, canon_eval x (by omega : i ≤ k+1)]
    · rw [if_neg hi, canon, Nat.min_eq_right (by omega : k+1 ≤ i)]

private theorem selectOnce {A : Type} (p : A → Prop) (xs : List A) :
    ∃ ys : List A, ys.Nodup ∧ ∀ a, a ∈ ys ↔ a ∈ xs ∧ p a := by
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons x xs ih =>
    obtain ⟨ys, nd, h⟩ := ih
    by_cases ok : p x ∧ x ∉ ys
    · refine ⟨x :: ys, List.nodup_cons.mpr ⟨ok.2, nd⟩, ?_⟩
      intro a
      by_cases eq : a = x
      · simp [eq,ok.1]
      · simp [eq,h]
    · refine ⟨ys, nd, ?_⟩
      intro a
      by_cases eq : a = x
      · subst a
        constructor
        · exact fun ha => ⟨by simp, ((h _).mp ha).2⟩
        · exact fun ha => Classical.byContradiction (fun hn => ok ⟨ha.2, hn⟩)
      · simp [eq,h]

private theorem wordList (E : V → V → Prop) (xs : List V) (all : ∀ v, v ∈ xs)
    (v : V) (k : Nat) :
    ∃ ys : List (Nat → V), ys.Nodup ∧ ∀ x, x ∈ ys ↔ Valid E v k x ∧ canon k x = x := by
  obtain ⟨ws, hw⟩ := wordCoverPathWeights xs all k
  obtain ⟨ys, nd, h⟩ := selectOnce (fun x => Valid E v k x ∧ canon k x = x) ws
  refine ⟨ys, nd, ?_⟩
  intro x
  rw [h]
  exact ⟨fun a => a.2, fun a => ⟨a.2 ▸ hw x, a⟩⟩

noncomputable def catalog (E : V → V → Prop) (xs : List V) (all : ∀ v, v ∈ xs) :
    Catalog E where
  words v k := Classical.choose (wordList E xs all v k)
  nd v k := (Classical.choose_spec (wordList E xs all v k)).1
  mem v k := (Classical.choose_spec (wordList E xs all v k)).2

noncomputable section
private theorem only_mem_sum {xs : List V} {a : V} {f : V → Nat}
    (nd : xs.Nodup) (ha : a ∈ xs)
    (hn : ∀ y, y ∈ xs → y ≠ a → f y = 0) :
    sumN xs f = f a := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    obtain ⟨hb, ht⟩ := List.nodup_cons.mp nd
    rw [sn_cons]
    rcases List.mem_cons.mp ha with h|h
    · subst b
      have h0 : sumN xs f = sumN xs (fun _ => 0) := by
        apply sn_congr
        intro y hy
        exact hn y (List.mem_cons_of_mem _ hy) (fun e => hb (e ▸ hy))
      rw [h0,sn_zero,Nat.add_zero]
    · rw [hn b (by simp) (fun e => hb (e.symm ▸ h)),Nat.zero_add]
      exact ih ht h (fun y hy => hn y (List.mem_cons_of_mem _ hy))

private theorem scatter {W : Type} {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (ys : List W) (sel : W → V) (f : W → Nat) :
    sumN ys f =
      sumN xs (fun z => sumN ys (fun y => if sel y = z then f y else 0)) := by
  rw [sn_swap]
  apply sn_congr
  intro y _
  rw [only_mem_sum nd (all (sel y)) (fun z _ ne => if_neg (Ne.symm ne)), if_pos rfl]

private def extend (x : Nat → V) (d : Nat) (z : V) (r : Nat) :=
  if r ≤ d then x r else z

private theorem extend_ok {x : Nat → V} {d : Nat} {z : V}
    (wx : Walk E x d) (nb : NB x d) (h : E (x d) z ∧ x (d-1) ≠ z) :
    Walk E (extend x d z) (d+1) ∧ NB (extend x d z) (d+1) := by
  constructor
  · intro r hr
    by_cases e : r = d
    · subst r
      simpa [extend,show ¬d+1 ≤ d by omega] using h.1
    simp only [extend, if_pos (by omega : r ≤ d),if_pos (by omega : r+1 ≤ d)]
    exact wx r (by omega)
  · intro r hr
    by_cases e : r+2 = d+1
    · rw [extend, extend, if_pos (by omega : r ≤ d),if_neg (by omega : ¬r+2 ≤ d),
        show r = d-1 by omega]
      exact h.2
    simp only [extend, if_pos (by omega : r ≤ d),if_pos (by omega : r+2 ≤ d)]
    exact nb r (by omega)

private def Match (x : Nat → V) (d k : Nat) (b : V × V) (y : Nat → V) :=
  (∀ r, r ≤ d → y r = x r) ∧ (y (k-1),y k) = b

private theorem extend_match {x y : Nat → V} {d k : Nat} {z : V} {b : V × V} :
    Match (extend x d z) (d+1) k b y ↔ y (d+1) = z ∧ Match x d k b y := by
  constructor
  · rintro ⟨h, hb⟩
    refine ⟨by simpa [extend,show ¬d+1 ≤ d by omega] using h (d+1) (by omega), ?_,hb⟩
    intro r hr
    simpa [extend,hr] using h r (by omega)
  · rintro ⟨hz,h,hb⟩
    refine ⟨?_,hb⟩
    intro r hr
    rcases Nat.eq_or_lt_of_le hr with e | l
    · rw [e]
      simpa [extend,show ¬d+1 ≤ d by omega] using hz
    · exact (h r (by omega)).trans (if_pos (by omega : r ≤ d)).symm

private theorem terminal_mass (C : Catalog E) (w : V → Nat) {xs : List V}
    {v : V} {b : V × V} {x : Nat → V} {d : Nat}
    (wx : Walk E x d) (nb : NB x d) (root : x 0 = v) :
    sumN (C.words v d) (fun y => if Match x d d b y then wt w y d else 0) =
    wt w x d * matPow xs (stepP E w) 0 (x (d-1), x d) b := by
  simp only [matPow]
  by_cases h : (x (d-1), x d) = b
  · have hx := canon_mem (x := x) (k := d) (v := v) C ⟨wx,nb,root⟩
    have hm : Match x d d b (canon d x) :=
      ⟨fun _ hr => canon_eval x hr, (Prod.ext (canon_eval x (by omega : d-1 ≤ d))
        (canon_eval x (Nat.le_refl d))).trans h⟩
    rw [if_pos h, Nat.mul_one]
    refine Eq.trans (only_mem_sum (C.nd v d) hx ?_) ?_
    · intro y hy ne
      apply if_neg
      intro eq
      apply ne
      apply word_ext C hy hx
      intro r hr
      exact (eq.1 r hr).trans (canon_eval x hr).symm
    · rw [if_pos hm]
      exact wt_congr w (fun _ hr => canon_eval x hr)
  · rw [if_neg h,Nat.mul_zero]
    refine Eq.trans ?_ (sn_zero (C.words v d))
    apply sn_congr
    intro y _
    apply if_neg
    intro eq
    exact h ((Prod.ext (eq.1 (d-1) (by omega)).symm
      (eq.1 d (by omega)).symm).trans eq.2)

private theorem prefix_mass (C : Catalog E) (w : V → Nat)
    {xs : List V} (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    {v : V} {b : V × V} {x : Nat → V} {d k : Nat}
    (n : Nat) (len : d+n = k) (hd : 0 < d)
    (wx : Walk E x d) (nb : NB x d) (root : x 0 = v) :
    sumN (C.words v k) (fun y => if Match x d k b y then wt w y k else 0) =
    wt w x d * matPow xs (stepP E w) n (x (d-1), x d) b := by
  induction n generalizing d x with
  | zero =>
    rw [Nat.add_zero] at len
    subst k
    exact terminal_mass C w wx nb root
  | succ n ih =>
    have he : E (x (d-1)) (x d) := by
      have h := wx (d-1) (by omega)
      rwa [show d-1+1 = d by omega] at h
    rw [step_power nd all w he, ← mul_sn,
      scatter nd all _ (fun (y : Nat → V) => y (d+1))]
    apply sn_congr
    intro z _
    by_cases h : E (x d) z ∧ x (d-1) ≠ z
    · rw [if_pos h]
      obtain ⟨wn,nn⟩ := extend_ok wx nb h
      have root' : extend x d z 0 = v := by simp [extend,root]
      have next := ih (x := extend x d z) (d := d+1) (by omega) (by omega) wn nn root'
      have wg : wt w (extend x d z) (d+1) = wt w x d * w (x d) := by
        rw [wt_succ w _ hd, wt_congr (x := extend x d z) (y := x) w
          (fun r hr => if_pos hr)]
        simp [extend]
      rw [wg, show d+1-1 = d by omega, show extend x d z d = x d by simp [extend],
        show extend x d z (d+1) = z by exact if_neg (by omega : ¬d+1 ≤ d), Nat.mul_assoc] at next
      refine Eq.trans ?_ next
      apply sn_congr
      intro y _
      by_cases e : y (d+1) = z <;> simp [extend_match,e]
    · rw [if_neg h, Nat.mul_zero]
      refine Eq.trans ?_ (sn_zero (C.words v k))
      apply sn_congr
      intro y hy
      by_cases e : y (d+1) = z
      · rw [if_pos e]
        apply if_neg
        intro m
        have valid := ((C.mem _ _ _).mp hy).1
        have hey := valid.1 d (by omega)
        have ney := valid.2.1 (d-1) (by omega)
        rw [m.1 d (by omega),e] at hey
        rw [m.1 (d-1) (by omega),show d-1+2 = d+1 by omega,e] at ney
        exact h ⟨hey,ney⟩
      · exact if_neg e

def ends (k : Nat) (a : V) (b : V × V) (x : Nat → V) : Prop :=
  x 1 = a ∧ (x (k-1),x k) = b

def full (C : Catalog E) (w : V → Nat) (k : Nat) : mat (V × V) :=
  fun i j => sumN (C.words i.1 k) (fun x => if ends k i.2 j x then wt w x k else 0)

theorem full_eq (C : Catalog E) (w : V → Nat)
    (xs : List V) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    {v a : V} {b : V × V} {k : Nat} (hk : 0 < k) (ha : E v a) :
    full C w k (v,a) b = matPow xs (stepP E w) (k-1) (v,a) b := by
  let x : Nat → V := fun r => if r = 0 then v else a
  have wx : Walk E x 1 := by
    intro i hi
    rw [show i = 0 by omega]
    exact ha
  have nb : NB x 1 := by intro i hi; omega
  have h := prefix_mass (v := v) (b := b) (k := k) C w nd all (k-1)
    (by omega : 1 + (k-1) = k) (by omega) wx nb rfl
  rw [wt_one,Nat.one_mul,show x (1-1) = v by rfl,show x 1 = a by rfl] at h
  refine Eq.trans ?_ h
  apply sn_congr
  intro y hy
  have root := ((C.mem _ _ _).mp hy).1.2.2
  have test : Match x 1 k b y ↔ y 1 = a ∧ (y (k-1),y k) = b := by
    constructor
    · exact fun hh => ⟨hh.1 1 (by omega),hh.2⟩
    · rintro ⟨e,ey⟩
      refine ⟨?_,ey⟩
      intro r hr
      rcases (show r=0 ∨ r=1 by omega) with e'|e' <;> subst r
      · exact root
      · exact e
  simp [ends, test]

end
end StageZero.Path

end


/-! ## Block -/
section

/-!
Signed integer form of the unperturbed block estimate, with all
denominators cleared. The underlying ordered-pair matrix has the
same zero padding on nonedges as stepP.
-/
namespace StageZero.Block

variable {V W : Type} {E : V → V → Prop}

/-- A signed finite sum. -/
def total (xs : List V) (x : V → Int) : Int := (xs.map x).sum

@[simp] theorem total_nil (x : V → Int) : total [] x = 0 := rfl
@[simp] theorem total_cons (a : V) (xs : List V) (x : V → Int) :
    total (a::xs) x = x a + total xs x := by simp [total]

theorem total_congr {xs : List V} {x y : V → Int}
    (h : ∀ i, i ∈ xs → x i = y i) : total xs x = total xs y := by
  unfold total
  rw [List.map_congr_left h]

theorem total_le {xs : List V} {x y : V → Int}
    (h : ∀ i, i ∈ xs → x i ≤ y i) : total xs x ≤ total xs y := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [total_cons, total_cons]
    exact Int.add_le_add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem total_const (xs : List V) (a : Int) :
    total xs (fun _ => a) = (xs.length : Int) * a := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp [ih, Int.add_mul, Int.add_comm]

theorem total_add (xs : List V) (x y : V → Int) :
    total xs (fun i => x i + y i) = total xs x + total xs y := by
  induction xs <;> simp_all [Int.add_assoc, Int.add_left_comm, Int.add_comm]

theorem total_sub (xs : List V) (x y : V → Int) :
    total xs (fun i => x i - y i) = total xs x - total xs y := by
  induction xs <;> simp_all <;> omega

theorem total_mul (xs : List V) (x : V → Int) (a : Int) :
    total xs (fun i => x i * a) = total xs x * a := by
  induction xs <;> simp_all [Int.add_mul]

theorem mul_total (a : Int) (xs : List V) (x : V → Int) :
    total xs (fun i => a * x i) = a * total xs x := by
  induction xs <;> simp_all [Int.mul_add]

theorem total_swap (xs : List V) (ys : List W) (x : V → W → Int) :
    total xs (fun i => total ys (x i)) = total ys (fun j => total xs (fun i => x i j)) := by
  induction xs <;> simp_all [total_add, total_const]

theorem square (a : Int) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  have hh : 0 ≤ -a := by omega
  simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using Int.mul_nonneg hh hh

theorem young (a b : Int) : a*b + b*a ≤ a*a + b*b := by
  have h := square (a-b)
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at h
  omega

def dot (xs : List V) (x y : V → Int) := total xs (fun i => x i * y i)

theorem dot_pos (xs : List V) (x : V → Int) : 0 ≤ dot xs x x := by
  have h := total_le (xs := xs) (fun i _ => square (x i))
  rw [total_const, Int.mul_zero] at h
  exact h

theorem squares (xs : List V) (x : V → Int) :
    total xs x * total xs x ≤ (xs.length : Int) * dot xs x x := by
  have h := total_le (xs := xs) (fun i _ =>
    total_le (xs := xs) (fun j _ => young (x i) (x j)))
  simp only [total_add, total_mul, mul_total, total_const, Int.mul_assoc] at h
  unfold dot
  omega

/-- The unscaled action (J-I)x. -/
def off (xs : List V) (x : V → Int) (i : V) := total xs x - x i

theorem off_dot (xs : List V) (x : V → Int) :
    dot xs x (off xs x) = total xs x * total xs x - dot xs x x := by
  simp only [dot, off, Int.mul_sub, total_sub, total_mul]

theorem off_square (xs : List V) (x : V → Int) :
    dot xs (off xs x) (off xs x) =
    (xs.length : Int) * (total xs x * total xs x) -
    (total xs x * total xs x + total xs x * total xs x) + dot xs x x := by
  simp only [dot, off, Int.sub_mul, Int.mul_sub, total_sub, total_mul, mul_total, total_const, Int.mul_assoc]
  omega

private theorem algebra (q d B H : Int) (hq : 2 ≤ q) (hd : d ≤ q+1)
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hs : B ≤ d*H) :
    2*(d*B - (B+B) + H) ≤ q*q*H + q*(B-H) ∧
    d*B - (B+B) + H ≤ q*q*H := by
  have hx : 0 ≤ (q+1)*H-B :=
    Int.sub_nonneg_of_le (Int.le_trans hs (Int.mul_le_mul_of_nonneg_right hd hH))
  have hy := Int.mul_nonneg (Int.sub_nonneg_of_le hd) hB
  have ha := Int.mul_nonneg (Int.sub_nonneg_of_le hq) hx
  have hb := Int.mul_nonneg (Int.sub_nonneg_of_le (show 1 ≤ q by omega)) hx
  simp only [Int.mul_sub, Int.sub_mul, Int.add_mul, Int.mul_add, Int.one_mul,
    Int.mul_one, Int.mul_assoc] at *
  omega

theorem block_ineq (xs : List V) (x : V → Int) (q : Int)
    (hq : 2 ≤ q) (hd : (xs.length : Int) ≤ q+1) :
    2 * dot xs (off xs x) (off xs x) ≤ q*q*dot xs x x + q*dot xs x (off xs x) ∧
    dot xs (off xs x) (off xs x) ≤ q*q*dot xs x x := by
  rw [off_square, off_dot]
  exact algebra _ _ _ _ hq hd (square _) (dot_pos _ _) (squares xs x)


/-- Applied to the outgoing edges at v, with weight D / q_v. -/
theorem scaled_block (F : Frame E) (v : V) (x : V → Int) :
    let xs := F.nbr v
    let y := fun i => (F.w v : Int) * off xs x i
    let D := (F.D : Int)
    2 * dot xs y y ≤ D*D*dot xs x x + D*dot xs x y ∧
    dot xs y y ≤ D*D*dot xs x x := by
  let xs := F.nbr v
  let q : Int := ↑(max 2 (xs.length-1))
  let w : Int := ↑(F.w v)
  have hq : 2 ≤ q := by unfold q; omega
  have hd : (xs.length : Int) ≤ q+1 := by unfold q; omega
  have hs : (F.D : Int) = q*w := by rw [← F.scale v, Int.ofNat_mul]
  have h := block_ineq xs x q hq hd
  have ha := Int.mul_le_mul_of_nonneg_left h.1 (square w)
  have hb := Int.mul_le_mul_of_nonneg_left h.2 (square w)
  have sq : dot xs (fun i => w*off xs x i) (fun i => w*off xs x i) =
      w*w*dot xs (off xs x) (off xs x) := by
    unfold dot
    rw [← mul_total]
    exact total_congr (fun _ _ => by simp only [Int.mul_assoc, Int.mul_left_comm])
  have cr : dot xs x (fun i => w*off xs x i) = w*dot xs x (off xs x) := by
    unfold dot
    rw [← mul_total]
    exact total_congr (fun _ _ => Int.mul_left_comm _ _ _)
  dsimp only
  rw [hs, sq, cr]
  rw [Int.mul_add] at ha
  simpa only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using And.intro ha hb

open Classical
noncomputable section

def outgoing (F : Frame E) : mat (V × V) :=
  fun (v,u) (y,z) => if v = y ∧ E v u ∧ E v z ∧ u ≠ z then F.w v else 0

theorem swap_twice (i : V × V) : i.swap.swap = i := rfl

/-- P = R S, with R acting by row reversal. -/
theorem step_eq_swap (F : Frame E) (i j : V × V) :
    stepP E F.w i j = outgoing F i.swap j := by
  obtain ⟨u,v⟩ := i
  obtain ⟨y,z⟩ := j
  have adj : E u v ↔ E v u := ⟨F.symm, F.symm⟩
  simp only [stepP, outgoing, Prod.swap, adj]

theorem symmetric (F : Frame E) (i j : V × V) :
    outgoing F i j = outgoing F j i := by
  obtain ⟨v,u⟩ := i
  obtain ⟨y,z⟩ := j
  by_cases h : v = y
  · subst y
    simp [outgoing, and_comm, and_left_comm, ne_comm]
  · simp [outgoing, h, Ne.symm h]

private theorem unique_term {xs : List V} {a : V}
    (nd : xs.Nodup) (ha : a ∈ xs) (x : V → Int)
    (hz : ∀ i, i ∈ xs → i ≠ a → x i = 0) :
    total xs x = x a := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    obtain ⟨bn, nt⟩ := List.nodup_cons.mp nd
    rw [total_cons]
    rcases List.mem_cons.mp ha with h | h
    · subst b
      have z : total xs x = total xs (fun _ => 0) := by
        exact total_congr (fun i hi => hz i (by simp [hi]) (fun he => bn (he ▸ hi)))
      rw [z, total_const, Int.mul_zero, Int.add_zero]
    · rw [hz b (by simp) (fun e => bn (e.symm ▸ h)), Int.zero_add]
      exact ih nt h (fun i hi => hz i (by simp [hi]))

theorem total_nbr (F : Frame E) {xs : List V} (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (v : V) (x : V → Int) :
    total xs (fun i => if E v i then x i else 0) = total (F.nbr v) x := by
  let f := fun i j => if i = j then x i else 0
  calc
    _ = total xs (fun i => total (F.nbr v) (f i)) := by
      apply total_congr
      intro i _
      by_cases h : E v i
      · rw [if_pos h,unique_term (F.nd v) ((F.mem _ _).mpr h) (f i)
          (fun j _ ne => if_neg (Ne.symm ne))]
        simp [f]
      · rw [if_neg h]
        have z : total (F.nbr v) (f i) = total (F.nbr v) (fun _ => 0) := by
          apply total_congr
          intro j hj
          exact if_neg (fun e : i = j => h (e.symm ▸ (F.mem v j).mp hj))
        rw [z,total_const,Int.mul_zero]
    _ = _ := by
      rw [total_swap xs (F.nbr v) f]
      apply total_congr
      intro j _
      rw [unique_term nd (all j) (fun i => f i j) (fun i _ ne => if_neg ne)]
      simp [f]


def applyPair (xs : List V) (M : mat (V × V)) (x : V × V → Int) (i : V × V) : Int :=
  total xs (fun y => total xs (fun z => (M i (y,z) : Int) * x (y,z)))

theorem apply_step (F : Frame E) (xs : List V) (x : V × V → Int) (i : V × V) :
    applyPair xs (stepP E F.w) x i = applyPair xs (outgoing F) x i.swap := by
  simp only [applyPair, step_eq_swap F]

theorem apply_off (F : Frame E) {xs : List V} (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (x : V × V → Int) {v u : V} (hu : u ∈ F.nbr v) :
    applyPair xs (outgoing F) x (v,u) =
      (F.w v : Int) * off (F.nbr v) (fun z => x (v,z)) u := by
  have adj := (F.mem _ _).mp hu
  let g := fun z => if u = z then 0 else x (v,z)
  let d := fun z => if u = z then x (v,z) else 0
  have diff : total (F.nbr v) g = off (F.nbr v) (fun z => x (v,z)) u := by
    have eq : total (F.nbr v) g = total (F.nbr v) (fun z => x (v,z) - d z) := by
      apply total_congr
      intro z _
      by_cases h : u = z <;> simp [g, d, h]
    rw [eq, total_sub, unique_term (F.nd v) hu d (fun j _ ne => if_neg (Ne.symm ne))]
    simp [d,off]
  unfold applyPair
  rw [unique_term nd (all v) _ (by
    intro y _ hy
    simp [outgoing, Ne.symm hy, total_const])]
  rw [← diff, ← total_nbr F nd all v g, ← mul_total]
  apply total_congr
  intro z _
  by_cases h : E v z <;> by_cases h' : u = z <;>
    simp [outgoing, g, adj, h, h']

/-- Inner product on directed edges alone. Nonedge coordinates play no role. -/
def edgeDot (F : Frame E) (xs : List V) (x y : V × V → Int) : Int :=
  total xs (fun v => dot (F.nbr v) (fun u => x (v,u)) (fun u => y (v,u)))

theorem swap_iso (F : Frame E) {xs : List V} (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (x y : V × V → Int) :
    edgeDot F xs (fun i => x i.swap) (fun i => y i.swap) = edgeDot F xs x y := by
  unfold edgeDot dot
  simp only [← total_nbr F nd all]
  rw [total_swap]
  apply total_congr
  intro v _
  apply total_congr
  intro u _
  have he : E u v ↔ E v u := ⟨F.symm, F.symm⟩
  simp only [he,Prod.swap]


def row (x : V × V → Int) (v u : V) := x (v,u)

theorem dot_congr {xs : List V} {x y a b : V → Int}
    (hx : ∀ i, i ∈ xs → x i = a i) (hy : ∀ i, i ∈ xs → y i = b i) :
    dot xs x y = dot xs a b := by
  unfold dot
  apply total_congr
  intro i hi
  rw [hx i hi,hy i hi]

private theorem row_forms (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (x : V × V → Int) (v : V) :
    let y := applyPair xs (outgoing F) x
    let D := (F.D : Int)
    let t := dot (F.nbr v) (row y v) (row y v)
    let s := dot (F.nbr v) (row x v) (row x v)
    2*t ≤ D*D*s + D*dot (F.nbr v) (row x v) (row y v) ∧ t ≤ D*D*s := by
  have h : ∀ u, u ∈ F.nbr v →
      row (applyPair xs (outgoing F) x) v u =
      (F.w v : Int) * off (F.nbr v) (row x v) u :=
    fun u hu => apply_off F nd all x hu
  dsimp only
  rw [dot_congr h h, dot_congr (fun _ _ => rfl) h]
  exact scaled_block F v (row x v)

/-- Equation (1) in signed integer quadratic form. S and P in the
    definitions on the left are D times their normalized versions. -/
theorem equation_one (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (x : V × V → Int) :
    let y := applyPair xs (outgoing F) x
    let z := applyPair xs (stepP E F.w) x
    let D := (F.D : Int)
    2 * edgeDot F xs y y ≤ D*D*edgeDot F xs x x + D*edgeDot F xs x y ∧
    edgeDot F xs z z ≤ D*D*edgeDot F xs x x := by
  have h := row_forms F nd all x
  have h1 := total_le (xs := xs) (fun v _ => (h v).1)
  have h2 := total_le (xs := xs) (fun v _ => (h v).2)
  simp only [total_add, mul_total] at h1 h2
  have eq : applyPair xs (stepP E F.w) x =
      fun i => applyPair xs (outgoing F) x i.swap := funext (apply_step F xs x)
  dsimp only
  rw [eq,swap_iso F nd all]
  exact ⟨h1,h2⟩

/-- Symmetry as an identity of signed integral bilinear forms. -/
theorem self_adjoint (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (x y : V × V → Int) :
    edgeDot F xs (applyPair xs (outgoing F) x) y =
    edgeDot F xs x (applyPair xs (outgoing F) y) := by
  apply total_congr
  intro v _
  have h (a : V × V → Int) : ∀ u, u ∈ F.nbr v →
      row (applyPair xs (outgoing F) a) v u =
      (F.w v : Int) * off (F.nbr v) (row a v) u :=
    fun u hu => apply_off F nd all a hu
  change dot (F.nbr v) (row (applyPair xs (outgoing F) x) v) (row y v) =
    dot (F.nbr v) (row x v) (row (applyPair xs (outgoing F) y) v)
  rw [dot_congr (h x) (fun _ _ => rfl), dot_congr (fun _ _ => rfl) (h y)]
  simp only [dot, off, Int.mul_assoc, Int.mul_left_comm _ (F.w v : Int),
    Int.mul_sub, Int.sub_mul, total_sub, mul_total, total_mul]

/-- Pairing the real and imaginary coordinates of Gaussian integers.
    For a real symmetric S this gives the real part of the Hermitian form. -/
theorem gaussian (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (x y : V × V → Int) :
    let S := applyPair xs (outgoing F)
    let P := applyPair xs (stepP E F.w)
    let D := (F.D : Int)
    let mass := edgeDot F xs x x + edgeDot F xs y y
    2 * (edgeDot F xs (S x) (S x) + edgeDot F xs (S y) (S y)) ≤
      D*D*mass + D*(edgeDot F xs x (S x) + edgeDot F xs y (S y)) ∧
    edgeDot F xs (P x) (P x) + edgeDot F xs (P y) (P y) ≤ D*D*mass := by
  have a := equation_one F nd all x
  have b := equation_one F nd all y
  dsimp only
  simp only [Int.mul_add]
  omega

/-- In the formulas below, a + ib is the numerator for the scaled matrix
    D P. Thus (a + ib)/(L D) is the candidate normalized eigenvalue. -/
private theorem rot_mass (a b L u v s t : Int)
    (hr : L*s = a*u - b*v) (hi : L*t = b*u + a*v) :
    L*L*(s*s + t*t) = (a*a+b*b)*(u*u+v*v) := by
  calc
    _ = L*s*(L*s) + L*t*(L*t) := by
      simp only [Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = _ := by
      rw [hr, hi]
      simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub,
        Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      omega

theorem edge_congr (F : Frame E) (xs : List V) {x y : V × V → Int}
    (h : ∀ v u, E v u → x (v,u) = y (v,u)) :
    total xs (fun v => total (F.nbr v) (fun u => x (v,u))) =
    total xs (fun v => total (F.nbr v) (fun u => y (v,u))) := by
  exact total_congr (fun v _ => total_congr (fun u hu => h v u ((F.mem v u).mp hu)))

private theorem eigen_energy (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (x y s t : V × V → Int) (a b L : Int)
    (hr : ∀ v u, E v u → L*s (v,u) = a*x (u,v) - b*y (u,v))
    (hi : ∀ v u, E v u → L*t (v,u) = b*x (u,v) + a*y (u,v)) :
    L*L*(edgeDot F xs s s + edgeDot F xs t t) =
    (a*a+b*b)*(edgeDot F xs x x + edgeDot F xs y y) := by
  have h := edge_congr F xs
    (x := fun i => L*L*(s i*s i+t i*t i))
    (y := fun i => (a*a+b*b)*(x i.swap*x i.swap + y i.swap*y i.swap))
    (fun v u hu => rot_mass a b L _ _ _ _ (hr v u hu) (hi v u hu))
  rw [← swap_iso F nd all x x, ← swap_iso F nd all y y]
  simp only [mul_total,total_add] at h
  exact h

private theorem eigen_zero (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (x y s t : V × V → Int) (a b L : Int)
    (hr : ∀ v u, E v u → L*s (v,u) = a*x (u,v) - b*y (u,v))
    (hi : ∀ v u, E v u → L*t (v,u) = b*x (u,v) + a*y (u,v))
    (hs : edgeDot F xs s y = edgeDot F xs x t)
    (hb : b ≠ 0) (hl : L ≠ 0) :
    edgeDot F xs x s + edgeDot F xs y t = 0 := by
  let rev (z : V × V → Int) := fun i : V × V => z i.swap
  have cross : edgeDot F xs x (rev y) = edgeDot F xs y (rev x) := by
    rw [← swap_iso F nd all x (rev y)]
    unfold edgeDot dot
    simp only [rev, swap_twice,Int.mul_comm]
  have eq (f : V × V → Int) :
      L * edgeDot F xs f s = a * edgeDot F xs f (rev x) - b * edgeDot F xs f (rev y) := by
    have h := edge_congr F xs (x := fun i => f i * (L*s i))
      (y := fun i => f i * (a*rev x i - b*rev y i))
      (fun v u hu => congrArg (fun z => f (v,u)*z) (hr v u hu))
    simp only [Int.mul_sub, Int.mul_left_comm (f _) L,Int.mul_left_comm (f _) a,
      Int.mul_left_comm (f _) b, total_sub, mul_total] at h
    exact h
  have eq' (f : V × V → Int) :
      L * edgeDot F xs f t = b * edgeDot F xs f (rev x) + a * edgeDot F xs f (rev y) := by
    have h := edge_congr F xs (x := fun i => f i * (L*t i))
      (y := fun i => f i * (b*rev x i + a*rev y i))
      (fun v u hu => congrArg (fun z => f (v,u)*z) (hi v u hu))
    simp only [Int.mul_add, Int.mul_left_comm (f _) L,Int.mul_left_comm (f _) a,
      Int.mul_left_comm (f _) b, total_add, mul_total] at h
    exact h
  have e : edgeDot F xs x t = edgeDot F xs y s := by
    rw [← hs]
    simp only [edgeDot,dot,Int.mul_comm]
  have h : b*(edgeDot F xs x (rev x)+edgeDot F xs y (rev y)) = 0 := by
    have k := eq' x
    rw [cross,e,eq y] at k
    rw [Int.mul_add]
    omega
  have g := (Int.mul_eq_zero.mp h).resolve_left hb
  have h' : L*(edgeDot F xs x s + edgeDot F xs y t) = 0 := by
    have k := congrArg (fun z => a*z) g
    dsimp only at k
    rw [Int.mul_add, Int.mul_zero] at k
    rw [Int.mul_add,eq x,eq' y,cross]
    omega
  exact (Int.mul_eq_zero.mp h').resolve_left hl

/-- Exact exterior-reality test over Gaussian rationals. The hypotheses
    describe an eigenpair after clearing denominators. The theorem does
    not quantify over arbitrary complex eigenpairs. -/
theorem rational_exterior (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (x y : V × V → Int) (a b L : Int)
    (hl : L ≠ 0)
    (hm : 0 < edgeDot F xs x x + edgeDot F xs y y)
    (hr : ∀ v u, E v u →
      L * applyPair xs (stepP E F.w) x (v,u) = a*x (v,u) - b*y (v,u))
    (hi : ∀ v u, E v u →
      L * applyPair xs (stepP E F.w) y (v,u) = b*x (v,u) + a*y (v,u))
    (outside : L*L*((F.D:Int)*F.D) < 2*(a*a+b*b)) :
    b = 0 := by
  by_cases hb : b = 0
  · exact hb
  let S := applyPair xs (outgoing F)
  have r (v u : V) (hu : E v u) : L*S x (v,u) = a*x (u,v) - b*y (u,v) := by
    have h := hr u v (F.symm hu)
    rw [apply_step F] at h
    exact h
  have i (v u : V) (hu : E v u) : L*S y (v,u) = b*x (u,v) + a*y (u,v) := by
    have h := hi u v (F.symm hu)
    rw [apply_step F] at h
    exact h
  have z := eigen_zero F nd all x y (S x) (S y) a b L r i
    (self_adjoint F nd all x y) hb hl
  have energy := eigen_energy F nd all x y (S x) (S y) a b L r i
  have h := (gaussian F nd all x y).1
  rw [z, Int.mul_zero, Int.add_zero] at h
  have t := Int.mul_le_mul_of_nonneg_left h (square L)
  rw [Int.mul_left_comm _ 2,energy, ← Int.mul_assoc,← Int.mul_assoc] at t
  exact False.elim (Int.not_le_of_gt (Int.mul_lt_mul_of_pos_right outside hm) t)

end

/-- At degree two the unclamped q=1 fails on the alternating vector. -/
theorem clamp_needed :
    let xs : List Nat := [0,1]
    let x := fun i : Nat => if i = 0 then (1 : Int) else -1
    let y := off xs x
    2*dot xs y y > 1*1*dot xs x x + 1*dot xs x y := by decide

end StageZero.Block

end


/-! ## OrbitGraph -/
section

/-!
Equation (2) of the Stage Zero orbit note on the actual nonbacktracking
walk, acting on signed integer vectors. For T = D P, the orbit is T^i x.
E_i is the unnormalized squared directed-edge norm, so division by D^(2i)
recovers the squared norm for the normalized walk.
-/
namespace StageZero.OrbitGraph
open Block
variable {V : Type} {E : V → V → Prop}

def rev (x : V × V → Int) (i : V × V) := x i.swap

theorem edge_nonneg (F : Frame E) (xs : List V) (x : V × V → Int) :
    0 ≤ edgeDot F xs x x := by
  have h := total_le (xs := xs) (fun v _ => dot_pos (F.nbr v) (fun u => x (v,u)))
  rw [total_const, Int.mul_zero] at h
  exact h

/-- Cauchy-Schwarz by two copies of the directed edge sum. No division,
    no assumption on nonedges, and no positive-norm hypothesis. -/
theorem edge_cauchy (F : Frame E) (xs : List V) (x y : V × V → Int) :
    edgeDot F xs x y * edgeDot F xs x y ≤ edgeDot F xs x x * edgeDot F xs y y := by
  have hpoint (i j : V × V) :
      x i * y i * (x j * y j) + x i * y i * (x j * y j) ≤
      x i * x i * (y j * y j) + y i * y i * (x j * x j) := by
    simpa only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using
      young (x i * y j) (y i * x j)
  have h := total_le (xs := xs) (fun v _ => total_le (xs := F.nbr v) (fun u _ =>
    total_le (xs := xs) (fun w _ => total_le (xs := F.nbr w) (fun z _ =>
      hpoint (v,u) (w,z)))))
  simp only [total_add, total_mul, mul_total] at h
  unfold edgeDot dot
  simp only [Int.mul_comm] at h ⊢
  omega

noncomputable section

/-- The action of T = D P, including the original zero padding on nonedges. -/
def step (F : Frame E) (xs : List V) := applyPair xs (stepP E F.w)

def orbit (F : Frame E) (xs : List V) (x : V × V → Int) : Nat → V × V → Int
  | 0 => x
  | i+1 => step F xs (orbit F xs x i)

theorem rev_step (F : Frame E) (xs : List V) (x : V × V → Int) :
    rev (step F xs x) = applyPair xs (outgoing F) x := by
  funext i
  exact apply_step F xs x i.swap

/-- T* R = R T as a signed bilinear identity. -/
theorem rev_adjoint (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (x y : V × V → Int) :
    edgeDot F xs (step F xs x) (rev y) = edgeDot F xs x (rev (step F xs y)) := by
  rw [← swap_iso F nd all (step F xs x) (rev y)]
  change edgeDot F xs (rev (step F xs x)) y = _
  rw [rev_step, rev_step, self_adjoint F nd all]

theorem rev_orbit (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (x y : V × V → Int) (i j : Nat) :
    edgeDot F xs (orbit F xs x i) (rev (orbit F xs y j)) =
    edgeDot F xs x (rev (orbit F xs y (i+j))) := by
  induction i generalizing j with
  | zero => rw [Nat.zero_add, orbit]
  | succ i ih =>
    rw [orbit, rev_adjoint F nd all, ← orbit, ih, Nat.succ_add, Nat.add_succ]

def energy (F : Frame E) (xs : List V) (x : V × V → Int) (i : Nat) : Nat :=
  (edgeDot F xs (orbit F xs x i) (orbit F xs x i)).toNat

theorem energy_cast (F : Frame E) (xs : List V) (x : V × V → Int) (i : Nat) :
    (energy F xs x i : Int) = edgeDot F xs (orbit F xs x i) (orbit F xs x i) :=
  Int.toNat_of_nonneg (edge_nonneg F xs _)

def cross (F : Frame E) (xs : List V) (x : V × V → Int) (i : Nat) : Int :=
  edgeDot F xs x (rev (orbit F xs x (2*i+1)))

theorem cross_square (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (x : V × V → Int) (i : Nat) :
    cross F xs x i * cross F xs x i ≤
      (energy F xs x 0 : Int) * energy F xs x (2*i+1) := by
  rw [energy_cast, energy_cast, orbit]
  have h := edge_cauchy F xs x (rev (orbit F xs x (2*i+1)))
  unfold rev at h
  rw [swap_iso F nd all] at h
  exact h

/-- Eq. (2), preserving the sign of the mixed term before Cauchy-Schwarz. -/
theorem equation_two_signed (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (x : V × V → Int) (i : Nat) :
    2 * (energy F xs x (i+1) : Int) ≤
      (F.D : Int) * F.D * energy F xs x i + F.D * cross F xs x i := by
  rw [energy_cast, energy_cast]
  have h := (equation_one F nd all (orbit F xs x i)).1
  rw [← rev_step, ← orbit] at h
  have eq := rev_orbit F nd all x x i (i+1)
  rw [show i+(i+1) = 2*i+1 by omega] at eq
  rw [eq] at h
  unfold rev at h
  rw [swap_iso F nd all] at h
  exact h

/-- Natural-number interface for the peak argument. The absolute value is
    used only after the signed inequality, never inside the orbit identity. -/
theorem equation_two (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (x : V × V → Int) (i : Nat) :
    let e := energy F xs x
    let c := (cross F xs x i).natAbs
    2 * e (i+1) ≤ F.D ^ 2 * e i + F.D * c ∧ c ^ 2 ≤ e 0 * e (2*i+1) := by
  dsimp only
  constructor
  · apply Int.ofNat_le.mp
    simp only [Nat.pow_two, Int.ofNat_add, Int.ofNat_mul]
    exact Int.le_trans (equation_two_signed F nd all x i)
      (Int.add_le_add (Int.le_refl _)
        (Int.mul_le_mul_of_nonneg_left Int.le_natAbs (Int.ofNat_nonneg _)))
  · apply Int.ofNat_le.mp
    rw [Nat.pow_two, Int.natAbs_mul_self, Int.ofNat_mul]
    exact cross_square F nd all x i

/-- Contraction of the normalized iterate for every vector. -/
theorem contraction (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (x : V × V → Int) (i : Nat) :
    energy F xs x (i+1) ≤ F.D ^ 2 * energy F xs x i := by
  apply Int.ofNat_le.mp
  rw [Nat.pow_two, Int.ofNat_mul, Int.ofNat_mul, energy_cast, energy_cast, orbit]
  exact (equation_one F nd all _).2

/-- Squared Cauchy-Schwarz for the residual scalar. -/
theorem orbit_scalar_sq (F : Frame E) (xs : List V) (s x : V × V → Int) (j : Nat) :
    (edgeDot F xs s (orbit F xs x j)).natAbs ^ 2 ≤ energy F xs s 0 * energy F xs x j := by
  apply Int.ofNat_le.mp
  rw [Nat.pow_two, Int.natAbs_mul_self, Int.ofNat_mul, energy_cast, energy_cast, orbit]
  exact edge_cauchy F xs s _


end
end StageZero.OrbitGraph

end


/-! ## Rayleigh -/
section

/-!
Rayleigh bounds over nonnegative integer data, with no spectral theorem.
For a symmetric entrywise nonnegative matrix, the quadratic test on the
nonnegative orthant suffices. The proof uses x+y and coordinatewise |x−y|.
No sign restrictions on eigenvalues are needed. A repeated index list is
allowed. The zero-bound case is included without a positivity assumption.
-/

namespace StageZero
variable {V : Type}
namespace Rayleigh

def delta (a b : Nat) : Nat := (a-b)+(b-a)

theorem scalar (a b c d : Nat) :
    2*(a*d+b*c) ≤ (a+b)*(c+d) + delta a b * delta c d := by
  rcases Nat.le_total a b with hab|hab <;> rcases Nat.le_total c d with hcd|hcd
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hab
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hcd
    rw [show delta a (a+u) = u by unfold delta; omega, show delta c (c+v) = v by unfold delta; omega]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_two,
      Nat.two_mul]
    omega
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hab
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hcd
    rw [show delta a (a+u) = u by unfold delta; omega, show delta (d+v) d = v by unfold delta; omega]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_two,
      Nat.two_mul]
    omega
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hab
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hcd
    rw [show delta (b+u) b = u by unfold delta; omega, show delta c (c+v) = v by unfold delta; omega]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_two,
      Nat.two_mul]
    omega
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hab
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hcd
    rw [show delta (b+u) b = u by unfold delta; omega, show delta (d+v) d = v by unfold delta; omega]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_two,
      Nat.two_mul]
    omega

theorem parallelogram (a b : Nat) :
    (a+b)*(a+b) + delta a b * delta a b = 2*(a*a+b*b) := by
  rcases Nat.le_total a b with hab|hab
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [show delta a (a+u) = u by unfold delta; omega]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_two,
      Nat.two_mul]
    omega
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [show delta (b+u) b = u by unfold delta; omega]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_two,
      Nat.two_mul]
    omega

def form (xs : List V) (A : mat V) (x y : V → Nat) :=
  sumN xs (fun i => x i * act xs A y i)

theorem expand (xs : List V) (A : mat V) (x y : V → Nat) :
    form xs A x y = sumN xs (fun i => sumN xs (fun j => A i j * (x i * y j))) := by
  unfold form act
  simp only [← mul_sn]
  apply sn_congr
  intro i _
  apply sn_congr
  intro j _
  exact Nat.mul_left_comm _ _ _

theorem symmetric (xs : List V) (A : mat V)
    (sym : ∀ i, i ∈ xs → ∀ j, j ∈ xs → A i j = A j i) (x y : V → Nat) :
    form xs A x y = form xs A y x := by
  rw [expand, expand, sn_swap xs xs (fun i j => A i j * (x i * y j))]
  apply sn_congr
  intro i hi
  apply sn_congr
  intro j hj
  dsimp only
  rw [sym j hj i hi, Nat.mul_comm (x j)]

theorem polarize (xs : List V) (A : mat V) (x y : V → Nat) :
    let p := fun i => x i + y i
    let d := fun i => delta (x i) (y i)
    2*(form xs A x y + form xs A y x) ≤ form xs A p p + form xs A d d := by
  dsimp only
  simp only [expand, ← sn_add, ← mul_sn]
  apply sn_le
  intro i _
  apply sn_le
  intro j _
  dsimp only
  rw [← Nat.mul_add, ← Nat.mul_add (A i j), Nat.mul_left_comm 2 (A i j)]
  exact Nat.mul_le_mul_left _ (scalar _ _ _ _)

theorem energy_pm (xs : List V) (x y : V → Nat) :
    energy xs (fun i => x i + y i) + energy xs (fun i => delta (x i) (y i)) =
      2*(energy xs x + energy xs y) := by
  simp only [energy, ← sn_add, ← mul_sn]
  exact sn_congr fun i _ => parallelogram _ _

theorem bilinear (xs : List V) (A : mat V) (L R : Nat)
    (sym : ∀ i, i ∈ xs → ∀ j, j ∈ xs → A i j = A j i)
    (h : ∀ u, L*form xs A u u ≤ R*energy xs u) (x y : V → Nat) :
    2*L*form xs A x y ≤ R*(energy xs x + energy xs y) := by
  let p := fun i => x i + y i
  let d := fun i => delta (x i) (y i)
  have gm : 2 * (form xs A x y + form xs A y x) ≤ form xs A p p + form xs A d d :=
    polarize xs A x y
  rw [symmetric xs A sym y x, ← Nat.two_mul] at gm
  apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
  calc
    _ = L * (2*(2*form xs A x y)) := by ac_rfl
    _ ≤ L * (form xs A p p + form xs A d d) := Nat.mul_le_mul_left _ gm
    _ = L * form xs A p p + L * form xs A d d := Nat.mul_add _ _ _
    _ ≤ R * energy xs p + R * energy xs d := Nat.add_le_add (h p) (h d)
    _ = R * (2*(energy xs x + energy xs y)) := by rw [← Nat.mul_add, ← energy_pm]
    _ = _ := by ac_rfl

theorem scaled_test (xs : List V) (A : mat V) (u : V → Nat) (a b : Nat) :
    form xs A (fun i => a * act xs A u i) (fun i => b * u i) =
      a*b*energy xs (act xs A u) := by
  have hx : act xs A (fun i => b * u i) = fun i => b * act xs A u i := by
    funext i
    unfold act
    rw [← mul_sn]
    exact sn_congr fun j _ => Nat.mul_left_comm _ _ _
  unfold form energy
  rw [hx, ← mul_sn]
  apply sn_congr
  intro i _
  dsimp only
  ac_rfl

/-- This direction is valid for any matrix for which the indicated
bilinear estimates hold. Symmetry is used only in deriving them. -/
theorem of_bilinear (xs : List V) (A : mat V) (L R : Nat)
    (h : ∀ x y, 2*L*form xs A x y ≤ R*(energy xs x + energy xs y)) :
    Bound xs A L R := by
  intro u
  have test (b : Nat) :
      2*b*(L*L*energy xs (act xs A u)) ≤
        R*(L*L*energy xs (act xs A u) + b*b*energy xs u) := by
    have g := h (fun i => L * act xs A u i) (fun i => b * u i)
    rw [scaled_test, EuclidNat.energy_scale, EuclidNat.energy_scale] at g
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) g
  by_cases e : R = 0
  · subst R
    have g := test 1
    rw [Nat.zero_mul, Nat.mul_one] at g
    simp only [Nat.zero_mul]
    omega
  · have g := test R
    rw [Nat.mul_assoc 2 R, Nat.mul_left_comm 2 R] at g
    have b := Nat.le_of_mul_le_mul_left g (Nat.pos_of_ne_zero e)
    omega

end Rayleigh

theorem rayleigh_iff_on (xs : List V) (A : mat V) (L R : Nat)
    (sym : ∀ i, i ∈ xs → ∀ j, j ∈ xs → A i j = A j i) :
    Bound xs A L R ↔ ∀ u, L*sumN xs (fun i => u i * act xs A u i) ≤ R*energy xs u := by
  constructor
  · intro h u
    have g := h.bilin u u
    rw [Nat.mul_assoc, ← Nat.two_mul, Nat.mul_left_comm R 2] at g
    exact Nat.le_of_mul_le_mul_left g (by decide)
  · intro h
    exact Rayleigh.of_bilinear xs A L R (Rayleigh.bilinear xs A L R sym h)

theorem rayleigh_iff (xs : List V) (A : mat V) (L R : Nat) (sym : ∀ i j, A i j = A j i) :
    Bound xs A L R ↔ ∀ u, L*sumN xs (fun i => u i * act xs A u i) ≤ R*energy xs u :=
  rayleigh_iff_on xs A L R (fun i _ j _ => sym i j)

end StageZero

end


/-! ## Reverse -/
section

/-!
Transposed reversal of powers of the weighted nonbacktracking matrix.

An edge state is represented by an ordered pair. The vertex list is a
duplicate-free cover of the vertex type, so the nested sums used to
define the matrix powers count each state exactly once. The diagonal
case and exponent zero are included.
-/
namespace StageZero
open Classical

variable {V : Type} {E : V → V → Prop} {xs : List V}

private def pairs (xs : List V) : List (V × V) :=
  xs.flatMap (fun i => xs.map (fun j => (i,j)))

private theorem append_nat_sum (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs <;> simp_all [Nat.add_assoc]

private theorem flatten (xs ys : List V) (f : V × V → Nat) :
    sumN (xs.flatMap fun i => ys.map fun j => (i,j)) f =
      sumN xs (fun i => sumN ys fun j => f (i,j)) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [sn_cons, List.flatMap_cons, ← ih]
    simp only [sumN, List.map_append, append_nat_sum, List.map_map, Function.comp_def]

private theorem pair_eq (xs : List V) (f : V × V → Nat) :
    sumN (pairs xs) f = sumN xs (fun i => sumN xs fun j => f (i,j)) :=
  flatten xs xs f

private theorem single {a : V} (nd : xs.Nodup) (ha : a ∈ xs)
    (f : V → Nat) (off : ∀ i, i ≠ a → f i = 0) : sumN xs f = f a := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    obtain ⟨hb,ht⟩ := List.nodup_cons.mp nd
    rw [sn_cons]
    rcases List.mem_cons.mp ha with e | h
    · subst b
      rw [sn_congr (g := fun _ => 0) (fun i hi => off i (fun eq => hb (eq ▸ hi))),
        sn_zero,Nat.add_zero]
    · rw [off b (fun e => hb (e.symm ▸ h)),Nat.zero_add]
      exact ih ht h

private theorem pair_single (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (a : V × V) (f : V × V → Nat) (off : ∀ i, i ≠ a → f i = 0) :
    sumN (pairs xs) f = f a := by
  obtain ⟨u,v⟩ := a
  rw [pair_eq]
  refine Eq.trans (single nd (all u) _ ?_) ?_
  · intro i h
    refine Eq.trans ?_ (sn_zero xs)
    exact sn_congr fun j _ => off (i,j) fun e => h (Prod.mk.inj e).1
  · exact single nd (all v) _ (fun j h => off (u,j) fun e => h (Prod.mk.inj e).2)

private theorem left_pair (xs : List V) (P : mat (V × V)) (n : Nat) (i j : V × V) :
    matPow xs P (n+1) i j =
      sumN (pairs xs) (fun l => P i l * matPow xs P n l j) := by
  rw [pair_eq, matPow]

private theorem right_pair (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (P : mat (V × V)) (n : Nat) (i j : V × V) :
    matPow xs P (n+1) i j =
      sumN (pairs xs) (fun l => matPow xs P n i l * P l j) := by
  induction n generalizing i j with
  | zero =>
    rw [left_pair, pair_single nd all j, pair_single nd all i]
    · simp [matPow]
    · intro l e
      simp [matPow,Ne.symm e]
    · intro l e
      simp [matPow,e]
  | succ n ih =>
    rw [left_pair]
    simp only [left_pair xs P n i, ih, ← sn_mul, ← mul_sn, Nat.mul_assoc]
    exact sn_swap (pairs xs) (pairs xs)
      (fun l u => P i l * (matPow xs P n l u * P u j))

theorem matPow_succ_right (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (P : mat (V × V)) (n : Nat) (i j : V × V) :
    matPow xs P (n+1) i j =
      sumN xs (fun y => sumN xs fun z => matPow xs P n i (y,z) * P (y,z) j) := by
  rw [right_pair nd all, pair_eq]

theorem stepP_reverse (sym : ∀ {u v}, E u v → E v u)
    (w : V → Nat) (i j : V × V) :
    stepP E w i j = stepP E w j.swap i.swap := by
  obtain ⟨u,v⟩ := i
  obtain ⟨y,z⟩ := j
  by_cases link : v = y
  · subst y
    have e : E u v ∧ E v z ∧ u ≠ z ↔ E z v ∧ E v u ∧ z ≠ u :=
      ⟨fun h => ⟨sym h.2.1,sym h.1,Ne.symm h.2.2⟩,
       fun h => ⟨sym h.2.1,sym h.1,Ne.symm h.2.2⟩⟩
    simp only [stepP,Prod.swap_prod_mk]
    exact ite_congr (propext (and_congr Iff.rfl e)) (fun _ => rfl) (fun _ => rfl)
  · simp [stepP,link,Ne.symm link]

/-- Every power respects transposed reversal, without a degree or
support assumption on the weights. -/
theorem matPow_reverse (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (P : mat (V × V)) (rev : ∀ i j, P i j = P j.swap i.swap)
    (n : Nat) (i j : V × V) :
    matPow xs P n i j = matPow xs P n j.swap i.swap := by
  induction n generalizing i j with
  | zero =>
    have e : i = j ↔ j.swap = i.swap := by
      constructor
      · intro h; rw [h]
      · intro h; simpa using congrArg Prod.swap h.symm
    simp only [matPow]
    exact ite_congr (propext e) (fun _ => rfl) (fun _ => rfl)
  | succ n ih =>
    rw [matPow_succ_right nd all P n j.swap i.swap,matPow]
    simp only
    rw [sn_swap xs xs (fun y z => matPow xs P n j.swap (y,z) * P (y,z) i.swap)]
    apply sn_congr
    intro y _
    apply sn_congr
    intro z _
    rw [rev i (y,z),ih (y,z) j,Nat.mul_comm]
    rfl

theorem stepP_power_reverse (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (sym : ∀ {u v}, E u v → E v u) (w : V → Nat)
    (n : Nat) (i j : V × V) :
    matPow xs (stepP E w) n i j = matPow xs (stepP E w) n j.swap i.swap :=
  matPow_reverse nd all _ (stepP_reverse sym w) n i j

theorem root_power_symm (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (sym : ∀ {u v}, E u v → E v u) (w : V → Nat)
    (n : Nat) (v a b : V) :
    matPow xs (stepP E w) n (v,a) (b,v) = matPow xs (stepP E w) n (v,b) (a,v) :=
  stepP_power_reverse nd all sym w n (v,a) (b,v)

theorem ret_symm [DecidableEq V] (C : Catalog E)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (sym : ∀ {u v}, E u v → E v u) (w : V → Nat)
    {k : Nat} (hk : 0 < k) {v a b : V} (ha : E v a) (hb : E v b) :
    ret C w v k a b = ret C w v k b a := by
  rw [return_power C w xs nd all hk ha, return_power C w xs nd all hk hb,
    root_power_symm nd all sym w (k-1) v a b]

end StageZero

end


/-! ## Interpolation -/
section

/-!
Discrete interpolation without roots, division or a real-number library.

For a positive normalizing rate c the intended input is
N j = M j / c^(j-1) on t ≤ j ≤ k, where t ≥ 1.
A common geometric factor preserves the midpoint inequalities.
The conclusions apply to the normalized sequence. No representation of
the moments or of the order on them is presumed here.

The relation may be a preorder. Commutativity and associativity are
required only up to the relation. Cancellation requires strictly positive
factors in the usual real model, so a carrier including an absorbing zero
will generally not meet these hypotheses.
-/
namespace StageZero

universe u

structure PositiveProduct (α : Type u) [LE α] [Mul α] : Prop where
  total : ∀ a b : α, a ≤ b ∨ b ≤ a
  trans : ∀ {a b c : α}, a ≤ b → b ≤ c → a ≤ c
  comm : ∀ a b : α, a*b ≤ b*a
  assoc : ∀ a b c : α, a*b*c ≤ a*(b*c)
  mono : ∀ {a b : α}, a ≤ b → ∀ c : α, a*c ≤ b*c
  cancel : ∀ {a b c : α}, a*c ≤ b*c → a ≤ b

variable {α : Type u} [LE α] [Mul α]

namespace PositiveProduct

theorem refl (P : PositiveProduct α) (a : α) : a ≤ a :=
  (P.total a a).elim id id

theorem mono_left (P : PositiveProduct α) (a : α) {b c : α}
    (h : b ≤ c) : a*b ≤ a*c :=
  P.trans (P.comm _ _) (P.trans (P.mono h a) (P.comm _ _))

theorem assoc_back (P : PositiveProduct α) (a b c : α) :
    a*(b*c) ≤ a*b*c :=
  P.trans (P.comm _ _) (P.trans (P.assoc _ _ _)
    (P.trans (P.comm _ _) (P.trans (P.assoc _ _ _) (P.comm _ _))))

theorem swap (P : PositiveProduct α) (a b c : α) :
    a*b*c ≤ a*c*b :=
  P.trans (P.assoc _ _ _) (P.trans (P.mono_left a (P.comm _ _)) (P.assoc_back _ _ _))

/-- Transitivity of cross-multiplied ratios, with only positive cancellation. -/
theorem ratio_trans (P : PositiveProduct α) {a b c d e f : α}
    (h : a*d ≤ b*c) (g : c*f ≤ d*e) : a*f ≤ b*e := by
  apply P.cancel (c := d)
  exact P.trans (P.swap a f d) (P.trans (P.mono h f)
    (P.trans (P.assoc b c f) (P.trans (P.mono_left b g)
      (P.trans (P.assoc_back b d e) (P.swap b d e)))))

/-- Chaining adjacent comparisons on an arbitrary finite interval. -/
theorem chain (P : PositiveProduct α) (N : Nat → α) {a b : Nat}
    (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → N i ≤ N (i+1)) : N a ≤ N b := by
  induction b with
  | zero =>
    rw [show a = 0 by omega]
    exact P.refl _
  | succ b ih =>
    by_cases he : a = b+1
    · rw [he]
      exact P.refl _
    exact P.trans (ih (by omega) (fun i hi hj => h i hi (by omega)))
      (h b (by omega) (by omega))

theorem chain_back (P : PositiveProduct α) (N : Nat → α) {a b : Nat}
    (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → N (i+1) ≤ N i) : N b ≤ N a := by
  induction b with
  | zero =>
    rw [show a = 0 by omega]
    exact P.refl _
  | succ b ih =>
    by_cases he : a = b+1
    · rw [he]
      exact P.refl _
    exact P.trans (h b (by omega) (by omega))
      (ih (by omega) (fun i hi hj => h i hi (by omega)))

end PositiveProduct

def DiscreteLogConvex (N : Nat → α) (t k : Nat) : Prop :=
  ∀ j, t < j → j < k → N j * N j ≤ N (j-1) * N (j+1)

namespace DiscreteLogConvex

variable {N : Nat → α} {t k : Nat}

/-- A one-step transfer toward the two ends can only increase the product. -/
theorem transfer (h : DiscreteLogConvex N t k) (P : PositiveProduct α)
    {a b : Nat} (ha : t ≤ a) (hab : a ≤ b) (hb : b < k) :
    N (a+1) * N b ≤ N a * N (b+1) := by
  induction b with
  | zero =>
    rw [show a = 0 by omega]
    exact P.comm _ _
  | succ b ih =>
    by_cases he : a = b+1
    · rw [he]
      exact P.comm _ _
    have prev := ih (by omega) (by omega)
    have next := h (b+1) (by omega) hb
    rw [Nat.add_sub_cancel] at next
    exact P.ratio_trans prev next

/-- Once the sequence rises, it continues to rise weakly. -/
theorem rising (h : DiscreteLogConvex N t k) (P : PositiveProduct α)
    {a b : Nat} (ha : t ≤ a) (hab : a ≤ b) (hb : b < k)
    (step : N a ≤ N (a+1)) : N b ≤ N (b+1) := by
  apply P.cancel (c := N a)
  exact P.trans (P.comm _ _) (P.trans (P.mono step (N b))
    (P.trans (h.transfer P ha hab hb) (P.comm _ _)))

/-- The maximum of the sequence occurs at one of the two endpoints. -/
theorem endpoints (h : DiscreteLogConvex N t k) (P : PositiveProduct α)
    {j : Nat} (ht : t ≤ j) (hk : j ≤ k) : N j ≤ N t ∨ N j ≤ N k := by
  by_cases rise : ∃ a, t ≤ a ∧ a < j ∧ N a ≤ N (a+1)
  · obtain ⟨a,ha,aj,step⟩ := rise
    right
    exact P.chain N hk (fun i lo hi => h.rising P ha (by omega) hi step)
  · left
    apply P.chain_back N ht
    intro i lo hi
    exact (P.total _ _).resolve_right (fun le => rise ⟨i,lo,hi,le⟩)

theorem endpoint_bound (h : DiscreteLogConvex N t k) (P : PositiveProduct α)
    (end_le : N t ≤ N k) {j : Nat} (ht : t ≤ j) (hk : j ≤ k) : N j ≤ N k :=
  (h.endpoints P ht hk).elim (fun le => P.trans le end_le) id

/-- Hold the sum of the indices fixed and move the smaller index down to t. -/
theorem outward (h : DiscreteLogConvex N t k) (P : PositiveProduct α)
    {p q : Nat} (hp : t ≤ p) (pq : p ≤ q) (cap : p+q ≤ t+k) :
    N p * N q ≤ N t * N (p+q-t) := by
  induction p generalizing q with
  | zero =>
    rw [show t = 0 by omega, show 0+q-0 = q by omega]
    exact P.refl _
  | succ p ih =>
    by_cases eq : t = p+1
    · rw [eq, show p+1+q-(p+1) = q by omega]
      exact P.refl _
    have s := h.transfer P (by omega : t ≤ p) (by omega : p ≤ q) (by omega)
    have more := ih (q := q+1) (by omega) (by omega) (by omega)
    rw [show p+(q+1) = p+1+q by omega] at more
    exact P.trans s more

/-- This sharper conclusion does not need a comparison of the endpoints. -/
theorem split_sharp (h : DiscreteLogConvex N t k) (P : PositiveProduct α)
    {p q : Nat} (hp : t ≤ p) (hq : t ≤ q) (len : p+q=k) :
    N p * N q ≤ N t * N (k-t) := by
  rcases Nat.le_total p q with pq | qp
  · rw [← len]
    exact h.outward P hp pq (by omega)
  · rw [show k = q+p by omega]
    exact P.trans (P.comm _ _) (h.outward P hq qp (by omega))

theorem split_product_bound (h : DiscreteLogConvex N t k) (P : PositiveProduct α)
    (end_le : N t ≤ N k) {p q : Nat} (hp : t ≤ p) (hq : t ≤ q) (len : p+q=k) :
    N p * N q ≤ N t * N k :=
  P.trans (h.split_sharp P hp hq len)
    (P.mono_left _ (h.endpoint_bound P end_le (by omega) (by omega)))

end DiscreteLogConvex
end StageZero

end


/-! ## Rates -/
section

/-!
Division-free interpolation with an explicit geometric rate. The weighting
is M j times c^(k+1-j), so no negative power occurs and all exponents
used as weights are positive. This avoids both division and taking a
(k-t)-th root. The carrier and hypotheses are those of Interpolation.
-/
namespace StageZero
universe u
variable {α : Type u} [LE α] [Mul α]

namespace PositiveProduct

theorem mono_pair (P : PositiveProduct α) {a b c d : α}
    (h : a ≤ b) (g : c ≤ d) : a*c ≤ b*d :=
  P.trans (P.mono h c) (P.mono_left b g)

theorem interchange (P : PositiveProduct α) (a b c d : α) :
    (a*b)*(c*d) ≤ (a*c)*(b*d) :=
  P.trans (P.assoc_back _ _ _) (P.trans (P.mono (P.swap a b c) d) (P.assoc _ _ _))

end PositiveProduct

/-- C n models c^n. The equalities are only needed up to the preorder. -/
structure GeometricRate (C : Nat → α) : Prop where
  join : ∀ a b : Nat, C a * C b ≤ C (a+b)
  separate : ∀ a b : Nat, C (a+b) ≤ C a * C b

namespace DiscreteLogConvex

variable {M C : Nat → α} {t k : Nat}

/-- Multiplication by a geometric weight preserves the midpoint comparison. -/
theorem weighted (h : DiscreteLogConvex M t k) (P : PositiveProduct α)
    (rate : GeometricRate C) :
    DiscreteLogConvex (fun j => M j * C (k+1-j)) t k := by
  intro j ht hk
  have g : C (k+1-j) * C (k+1-j) ≤ C (k+1-(j-1)) * C (k+1-(j+1)) := by
    have e : k+1-j+(k+1-j) = k+1-(j-1)+(k+1-(j+1)) := by omega
    exact P.trans (rate.join _ _) (by rw [e]; exact rate.separate _ _)
  exact P.trans (P.interchange _ _ _ _)
    (P.trans (P.mono_pair (h j ht hk) g) (P.interchange _ _ _ _))

private theorem weighted_end (P : PositiveProduct α)
    (rate : GeometricRate C) (end_le : M t * C (k-t) ≤ M k) (tk : t ≤ k) :
    M t * C (k+1-t) ≤ M k * C (k+1-k) := by
  rw [show k+1-t = k-t+1 by omega, show k+1-k = 1 by omega]
  exact P.trans (P.mono_left _ (rate.separate _ _))
    (P.trans (P.assoc_back _ _ _) (P.mono end_le _))

/-- For j = k-2 this is the short-return estimate after clearing c². -/
theorem rate_endpoint (h : DiscreteLogConvex M t k) (P : PositiveProduct α)
    (rate : GeometricRate C) (end_le : M t * C (k-t) ≤ M k)
    {j : Nat} (ht : t ≤ j) (hk : j ≤ k) : M j * C (k-j) ≤ M k := by
  have le := (h.weighted P rate).endpoint_bound P
    (weighted_end P rate end_le (Nat.le_trans ht hk)) ht hk
  change M j * C (k+1-j) ≤ M k * C (k+1-k) at le
  rw [show k+1-j = k-j+1 by omega, show k+1-k = 1 by omega] at le
  apply P.cancel (c := C 1)
  exact P.trans (P.assoc _ _ _) (P.trans (P.mono_left _ (rate.join _ _)) le)

/-- For p+q=k this gives M p * M q * c^t ≤ M t * M k. -/
theorem rate_split (h : DiscreteLogConvex M t k) (P : PositiveProduct α)
    (rate : GeometricRate C) (end_le : M t * C (k-t) ≤ M k)
    {p q : Nat} (hp : t ≤ p) (hq : t ≤ q) (len : p+q=k) :
    M p * M q * C t ≤ M t * M k := by
  have le := (h.weighted P rate).split_product_bound P
    (weighted_end P rate end_le (by omega)) hp hq len
  have s : (M p * M q) * (C (k+1-p) * C (k+1-q)) ≤
      (M t * M k) * (C (k+1-t) * C (k+1-k)) :=
    P.trans (P.interchange _ _ _ _) (P.trans le (P.interchange _ _ _ _))
  let d := k+1-t+(k+1-k)
  have e : t+d = k+1-p+(k+1-q) := by unfold d; omega
  have join : C t * C d ≤ C (k+1-p) * C (k+1-q) :=
    P.trans (rate.join _ _) (by rw [e]; exact rate.separate _ _)
  apply P.cancel (c := C d)
  exact P.trans (P.assoc _ _ _) (P.trans (P.mono_left _ join)
    (P.trans s (P.mono_left _ (rate.join _ _))))

end DiscreteLogConvex
end StageZero

end


/-! ## Product -/
section

/-!
Products of closed nonnegative upper cuts. A product is the infimum of
all products of two rational upper bounds, with independent denominators.
The proof of associativity controls the additional rounding in a nested
infimum. Cancellation uses an explicit positive rational lower bound.
-/
namespace StageZero.NNcut

variable {X Y Z W : NNcut} {L R K T : Nat}

theorem le_refl (X : NNcut) : X.Le X := fun _ h => h

theorem Le.trans (h : X.Le Y) (g : Y.Le Z) : X.Le Z :=
  fun hl hz => h hl (g hl hz)

theorem Le.total (X Y : NNcut) : X.Le Y ∨ Y.Le X := by
  by_cases h : X.Le Y
  · exact Or.inl h
  right
  intro l r hl hx
  apply Classical.byContradiction
  intro hy
  apply h
  intro k t hk u
  apply X.mono hl hk _ hx
  exact Nat.le_of_not_lt fun h' => hy (Y.mono hk hl (Nat.le_of_lt h') u)

private structure Cert (X : NNcut) where
  den : Nat
  num : Nat
  pos : 0 < den
  ok : X.upper den num

private noncomputable def base (X : NNcut) : Cert X :=
  ⟨1,Classical.choose X.exists_one,by decide,Classical.choose_spec X.exists_one⟩

noncomputable def mul (X Y : NNcut) : NNcut :=
  inf (fun c : Cert X × Cert Y =>
    rat (c.1.num*c.2.num) (c.1.den*c.2.den) (Nat.mul_pos c.1.pos c.2.pos)) (base X,base Y)

theorem le_mul : Z.Le (mul X Y) ↔
    ∀ L K R T, 0 < L → 0 < K → X.upper L R → Y.upper K T → Z.upper (L*K) (R*T) := by
  unfold mul
  rw [le_inf]
  exact ⟨fun h l k r t hl hk x y => le_rat.mp (h (⟨l,r,hl,x⟩,⟨k,t,hk,y⟩)),
    fun h c => le_rat.mpr (h _ _ _ _ c.1.pos c.2.pos c.1.ok c.2.ok)⟩

theorem mul_upper (hl : 0 < L) (hk : 0 < K) (x : X.upper L R) (y : Y.upper K T) :
    (mul X Y).upper (L*K) (R*T) :=
  le_mul.mp (le_refl _) _ _ _ _ hl hk x y

theorem mul_mono (h : X.Le Y) (g : Z.Le W) : (mul X Z).Le (mul Y W) :=
  le_mul.mpr fun _ _ _ _ hl hk y w => mul_upper hl hk (h hl y) (g hk w)

theorem Le.mul (h : X.Le Y) (g : Z.Le W) : (mul X Z).Le (mul Y W) := mul_mono h g

/-- Every cut arising as a product has the same convention on invalid
denominator 0. This yields equality on products without imposing a
convention on other cuts. -/
private theorem mul_zero_den (X Y : NNcut) (r : Nat) : (mul X Y).upper 0 r := by
  intro n _
  refine ⟨(base X, base Y), ?_⟩
  change (base X).num*(base Y).num*(n*0) ≤ (n*r+1)*((base X).den*(base Y).den)
  simp

private theorem ext {X Y : NNcut} (h : ∀ l r, X.upper l r ↔ Y.upper l r) : X = Y := by
  cases X
  cases Y
  congr
  funext l r
  exact propext (h l r)

theorem mul_ext (h : (mul X Y).Le (mul Z W)) (g : (mul Z W).Le (mul X Y)) :
    mul X Y = mul Z W := by
  apply ext
  intro l r
  cases l with
  | zero => exact ⟨fun _ => mul_zero_den _ _ _,fun _ => mul_zero_den _ _ _⟩
  | succ l => exact ⟨g (Nat.succ_pos l),h (Nat.succ_pos l)⟩

private theorem comm_le (X Y : NNcut) : (mul X Y).Le (mul Y X) := by
  apply le_mul.mpr
  intro l k r t hl hk y x
  rw [Nat.mul_comm l k, Nat.mul_comm r t]
  exact mul_upper hk hl x y

theorem mul_comm (X Y : NNcut) : mul X Y = mul Y X :=
  mul_ext (comm_le _ _) (comm_le _ _)

/-- The inner product need not attain its infimum. At the m-th
closure test, use n=m(T+1) in the inner approximation, so the
rounding error after multiplication by T is still at most one unit. -/
theorem le_mul3 : W.Le (mul (mul X Y) Z) ↔
    ∀ l k d r t a, 0 < l → 0 < k → 0 < d →
      X.upper l r → Y.upper k t → Z.upper d a → W.upper (l*k*d) (r*t*a) := by
  constructor
  · intro h l k d r t a hl hk hd x y z
    exact h (Nat.mul_pos (Nat.mul_pos hl hk) hd) (mul_upper (Nat.mul_pos hl hk) hd
      (mul_upper hl hk x y) z)
  intro h
  apply le_mul.mpr
  intro D K U T hd hk g z
  apply W.closed (Nat.mul_pos hd hk)
  intro m hm
  have ht := Nat.succ_pos T
  have hn := Nat.mul_pos hm ht
  obtain ⟨⟨x,y⟩,e⟩ := g (m*(T+1)) hn
  change (x.num*y.num)*(m*(T+1)*D) ≤ (m*(T+1)*U+1)*(x.den*y.den) at e
  apply W.mono (Nat.mul_pos (Nat.mul_pos x.pos y.pos) hk) (Nat.mul_pos hm (Nat.mul_pos hd hk))
    _ (h _ _ _ _ _ _ x.pos y.pos hk x.ok y.ok z)
  have err : (m*(T+1)*U+1)*T ≤ (m*(U*T)+1)*(T+1) := by
    rw [Nat.add_mul _ 1 T, Nat.one_mul, Nat.add_mul (m*(U*T)), Nat.one_mul]
    exact Nat.add_le_add (Nat.le_of_eq (by ac_rfl)) (Nat.le_succ _)
  apply Nat.le_of_mul_le_mul_right (c := T+1) _ ht
  calc
    _ = (x.num*y.num*(m*(T+1)*D))*(T*K) := by ac_rfl
    _ ≤ ((m*(T+1)*U+1)*(x.den*y.den))*(T*K) := Nat.mul_le_mul_right _ e
    _ = ((m*(T+1)*U+1)*T)*(x.den*y.den*K) := by ac_rfl
    _ ≤ ((m*(U*T)+1)*(T+1))*(x.den*y.den*K) := Nat.mul_le_mul_right _ err
    _ = _ := by ac_rfl

theorem mul_assoc (X Y Z : NNcut) : mul (mul X Y) Z = mul X (mul Y Z) := by
  apply mul_ext
  · rw [mul_comm X (mul Y Z)]
    apply le_mul3.mpr
    intro l k d r t a hl hk hd y z x
    rw [Nat.mul_comm _ d, ← Nat.mul_assoc, Nat.mul_comm _ a, ← Nat.mul_assoc]
    exact mul_upper (Nat.mul_pos hd hl) hk (mul_upper hd hl x y) z
  · apply le_mul3.mpr
    intro l k d r t a hl hk hd x y z
    rw [Nat.mul_assoc, Nat.mul_assoc r]
    exact mul_upper hl (Nat.mul_pos hk hd) x (mul_upper hk hd y z)

theorem mul_left_comm (X Y Z : NNcut) : mul X (mul Y Z) = mul Y (mul X Z) := by
  rw [← mul_assoc, mul_comm X Y, mul_assoc]

theorem mul_shuffle (X Y Z W : NNcut) :
    mul (mul X Y) (mul Z W) = mul (mul X Z) (mul Y W) := by
  rw [mul_assoc X Y, mul_left_comm Y Z, ← mul_assoc X Z]

theorem rat_mul_lower {a b d e : Nat} {hd : 0 < d} {he : 0 < e}
    (x : (rat a d hd).Le X) (y : (rat b e he).Le Y) :
    (rat (a*b) (d*e) (Nat.mul_pos hd he)).Le (mul X Y) := by
  apply le_mul.mpr
  intro l k r t hl hk u v
  have f : a*l ≤ r*d := x hl u
  have g : b*k ≤ t*e := y hk v
  change a*b*(l*k) ≤ r*t*(d*e)
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul f g

theorem mul_rat (a b d e : Nat) (hd : 0 < d) (he : 0 < e) :
    mul (rat a d hd) (rat b e he) = rat (a*b) (d*e) (Nat.mul_pos hd he) := by
  apply ext
  intro l r
  by_cases hl : 0 < l
  · have f : (mul (rat a d hd) (rat b e he)).Le (rat (a*b) (d*e) (Nat.mul_pos hd he)) :=
      le_rat.mpr (mul_upper hd he (le_rat.mp (le_refl _)) (le_rat.mp (le_refl _)))
    exact ⟨(rat_mul_lower (le_refl _) (le_refl _)) hl,f hl⟩
  · have e0 : l=0 := by omega
    subst l
    exact ⟨fun _ => (show a*b*0 ≤ r*(d*e) by simp), fun _ => mul_zero_den _ _ _⟩

theorem rat_le_of_not_upper (hl : 0 < L) (h : ¬X.upper L R) :
    (rat R L hl).Le X := by
  intro k t hk u
  change R*k ≤ t*L
  exact Nat.le_of_not_lt (fun e => h (X.mono hk hl (Nat.le_of_lt e) u))

def Positive (X : NNcut) : Prop := ¬X.upper 1 0

theorem positive_iff : X.Positive ↔ ∃ d, ∃ hd : 0 < d, (rat 1 d hd).Le X := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro ne
    apply h
    apply X.closed (by decide)
    intro n hn
    simp only [Nat.mul_one, Nat.mul_zero, Nat.zero_add]
    exact Classical.byContradiction fun u => ne ⟨n,hn,rat_le_of_not_upper hn u⟩
  · rintro ⟨d,hd,g⟩ e
    have f : 1*1 ≤ 0*d := g (by decide) e
    simp at f

theorem Positive.mul (x : X.Positive) (y : Y.Positive) : (mul X Y).Positive := by
  obtain ⟨d,hd,u⟩ := positive_iff.mp x
  obtain ⟨e,he,v⟩ := positive_iff.mp y
  exact positive_iff.mpr ⟨d*e,Nat.mul_pos hd he,rat_mul_lower u v⟩

theorem Positive.mono (x : X.Positive) (h : X.Le Y) : Y.Positive :=
  fun g => x (h (by decide) g)

theorem positive_of_rat {a d : Nat} {hd : 0 < d} (ha : 0 < a)
    (h : (rat a d hd).Le X) : X.Positive := by
  intro e
  have f : a*1 ≤ 0*d := h (by decide) e
  rw [Nat.mul_one, Nat.zero_mul] at f
  exact Nat.not_le_of_gt ha f

/-- If multiplying both sides by the same positive cut yields an inequality,
cancel it. The test grid is chosen so that its lower numerator exceeds nR,
where n is the closure precision and R the trial upper numerator of Y. -/
theorem mul_cancel_right (z : Z.Positive) (h : (mul X Z).Le (mul Y Z)) : X.Le Y := by
  obtain ⟨d,hd,w⟩ := positive_iff.mp z
  intro l r hl y
  apply X.closed hl
  intro n hn
  let k := (n*r+2)*d
  have hk : 0 < k := Nat.mul_pos (by omega) hd
  let g := Z.grid k hk
  have zg : Z.upper k g := Z.grid_upper _ hk
  have gl : n*r+2 ≤ g := by
    have e : 1*k ≤ g*d := w hk zg
    rw [Nat.one_mul] at e
    exact Nat.le_of_mul_le_mul_right e hd
  have zl : (rat (g-1) k hk).Le Z := fun hu u => Z.grid_lower hk hu u
  apply Classical.byContradiction
  intro bad
  have a : (rat (n*r+1) (n*l) (Nat.mul_pos hn hl)).Le X := rat_le_of_not_upper (Nat.mul_pos hn hl) bad
  have b : (rat ((n*r+1)*(g-1)) (n*l*k) (Nat.mul_pos (Nat.mul_pos hn hl) hk)).Le (mul Y Z) := Le.trans (rat_mul_lower a zl) h
  have e : (n*r+1)*(g-1)*(l*k) ≤ r*g*(n*l*k) :=
    b (Nat.mul_pos hl hk) (mul_upper hl hk y zg)
  have f : (n*r+1)*(g-1) ≤ n*r*g := by
    apply Nat.le_of_mul_le_mul_right (c := l*k) _ (Nat.mul_pos hl hk)
    exact Nat.le_trans e (Nat.le_of_eq (by ac_rfl))
  have p : g-1+1 = g := by omega
  have q := congrArg (fun t => n*r*t) p
  dsimp only at q
  rw [Nat.mul_add, Nat.mul_one] at q
  rw [Nat.add_mul, Nat.one_mul] at f
  omega

theorem mul_cancel_left (z : Z.Positive) (h : (mul Z X).Le (mul Z Y)) : X.Le Y := by
  rw [mul_comm Z X, mul_comm Z Y] at h
  exact mul_cancel_right z h

theorem mul_le_mul_right_iff (z : Z.Positive) : (mul X Z).Le (mul Y Z) ↔ X.Le Y :=
  ⟨mul_cancel_right z, fun g => g.mul (le_refl Z)⟩

theorem mul_le_mul_left_iff (z : Z.Positive) : (mul Z X).Le (mul Z Y) ↔ X.Le Y :=
  ⟨mul_cancel_left z, fun g => mul_mono (le_refl Z) g⟩

theorem grid_lower_le (X : NNcut) {n : Nat} (hn : 0 < n) :
    (rat (X.grid n hn - 1) n hn).Le X :=
  fun hu u => X.grid_lower hn hu u

theorem grid_upper_linear (X : NNcut) {n : Nat} (hn : 0 < n) :
    X.grid n hn ≤ n * X.grid 1 (by decide) := by
  apply X.grid_le hn
  simpa using rescale (X.grid_upper 1 (by decide)) (by decide) hn

private theorem product_error (a b : Nat) :
    a*b ≤ (a-1)*(b-1)+(a+b) := by
  cases a with
  | zero => simp
  | succ a =>
    cases b with
    | zero => simp
    | succ b =>
      simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ]
      omega

/-- An exact lower-grid test for a product. In particular, applying
this to X=Y converts scalar midpoint tests to inequalities of cuts. -/
theorem mul_upper_iff_grid (hl : 0 < L) :
    (mul X Y).upper L R ↔
    ∀ n (hn : 0 < n), (X.grid n hn - 1)*(Y.grid n hn - 1)*L ≤ R*(n*n) := by
  constructor
  · intro h n hn
    exact rat_mul_lower (X.grid_lower_le hn) (Y.grid_lower_le hn) hl h
  intro h
  apply closed _ hl
  intro m hm
  let c := X.grid 1 (by decide) + Y.grid 1 (by decide) + 1
  have hc : 0 < c := Nat.succ_pos _
  let n := m*L*c
  have hn : 0 < n := Nat.mul_pos (Nat.mul_pos hm hl) hc
  have e : X.grid n hn + Y.grid n hn ≤ n*c := by
    unfold c
    rw [Nat.mul_add, Nat.mul_add]
    exact Nat.le_trans (Nat.add_le_add (X.grid_upper_linear hn) (Y.grid_upper_linear hn))
      (Nat.le_add_right _ _)
  apply mono _ (Nat.mul_pos hn hn) (Nat.mul_pos hm hl) _
    (mul_upper hn hn (X.grid_upper n hn) (Y.grid_upper n hn))
  apply Nat.le_trans (Nat.mul_le_mul_right _ (product_error _ _))
  rw [Nat.add_mul, Nat.add_mul (m*R), Nat.one_mul]
  apply Nat.add_le_add
  · simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul_left m (h n hn)
  · exact Nat.le_trans (Nat.mul_le_mul_right _ e) (Nat.le_of_eq (by unfold n; ac_rfl))

theorem le_mul_of_grid
    (h : ∀ n (hn : 0 < n), Z.upper (n*n) (X.grid n hn * Y.grid n hn)) : Z.Le (mul X Y) := by
  apply le_mul.mpr
  intro l k r t hl hk u v
  have hn := Nat.mul_pos hl hk
  have x : X.grid (l*k) hn ≤ k*r := by
    apply X.grid_le hn
    rw [Nat.mul_comm l k]
    exact rescale u hl hk
  have y := Y.grid_le hn (rescale v hk hl)
  apply Z.mono (Nat.mul_pos hn hn) hn _ (h _ hn)
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul x y)) (Nat.le_of_eq (by ac_rfl))

/-- Multiplication by a strictly positive rational value can be moved
across a rational upper test by cross multiplication. -/
theorem mul_rat_upper_iff {a d : Nat} {hd : 0 < d} (ha : 0 < a) (hl : 0 < L) :
    (mul X (rat a d hd)).upper L R ↔ X.upper (L*a) (R*d) := by
  constructor
  · intro h
    apply (le_rat (hd := Nat.mul_pos hl ha)).mp
    apply mul_cancel_right (positive_of_rat ha (le_refl (rat a d hd)))
    rw [mul_rat]
    apply le_rat.mpr
    exact mono _ hl (Nat.mul_pos (Nat.mul_pos hl ha) hd) (Nat.le_of_eq (by ac_rfl)) h
  · intro h
    have u := mul_upper (Nat.mul_pos hl ha) hd h (le_rat.mp (le_refl (rat a d hd)))
    exact mono _ (Nat.mul_pos (Nat.mul_pos hl ha) hd) hl (Nat.le_of_eq (by ac_rfl)) u

end StageZero.NNcut

end


/-! ## CutInterpolation -/
section

/-!
Concrete closed-cut specialization of the interpolation inequalities.
Only the interval t ≤ j ≤ k needs strictly positive M j. A positive
error atom in M suffices. No positivity condition is imposed on the
underlying return norms.
-/
namespace StageZero.NNcut
namespace Interpolation

private abbrev Pos := {X : NNcut // X.Positive}
private local instance : LE Pos := ⟨fun x y => x.val.Le y.val⟩
private noncomputable local instance : Mul Pos :=
  ⟨fun x y => ⟨mul x.val y.val, x.property.mul y.property⟩⟩

private theorem laws : PositiveProduct Pos where
  total x y := Le.total x.val y.val
  trans h g := Le.trans h g
  comm x y := by
    change (mul x.val y.val).Le (mul y.val x.val)
    rw [mul_comm]
    exact le_refl _
  assoc x y z := by
    change (mul (mul x.val y.val) z.val).Le (mul x.val (mul y.val z.val))
    rw [mul_assoc]
    exact le_refl _
  mono h z := mul_mono h (le_refl z.val)
  cancel {a b c} h := mul_cancel_right c.property h

/-- Natural powers of a closed cut. -/
noncomputable def ratePow (c : NNcut) : Nat → NNcut
  | 0 => rat 1 1 (by decide)
  | n+1 => mul (ratePow c n) c

theorem ratePow_pos {c : NNcut} (hc : c.Positive) (n : Nat) :
    (ratePow c n).Positive := by
  induction n with
  | zero =>
    rw [ratePow]
    exact positive_of_rat (by decide : 0 < 1) (le_refl _)
  | succ _ h => rw [ratePow]; exact h.mul hc

private theorem unit (X : NNcut) :
    (mul X (rat 1 1 (by decide))).Le X ∧ X.Le (mul X (rat 1 1 (by decide))) := by
  constructor
  · intro l r hl h
    have e := mul_upper hl (by decide : 0 < 1) h
      (show (rat 1 1 (by decide)).upper 1 1 from Nat.le_refl _)
    simpa only [Nat.mul_one] using e
  · apply le_mul.mpr
    intro l k r t hl hk x o
    have ho : 1*k ≤ t*1 := o
    rw [Nat.one_mul, Nat.mul_one] at ho
    apply X.mono hl (Nat.mul_pos hl hk) _ x
    exact Nat.le_trans (Nat.mul_le_mul_left r (Nat.mul_le_mul_left l ho))
      (Nat.le_of_eq (by ac_rfl))

theorem ratePow_add (c : NNcut) (a b : Nat) :
    (mul (ratePow c a) (ratePow c b)).Le (ratePow c (a+b)) ∧
    (ratePow c (a+b)).Le (mul (ratePow c a) (ratePow c b)) := by
  induction b with
  | zero => exact unit _
  | succ b h =>
    simp only [Nat.add_succ,ratePow,← mul_assoc]
    exact ⟨mul_mono h.1 (le_refl _),mul_mono h.2 (le_refl _)⟩

theorem ratePow_rat (a d : Nat) (hd : 0 < d) (n : Nat) :
    ratePow (rat a d hd) n = rat (a^n) (d^n) (Nat.pow_pos hd) := by
  induction n with
  | zero => simp only [ratePow, Nat.pow_zero]
  | succ n h => simp only [ratePow, h, mul_rat, Nat.pow_succ]

/-- Concrete interpolation without division, including the k-2 case
whenever t ≤ k-2. The two conclusions are valid simultaneously. -/
theorem bounds {M : Nat → NNcut} {c : NNcut} {t k : Nat}
    (hc : c.Positive) (tk : t ≤ k)
    (pos : ∀ j, t ≤ j → j ≤ k → (M j).Positive)
    (mid : ∀ j, t < j → j < k → (mul (M j) (M j)).Le (mul (M (j-1)) (M (j+1))))
    (terminal : (mul (M t) (ratePow c (k-t))).Le (M k)) :
    (∀ j, t ≤ j → j ≤ k → (mul (M j) (ratePow c (k-j))).Le (M k)) ∧
    (∀ p q, t ≤ p → t ≤ q → p+q=k →
      (mul (mul (M p) (M q)) (ratePow c t)).Le (mul (M t) (M k))) := by
  let U : Nat → Pos := fun j => ⟨M (min k (max t j)), pos _ (by omega) (by omega)⟩
  have at_j (j : Nat) (lo : t ≤ j) (hi : j ≤ k) : (U j).val = M j := by
    change M (min k (max t j)) = M j
    rw [Nat.max_eq_right lo, Nat.min_eq_right hi]
  let C : Nat → Pos := fun n => ⟨ratePow c n, ratePow_pos hc n⟩
  have geo : GeometricRate C :=
    ⟨fun a b => (ratePow_add c a b).1, fun a b => (ratePow_add c a b).2⟩
  have cv : DiscreteLogConvex U t k := by
    intro j lo hi
    change (mul (U j).val (U j).val).Le (mul (U (j-1)).val (U (j+1)).val)
    rw [at_j j (by omega) (by omega), at_j (j-1) (by omega) (by omega),
      at_j (j+1) (by omega) (by omega)]
    exact mid j lo hi
  have end_le : U t * C (k-t) ≤ U k := by
    change (mul (U t).val (ratePow c (k-t))).Le (U k).val
    rw [at_j t (Nat.le_refl _) tk, at_j k tk (Nat.le_refl _)]
    exact terminal
  constructor
  · intro j lo hi
    have h : U j * C (k-j) ≤ U k := cv.rate_endpoint laws geo end_le lo hi
    change (mul (U j).val (ratePow c (k-j))).Le (U k).val at h
    rwa [at_j j lo hi, at_j k tk (Nat.le_refl _)] at h
  · intro p q lo hi len
    have h : U p * U q * C t ≤ U t * U k := cv.rate_split laws geo end_le lo hi len
    change (mul (mul (U p).val (U q).val) (ratePow c t)).Le
      (mul (U t).val (U k).val) at h
    rwa [at_j p lo (by omega), at_j q hi (by omega),
      at_j t (Nat.le_refl _) tk, at_j k tk (Nat.le_refl _)] at h

/-- A bound M t ≤ D c^t converts the split conclusion into the direct
charge M p M q ≤ D M k for the recurrence. -/
theorem charge {X Y T K D c : NNcut} {t : Nat}
    (hc : c.Positive) (split : (mul (mul X Y) (ratePow c t)).Le (mul T K))
    (cap : T.Le (mul D (ratePow c t))) :
    (mul X Y).Le (mul D K) := by
  apply mul_cancel_right (ratePow_pos hc t)
  have h : (mul (mul X Y) (ratePow c t)).Le (mul (mul D (ratePow c t)) K) := split.trans (mul_mono cap (le_refl K))
  rwa [mul_assoc D (ratePow c t) K, mul_comm (ratePow c t) K, ← mul_assoc] at h

/-- The two charges used in the finite-window contradiction under the
large-moment hypothesis. The input F may be the return-norm sequence.
It may vanish, even throughout the high-girth initial segment. -/
theorem stage {M F : Nat → NNcut} {c D : NNcut} {t k : Nat}
    (hc : c.Positive) (ht : 2 ≤ t) (hk : 2*t < k)
    (pos : ∀ j, t ≤ j → j ≤ k → (M j).Positive)
    (mid : ∀ j, t < j → j < k → (mul (M j) (M j)).Le (mul (M (j-1)) (M (j+1))))
    (dom : ∀ j, t ≤ j → j ≤ k → (F j).Le (M j))
    (small : (M t).Le (ratePow c (t-1)))
    (cap : (M t).Le (mul D (ratePow c t)))
    (large : (ratePow c (k-1)).Le (M k)) :
    (mul (F (k-2)) (mul c c)).Le (M k) ∧
    (∀ p q, t ≤ p → t ≤ q → p+q=k → (mul (F p) (F q)).Le (mul D (M k))) := by
  have terminal : (mul (M t) (ratePow c (k-t))).Le (M k) := by
    apply Le.trans (mul_mono small (le_refl _))
    apply Le.trans (ratePow_add c (t-1) (k-t)).1
    rwa [show t-1+(k-t) = k-1 by omega]
  obtain ⟨short,long⟩ := bounds hc (by omega) pos mid terminal
  constructor
  · have c1 : c.Le (ratePow c 1) := by
      change c.Le (mul (rat 1 1 (by decide)) c)
      rw [mul_comm]
      exact (unit c).2
    have c2 : (mul c c).Le (ratePow c (k-(k-2))) := by
      rw [show k-(k-2) = 1+1 by omega]
      exact Le.trans (mul_mono c1 c1) (ratePow_add c 1 1).1
    intro l r hl u
    exact Le.trans (mul_mono (dom _ (by omega : t ≤ k-2) (by omega)) c2)
      (short _ (by omega) (by omega)) hl u
  · intro p q hp hq len
    exact Le.trans (mul_mono (dom p hp (by omega)) (dom q hq (by omega)))
      (charge hc (long p q hp hq len) cap)

end Interpolation
end StageZero.NNcut

end


/-! ## Graph -/
section

namespace StageZero
variable {V : Type} {E : V → V → Prop} {t k : Nat}

theorem short_radius (F : Frame E) (xs : List V) (nd : xs.Nodup) (all : ∀ i, i ∈ xs)
    (g : High E t) (hk : 0 < k) (ht : k ≤ t) :
    (powerRadius F xs all k).upper 1 0 := by
  classical
  let C := catalog E xs all
  apply (power_control F C xs nd all k hk 1 0).mpr
  intro u v
  simp [ret, short_empty C u F.ir g hk ht, act, energy]

/-- No auxiliary decomposition, norm or enumeration premise. -/
theorem graph_recurrence (E : V → V → Prop) (xs : List V) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (sym : ∀ {u v}, E u v → E v u) (ir : ∀ u, ¬ E u u)
    (g : High E t) (ht : 2 ≤ t) :
    let r := powerRadius (Frame.ofList (E := E) xs all (fun {_ _} => sym) ir) xs all
    (∀ j, 0 < j → j ≤ t → (r j).upper 1 0) ∧
    (∀ j, 2*t < j → ¬ Cycle E j → (r j).Le (NNcut.chargeCut r j (lengths t j))) := by
  let F := Frame.ofList (E := E) xs all (fun {_ _} => sym) ir
  exact ⟨fun _ hj h => short_radius F xs nd all g hj h,
    fun _ hj h => equation_three F xs nd all g ht hj h⟩

theorem cycle_of_failure (F : Frame E) (xs : List V) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (g : High E t) (ht : 2 ≤ t) (hk : 2*t < k)
    (fail : ¬ (powerRadius F xs all k).Le
      (NNcut.chargeCut (powerRadius F xs all) k (lengths t k))) : Cycle E k :=
  Classical.byContradiction fun absent => fail (equation_three F xs nd all g ht hk absent)
end StageZero

end


/-! ## PlacementBudget -/
section

namespace StageZero

/- Sum q+1 over t < q ≤ n. In the long sum q = k-p, n = k-(t+1).
   There are q+1 possible positions i = 0,...,q. -/
def slots (t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => slots t n + (if t < n+1 then n+2 else 0)

theorem triangle (t n : Nat) : 2 * slots t n ≤ (n+1)*(n+2) := by
  induction n with
  | zero => simp [slots]
  | succ n ih =>
    have eq : (n+2)*(n+3) = (n+1)*(n+2) + 2*(n+2) := by
      rw [Nat.mul_comm (n+1) (n+2), Nat.mul_comm 2 (n+2), ← Nat.mul_add]
    rw [show n.succ+1=n+2 by omega,show n.succ+2=n+3 by omega,eq,slots]
    split <;> omega

theorem count_with_error (k t : Nat) (ht : 2 ≤ t) (hk : 2*t < k) :
    2*(slots t (k-(t+1))+1) ≤ k*k := by
  have bound := triangle t (k-(t+1))
  have cmp := Nat.mul_le_mul (show k-(t+1)+1 ≤ k-1 by omega)
    (show k-(t+1)+2 ≤ k by omega)
  rw [Nat.sub_mul k 1 k,Nat.one_mul] at cmp
  have size := Nat.le_mul_of_pos_right k (by omega : 0 < k)
  omega

/- The inequality includes one additional charge D for the Laurent error.
   Parameterizing the exponent keeps the proof independent of huge numerals. -/
theorem scaled_budget (k t e : Nat) (ht : 2 ≤ t) (hk : 2*t < k)
    (cap : k ≤ 2^e) :
    8*(slots t (k-(t+1))+1) ≤ 2^(2*e+2) := by
  have h := Nat.le_trans (count_with_error k t ht hk) (Nat.mul_le_mul cap cap)
  rw [Nat.pow_add, Nat.mul_comm 2 e, Nat.pow_mul, Nat.pow_two (2^e)]
  omega

set_option exponentiation.threshold 33000 in
theorem stage_zero_budget (k : Nat) (hk : 2*65536 < k) (cap : k ≤ 2^16333) :
    8*(slots 65536 (k-65537)+1) ≤ 2^32668 :=
  scaled_budget k 65536 16333 (by decide) hk cap

/- Cross multiplication of 1/(2*(999/1000)^2) + 1/8 < 63/100. -/
theorem final_margin :
    100*(8*1000^2 + 2*999^2) < 63*(8*2*999^2) := by decide

end StageZero

end


/-! ## Lower -/
section

namespace StageZero
namespace NNcut
variable {k : Nat} {qs : List Nat} {r : Nat → NNcut} {a d : Nat}

/-- A uniform upper bound on all lower-grid evaluations suffices.
The proved grid gap shrinks to zero. -/
theorem charge_lower_test (hd : 0 < d)
    (h : ∀ L (hl : 0 < L), chargeNum k qs L (fun j => (r j).grid L hl - 1) * d
      ≤ a * (2*L*L)) : (chargeCut r k qs).upper d a := by
  let b := fun j => (r j).grid 1 (by decide)
  let c := 1+2*sumN qs (fun q => (q+1)*(b (k-q)+b q))
  apply closed _ hd
  intro n hn
  let L := n*d*c
  have hc : 0 < c := by unfold c; omega
  have hl : 0 < L := Nat.mul_pos (Nat.mul_pos hn hd) hc
  have hg := chargeCut_gap r k qs L hl
  have hu := (chargeCut_sandwich r k qs L hl).2
  apply mono _ (Nat.mul_pos (Nat.mul_pos (by decide) hl) hl) (Nat.mul_pos hn hd) _ hu
  apply Nat.le_trans (Nat.mul_le_mul_right _ hg)
  dsimp only
  rw [Nat.add_mul, Nat.add_mul (n*a) 1,Nat.one_mul]
  apply Nat.add_le_add
  · simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left n (h L hl)
  · change L * c * (n*d) ≤ 2*L*L
    rw [show L*c*(n*d) = L*L by unfold L; ac_rfl]
    exact Nat.mul_le_mul_right L (by omega)
end NNcut

theorem sn_append {X : Type} (xs ys : List X) (f : X → Nat) :
    sumN (xs ++ ys) f = sumN xs f + sumN ys f := by
  induction xs <;> simp_all [Nat.add_assoc]

theorem sn_filter {X : Type} (xs : List X) (p : X → Bool) (f : X → Nat) :
    sumN (xs.filter p) f = sumN xs (fun x => if p x then f x else 0) := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases h : p x <;> simp [h,ih]

theorem lengths_sum (t k : Nat) :
    sumN (lengths t k) (fun q => q+1) = slots t (k-(t+1)) := by
  have step : ∀ m, sumN (List.range (m+1)) (fun q => if t < q then q+1 else 0) = slots t m := by
    intro m
    induction m with
    | zero => simp [slots,show List.range 1 = [0] by decide]
    | succ m ih =>
      rw [List.range_succ, sn_append,ih,slots]
      simp
  rw [← step]
  unfold lengths
  rw [sn_filter]
  have cmp : k-(t+1)+1 ≤ k+1 := by omega
  have ext : ∀ n m, m ≤ n → ∀ f : Nat → Nat,
      sumN (List.range m) f = sumN (List.range n) (fun q => if q < m then f q else 0) := by
    intro n
    induction n with
    | zero =>
      intro m h f
      simp [show m = 0 by omega]
    | succ n ih =>
      intro m h f
      by_cases e : m = n+1
      · subst m
        apply sn_congr
        intro q hq
        rw [if_pos (List.mem_range.mp hq)]
      conv =>
        rhs
        rw [List.range_succ, sn_append]
      simp only [sn_cons,sn_nil,if_neg (show ¬ n<m by omega),Nat.add_zero]
      exact ih m (by omega) f
  rw [ext (k+1) _ cmp,ext (k+1) k (by omega)]
  apply sn_congr
  intro q _
  simp only [decide_eq_true_eq]
  split <;> split <;> try split
  all_goals (try split)
  all_goals omega
end StageZero

end


/-! ## Margin -/
section

namespace StageZero
open NNcut
variable {t k B L d m : Nat}

private theorem reduce_constants {x y z : Nat}
    (s : 999^2*x ≤ 1000^2*z) (h : 8*y ≤ z) :
    (x + 2*y)*100 ≤ 63*(2*z) := by omega

theorem charge_arithmetic (a : Nat → Nat)
    (hB : 0 < B) (budget : 8 * slots t (k-(t+1)) ≤ B)
    (sh : a (k-2) * (999^2*d) ≤ 1000^2*m*L)
    (lo : ∀ q, q ∈ lengths t k → a (k-q)*a q * (B*d) ≤ m*(L*L)) :
    chargeNum k (lengths t k) L a * (100*d) ≤ 63*m*(2*L*L) := by
  let s := sumN (lengths t k) (fun q => (q+1)*a (k-q)*a q)
  have h : s*(B*d) ≤ slots t (k-(t+1)) * (m*(L*L)) := by
    unfold s
    rw [← lengths_sum, ← sn_mul, ← sn_mul]
    apply sn_le
    intro q hq
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (q+1) (lo q hq)
  have l : 8*(s*d) ≤ m*(L*L) := by
    apply Nat.le_of_mul_le_mul_right _ hB
    calc
      _ = 8*(s*(B*d)) := by ac_rfl
      _ ≤ 8*(slots t (k-(t+1)) * (m*(L*L))) := Nat.mul_le_mul_left _ h
      _ = m*(L*L) * (8*slots t (k-(t+1))) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ budget
  have g : 999^2*(L*a (k-2)*d) ≤ 1000^2*(m*(L*L)) := by
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left L sh
  change (L*a (k-2) + 2*s)*(100*d) ≤ _
  rw [Nat.mul_comm 100 d,← Nat.mul_assoc,Nat.add_mul,Nat.mul_assoc 2 s]
  exact Nat.le_trans (reduce_constants g l) (Nat.le_of_eq (by ac_rfl))

theorem low_product (X Y : NNcut) (hl : 0 < L) (hd : 0 < d) (h : (mul X Y).upper d m) :
    (X.grid L hl - 1) * (Y.grid L hl - 1) * d ≤ m * (L*L) := by
  have lx : (rat (X.grid L hl - 1) L hl).Le X := fun hu u => X.grid_lower hl hu u
  have ly : (rat (Y.grid L hl - 1) L hl).Le Y := fun hu u => Y.grid_lower hl hu u
  exact rat_mul_lower lx ly hd h

theorem charge_bound (r : Nat → NNcut) (M : NNcut)
    (hB : 0 < B) (budget : 8 * slots t (k-(t+1)) ≤ B)
    (sh : (r (k-2)).Le (mul (rat (1000^2) (999^2) (by decide)) M))
    (lo : ∀ q, q ∈ lengths t k →
      (mul (r (k-q)) (r q)).Le (mul (rat 1 B hB) M)) :
    (chargeCut r k (lengths t k)).Le (mul (rat 63 100 (by decide)) M) := by
  apply le_mul.mpr
  intro l d' u m' hl hd' hu hm
  have hc : (chargeCut r k (lengths t k)).upper (100*d') (63*m') := by
    apply charge_lower_test (Nat.mul_pos (by decide) hd')
    intro n hn
    apply charge_arithmetic _ hB budget
    · exact (r (k-2)).grid_lower hn (Nat.mul_pos (by decide) hd')
        (sh (Nat.mul_pos (by decide) hd')
          (mul_upper (by decide) hd' (show 1000^2*999^2 ≤ 1000^2*999^2 from Nat.le_refl _) hm))
    · intro q hq
      have u' := mul_upper (X := rat 1 B hB) (R := 1) hB hd' (Nat.le_refl _) hm
      rw [Nat.one_mul] at u'
      exact low_product _ _ hn (Nat.mul_pos hB hd') ((lo _ hq) (Nat.mul_pos hB hd') u')
  apply mono _ (Nat.mul_pos (by decide) hd') (Nat.mul_pos hl hd') _ hc
  change 63*l ≤ u*100 at hu
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_right (m'*d') hu

theorem impossible (M : NNcut) (pos : M.Positive) {x : NNcut}
    (lower : (mul (rat 7 8 (by decide)) M).Le x)
    (upper : x.Le (mul (rat 63 100 (by decide)) M)) : False := by
  have e : (rat 7 8 (by decide)).Le (rat 63 100 (by decide)) := mul_cancel_right pos (lower.trans upper)
  have f : 7*100 ≤ 63*8 := e (by decide : 0 < 100) (R := 63) (Nat.le_refl _)
  omega
end StageZero

end


/-! ## Conflict -/
section

namespace StageZero
open NNcut NNcut.Interpolation
variable {X Y c : NNcut} {B t k : Nat}

/-- Clear the reciprocal c^2 using c ≥ 999/1000. -/
theorem reciprocal_square (rate : (rat 999 1000 (by decide)).Le c)
    (sh : (mul X (mul c c)).Le Y) :
    X.Le (mul (rat (1000^2) (999^2) (by decide)) Y) := by
  let a := rat 999 1000 (by decide)
  let z := rat (1000^2) (999^2) (by decide)
  have h : (mul X (mul a a)).Le Y :=
    Le.trans (mul_mono (le_refl _) (mul_mono rate rate)) sh
  have u : X.Le (mul X (mul (mul a a) z)) := by
    unfold a z
    rw [mul_rat,mul_rat]
    apply le_mul.mpr
    intro l d r m hl hd x h'
    change (999*999*1000^2)*d ≤ m*(1000*1000*999^2) at h'
    have hm : d ≤ m := by omega
    apply X.mono hl (Nat.mul_pos hl hd) _ x
    exact Nat.le_trans (Nat.mul_le_mul_left r (Nat.mul_le_mul_left l hm)) (Nat.le_of_eq (by ac_rfl))
  rw [← mul_assoc] at u
  rw [mul_comm _ Y]
  intro l d hl hd
  exact Le.trans u (mul_mono h (le_refl z)) hl hd

theorem certificate_conflict (r M : Nat → NNcut)
    (ht : 2 ≤ t) (hk : 2*t < k) (hB : 0 < B)
    (budget : 8*slots t (k-(t+1)) ≤ B)
    (rate : (rat 999 1000 (by decide)).Le c)
    (pos : ∀ j, t ≤ j → j ≤ k → (M j).Positive)
    (mid : ∀ j, t < j → j < k → (mul (M j) (M j)).Le (mul (M (j-1)) (M (j+1))))
    (dom : ∀ j, t ≤ j → j ≤ k → (r j).Le (M j))
    (small : (M t).Le (ratePow c (t-1)))
    (cap : (M t).Le (mul (rat 1 B hB) (ratePow c t)))
    (large : (ratePow c (k-1)).Le (M k))
    (even_lower : (mul (rat 7 8 (by decide)) (M k)).Le (r k)) :
    ¬ (r k).Le (chargeCut r k (lengths t k)) := by
  intro recurs
  obtain ⟨short,long⟩ := stage (positive_of_rat (by decide : 0 < 999) rate)
    ht hk pos mid dom small cap large
  apply impossible (M k) (pos k (by omega) (by omega)) even_lower
  apply Le.trans recurs
  apply charge_bound r _ hB budget (reciprocal_square rate short)
  intro q hq
  have := len_mem.mp hq
  intro l d hl hd
  exact long (k-q) q (by omega) (by omega) (by omega) hl hd
end StageZero

end


/-! ## ErrorBudget -/
section

namespace StageZero
open NNcut NNcut.Interpolation

/-- M ≤ X + Y, expressed using all common-denominator upper bounds. -/
def PlusBound (M X Y : NNcut) : Prop :=
  ∀ d a b, 0 < d → X.upper d a → Y.upper d b → M.upper d (a+b)

theorem PlusBound.at_zero {M X Y : NNcut} (h : PlusBound M X Y) (hz : X.upper 1 0) :
    M.Le Y := by
  intro d r hd hr
  have hx : X.upper d 0 := X.mono (by decide) hd (by simp) hz
  simpa only [Nat.zero_add] using h d 0 r hd hx hr

theorem PlusBound.absorb {M X Y : NNcut} (h : PlusBound M X Y)
    (small : Y.Le (mul (rat 1 8 (by decide)) M)) :
    (mul (rat 7 8 (by decide)) M).Le X := by
  intro d r hd hr
  rw [mul_comm,mul_rat_upper_iff (by decide) hd]
  apply M.closed (Nat.mul_pos hd (by decide))
  intro n hn
  let L := n*(d*7)
  have hl : 0 < L := Nat.mul_pos hn (Nat.mul_pos hd (by decide))
  let g := M.grid L hl
  have hi : Y.upper (8*L) g := by
    apply small (Nat.mul_pos (by decide) hl)
    have e := mul_upper (X := rat 1 8 (by decide)) (R := 1) (by decide : 0 < 8) hl
      (Nat.le_refl _) (M.grid_upper L hl)
    rwa [Nat.one_mul] at e
  have hx : X.upper (8*L) (56*(n*r)) :=
    X.mono hd (Nat.mul_pos (by decide) hl)
      (Nat.le_of_eq (by unfold L; rw [show 56=8*7 by decide]; ac_rfl)) hr
  have low := M.grid_lower hl (Nat.mul_pos (by decide) hl) (h _ _ _ (Nat.mul_pos (by decide) hl) hx hi)
  rw [← Nat.mul_assoc] at low
  have e : (g-1)*8 ≤ 56*(n*r)+g := Nat.le_of_mul_le_mul_right low hl
  apply (M.upper_iff hl).mpr
  change g ≤ n*(r*8)+1
  rw [← Nat.mul_assoc]
  omega

theorem unit_upper {X Y : NNcut} (h : Y.upper 1 1) : (mul X Y).Le X := by
  intro l r hl hx
  simpa only [Nat.mul_one] using mul_upper hl (by decide) hx h

theorem budget_rates {c e f : NNcut} {B t k : Nat} (ht : 2 ≤ t) (hk : 2*t < k)
    (top : c.upper 1 1) (hb : 0 < B) (big : 8 ≤ B)
    (cap : e.Le (mul (rat 1 B hb) (ratePow c t)))
    (growth : f.Le (mul e (ratePow c (k-t)))) :
    e.Le (ratePow c (t-1)) ∧ f.Le (mul (rat 1 8 (by decide)) (ratePow c (k-1))) := by
  have down (j : Nat) (hj : 0 < j) : (ratePow c j).Le (ratePow c (j-1)) := by
    cases j with
    | zero => omega
    | succ n =>
      rw [ratePow,Nat.succ_sub_one]
      intro l r hl hr
      exact unit_upper top hl hr
  constructor
  · intro l r hl hr
    apply cap hl
    rw [mul_comm]
    exact unit_upper (Y := rat 1 B hb) (by change 1*1 ≤ 1*B;omega) hl (down t (by omega) hl hr)
  · intro l r hl hr
    apply growth hl
    apply mul_mono cap (le_refl _) hl
    rw [mul_assoc]
    have frac : (rat 1 B hb).Le (rat 1 8 (by decide)) := by
      apply le_rat.mpr
      change 1*8 ≤ 1*B
      omega
    have hi : (mul (ratePow c t) (ratePow c (k-t))).Le (ratePow c (k-1)) := by
      apply Le.trans (ratePow_add _ _ _).1
      rw [show t+(k-t)=k by omega]
      intro l' r' hl' hr'
      exact down k (by omega) hl' hr'
    exact mul_mono frac hi hl hr

end StageZero

end


/-! ## Moments -/
section

/-!
A finite positive moment and an arbitrary bounded supremum of such moments.

For weight and base arrays w,b the j-th moment is Σᵢ wᵢ bᵢ^j.
Both arrays consist of nonnegative closed upper cuts. The moment is
defined from below by *all* rational minorants on common grids.
This includes the cases of vanishing atoms and vanishing total mass.

In the stage-zero application j = p-1. The additional error A b^(p-1)
is one more atom. No spectral representation is assumed in the proofs
about finite moment sums.
-/
namespace StageZero
namespace Moment

variable {V : Type} {xs : List V} {a b : V → Nat} {j d n L R K T H U : Nat}

def num (xs : List V) (a b : V → Nat) (j : Nat) :=
  sumN xs (fun i => a i * b i ^ j)

/-- Integer numerators at three equally spaced exponents.
The proof symmetrizes the double sum and uses only 2xy ≤ x²+y². -/
theorem num_midpoint (xs : List V) (a b : V → Nat) (j d : Nat) :
    num xs a b (j+d) * num xs a b (j+d) ≤ num xs a b j * num xs a b (j+d+d) := by
  let f := fun i => a i * b i ^ j
  let c := fun i => b i ^ d
  let g := fun i => f i * c i
  let h := fun i => f i * c i * c i
  have gp : num xs a b (j+d) = sumN xs g := by
    simp only [num, g, f, c, Nat.pow_add, Nat.mul_assoc]
  have hp : num xs a b (j+d+d) = sumN xs h := by
    simp only [num, h, f, c, Nat.pow_add, Nat.mul_assoc]
  rw [gp,hp]
  apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
  calc
    2 * (sumN xs g * sumN xs g) =
        sumN xs (fun i => sumN xs (fun r => 2 * (g i * g r))) := by
      simp only [mul_sn,sn_mul]
    _ ≤ sumN xs (fun i => sumN xs (fun r => h i * f r + f i * h r)) := by
      apply sn_le
      intro i _
      apply sn_le
      intro r _
      have t := Nat.mul_le_mul_left (f i * f r) (EuclidNat.young (c i) (c r))
      simp only [g,h,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at t ⊢
      exact t
    _ = 2 * (num xs a b j * sumN xs h) := by
      change _ = 2 * (sumN xs f * sumN xs h)
      simp only [sn_add,mul_sn,sn_mul,Nat.two_mul]
      rw [Nat.mul_comm (sumN xs h)]

/-- Monotonicity under changing the common denominator of inputs. -/
theorem num_mono {a' b' : V → Nat}
    (ha : ∀ i, i ∈ xs → a i * K ≤ a' i * L)
    (hb : ∀ i, i ∈ xs → b i * K ≤ b' i * L) :
    num xs a b j * K^(j+1) ≤ num xs a' b' j * L^(j+1) := by
  simp only [num, ← sn_mul]
  apply sn_le
  intro i hi
  have h := Nat.mul_le_mul (ha i hi) (Nat.pow_le_pow_left (hb i hi) j)
  simpa only [Nat.mul_pow,Nat.pow_succ,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h

/-- Common-grid rational lower estimates on every atom in the list. -/
def Under (xs : List V) (w : V → NNcut) (n : Nat) (hn : 0 < n) (a : V → Nat) :=
  ∀ i, i ∈ xs → (NNcut.rat (a i) n hn).Le (w i)

theorem Under.eval {w : V → NNcut} {hn : 0 < n} (lo : Under xs w n hn a)
    (i : V) (hi : i ∈ xs) (hl : 0 < L) (hu : (w i).upper L R) : a i * L ≤ R * n :=
  lo i hi hl hu

theorem under_grid (xs : List V) (w : V → NNcut) (n : Nat) (hn : 0 < n) :
    Under xs w n hn (fun i => (w i).grid n hn - 1) := by
  intro i _ l r hl hu
  exact (w i).grid_lower hn hl hu

/-- The least upper bound of the rational moments of the minorants.
The denominator is n^(j+1) for inputs on the 1/n grid. -/
def value (xs : List V) (w z : V → NNcut) (j : Nat) : NNcut where
  upper L R := ∀ (n : Nat) (hn : 0 < n) (a b : V → Nat),
    Under xs w n hn a → Under xs z n hn b →
    num xs a b j * L ≤ R * n^(j+1)
  exists_one := by
    let a' := fun i => (w i).grid 1 (by decide)
    let b' := fun i => (z i).grid 1 (by decide)
    refine ⟨num xs a' b' j, ?_⟩
    intro n hn a b ha hb
    have h := num_mono (xs := xs) (a' := a') (b' := b') (K := 1) (L := n) (j := j)
      (a := a) (b := b)
      (fun i hi => ha.eval i hi (by decide) ((w i).grid_upper 1 (by decide)))
      (fun i hi => hb.eval i hi (by decide) ((z i).grid_upper 1 (by decide)))
    simpa using h
  mono := by
    intro l r k t hl hk h u n hn a b ha hb
    exact (NNcut.rat (num xs a b j) (n^(j+1)) (Nat.pow_pos hn)).mono hl hk h (u n hn a b ha hb)
  closed := by
    intro l r hl h n hn a b ha hb
    exact (NNcut.rat (num xs a b j) (n^(j+1)) (Nat.pow_pos hn)).closed hl
      (fun m hm => h m hm n hn a b ha hb)

theorem upper_iff (w z : V → NNcut) :
    (value xs w z j).upper L R ↔
      ∀ (n : Nat) (hn : 0 < n) (a b : V → Nat),
        Under xs w n hn a → Under xs z n hn b →
        num xs a b j * L ≤ R * n^(j+1) := Iff.rfl

/-- Every grid gives lower and upper approximations with explicit formula. -/
theorem sandwich (xs : List V) (w z : V → NNcut) (j n : Nat) (hn : 0 < n) :
    let a := fun i => (w i).grid n hn
    let b := fun i => (z i).grid n hn
    (NNcut.rat (num xs (fun i => a i - 1) (fun i => b i - 1) j)
      (n^(j+1)) (Nat.pow_pos hn)).Le (value xs w z j) ∧
      (value xs w z j).upper (n^(j+1)) (num xs a b j) := by
  constructor
  · intro l r _ h
    exact h n hn _ _ (under_grid _ _ n hn) (under_grid _ _ n hn)
  · intro m hm a b ha hb
    exact num_mono
      (fun i hi => ha.eval i hi hn ((w i).grid_upper n hn))
      (fun i hi => hb.eval i hi hn ((z i).grid_upper n hn))

theorem rational_iff (xs : List V) (a b : V → Nat) (j n : Nat) (hn : 0 < n) :
    (value xs (fun i => NNcut.rat (a i) n hn) (fun i => NNcut.rat (b i) n hn) j).upper L R ↔
      num xs a b j * L ≤ R * n^(j+1) := by
  constructor
  · intro h
    exact h n hn a b (fun _ _ => fun _ t => t) (fun _ _ => fun _ t => t)
  · intro h m hm f g hf hg
    have cmp : num xs f g j * n^(j+1) ≤ num xs a b j * m^(j+1) :=
      num_mono (fun i hi => hf.eval i hi hn (Nat.le_refl (a i*n)))
        (fun i hi => hg.eval i hi hn (Nat.le_refl (b i*n)))
    apply Nat.le_of_mul_le_mul_right (c := n^(j+1)) _ (Nat.pow_pos hn)
    calc
      _ = num xs f g j * n^(j+1) * L := by ac_rfl
      _ ≤ num xs a b j * m^(j+1) * L := Nat.mul_le_mul_right _ cmp
      _ = num xs a b j * L * m^(j+1) := by ac_rfl
      _ ≤ R * n^(j+1) * m^(j+1) := Nat.mul_le_mul_right _ h
      _ = _ := by ac_rfl



/-- A cut form of log-convexity. If the endpoints are bounded by R/L
and T/K, every U/H with square at least (R/L)(T/K) bounds the middle. -/
def Midpoint (M : Nat → NNcut) : Prop :=
  ∀ (j d : Nat) {L R K T H U : Nat}, 0 < L → 0 < K → 0 < H →
    (M j).upper L R → (M (j+d+d)).upper K T →
    R*T*(H*H) ≤ U*U*(L*K) → (M (j+d)).upper H U

theorem midpoint (xs : List V) (w z : V → NNcut) :
    Midpoint (value xs w z) := by
  intro j d l r k t h u hl hk _ left right goal
  intro n hn a b ha hb
  let m := num xs a b
  let D := n^(j+d+1)
  have endpoints : m j * l * (m (j+d+d) * k) ≤ r*t*(D*D) := by
    apply Nat.le_trans (Nat.mul_le_mul (left n hn a b ha hb) (right n hn a b ha hb))
    have e : n^(j+1)*n^(j+d+d+1) = D*D := by
      unfold D
      rw [← Nat.pow_add, ← Nat.pow_add, show j+1+(j+d+d+1) = j+d+1+(j+d+1) by omega]
    rw [← e]
    exact Nat.le_of_eq (by ac_rfl)
  apply EuclidNat.root
  apply Nat.le_of_mul_le_mul_right (c := l*k) _ (Nat.mul_pos hl hk)
  calc
    _ = (m (j+d)*m (j+d)) * (l*k*(h*h)) := by unfold m; ac_rfl
    _ ≤ (m j*m (j+d+d)) * (l*k*(h*h)) := Nat.mul_le_mul_right _ (num_midpoint xs a b j d)
    _ = m j * l * (m (j+d+d) * k) * (h*h) := by ac_rfl
    _ ≤ r*t*(D*D) * (h*h) := Nat.mul_le_mul_right _ endpoints
    _ = r*t*(h*h) * (D*D) := by ac_rfl
    _ ≤ u*u*(l*k) * (D*D) := Nat.mul_le_mul_right _ goal
    _ = _ := by unfold D; ac_rfl

variable {I : Type} {M : Nat → NNcut} {F : I → Nat → NNcut}

/-- Least upper bound for every exponent separately. This needs no
compactness, selected maximizing vector, or finiteness of the index set. -/
def Envelope (M : Nat → NNcut) (F : I → Nat → NNcut) : Prop :=
  ∀ j, ∀ {L R : Nat}, 0 < L → ((M j).upper L R ↔ ∀ i, (F i j).upper L R)

/-- Concrete supremum whenever the family has some finite upper bound
at each exponent. -/
def supValue (F : I → Nat → NNcut)
    (bounded : ∀ j, ∃ R, ∀ i, (F i j).upper 1 R) (j : Nat) : NNcut where
  upper L R := ∀ i, (F i j).upper L R
  exists_one := bounded j
  mono := fun hl hk h u i => (F i j).mono hl hk h (u i)
  closed := fun hl h i => (F i j).closed hl fun n hn => h n hn i

theorem envelope_supValue (F : I → Nat → NNcut)
    (bounded : ∀ j, ∃ R, ∀ i, (F i j).upper 1 R) :
    Envelope (supValue F bounded) F := fun _ {_ _} _ => Iff.rfl

theorem Envelope.midpoint (e : Envelope M F) (h : ∀ i, Midpoint (F i)) :
    Midpoint M := by
  intro j d l r k t p u hl hk hp left right goal
  exact (e _ hp).mpr fun i =>
    h i j d hl hk hp ((e _ hl).mp left i) ((e _ hk).mp right i) goal

theorem Midpoint.grid_sq (m : Midpoint M) (j d : Nat) (hl : 0 < L) (hk : 0 < K)
    (left : (M j).upper L R) (right : (M (j+d+d)).upper K T)
    (n : Nat) (hn : 0 < n) :
    let r := (M (j+d)).grid n hn - 1
    r*r*(L*K) ≤ R*T*(n*n) := by
  apply Nat.le_of_not_lt
  intro h
  have g := (M (j+d)).grid_le hn (m j d hl hk hn left right (Nat.le_of_lt h))
  by_cases z : (M (j+d)).grid n hn = 0
  · simp [z] at h
  · omega

theorem envelope_adjacent {xs : I → List V} {w z : I → V → NNcut}
    (e : Envelope M (fun i => value (xs i) (w i) (z i)))
    (j : Nat) (hj : 0 < j) (hl : 0 < L) (hk : 0 < K)
    (left : (M (j-1)).upper L R) (right : (M (j+1)).upper K T)
    (n : Nat) (hn : 0 < n) :
    let r := (M j).grid n hn - 1
    r*r*(L*K) ≤ R*T*(n*n) := by
  have h := (e.midpoint (fun i => midpoint (xs i) (w i) (z i))).grid_sq (T := T) (j-1) 1 hl hk left
  rw [show j-1+1 = j by omega] at h
  exact h right n hn



/- Integer chord inequality. Multiplying by geometric factors reduces
the problem to a maximum principle. No division by a zero moment. -/

private theorem peak (f : Nat → Nat) (k c : Nat)
    (localSq : ∀ i, i+2 ≤ k → f (i+1)*f (i+1) ≤ f i*f (i+2))
    (start : f 0 ≤ c) (stop : f k ≤ c)
    (i : Nat) (hi : i ≤ k) : f i ≤ c := by
  have grow : ∀ r, r < k → c < f r → f r < f (r+1) := by
    intro r
    induction r with
    | zero => intro _ h; omega
    | succ r ih =>
      intro hr h
      have lt : f r < f (r+1) := by
        rcases Nat.lt_or_ge c (f r) with hc|hc
        · exact ih (by omega) hc
        · omega
      apply Nat.lt_of_not_ge
      intro e
      have g := Nat.le_trans (localSq r (by omega)) (Nat.mul_le_mul_left _ e)
      exact Nat.not_lt_of_ge g (Nat.mul_lt_mul_of_pos_right lt (by omega))
  apply Nat.le_of_not_lt
  intro bad
  have propagate : ∀ d, i+d ≤ k → c < f (i+d) := by
    intro d
    induction d with
    | zero => exact fun _ => bad
    | succ d ih =>
      intro hd
      have prev := ih (by omega)
      exact Nat.lt_trans prev (grow (i+d) (by omega) prev)
  have endbad := propagate (k-i) (by omega)
  rw [show i+(k-i) = k by omega] at endbad
  omega

private theorem flat_zero (f : Nat → Nat)
    (localSq : ∀ i, f (i+1)*f (i+1) ≤ f i*f (i+2))
    {k : Nat} (zero : f k = 0) (i : Nat) (hi : 0 < i) (hik : i ≤ k) : f i = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : i = k+1
    · exact h.symm ▸ zero
    have step := localSq (k-1)
    rw [show k-1+1 = k by omega,show k-1+2 = k+1 by omega,zero,Nat.mul_zero] at step
    exact ih (Nat.eq_zero_of_le_zero (EuclidNat.root (by simpa using step))) (by omega)

theorem chord (f : Nat → Nat)
    (localSq : ∀ i, f (i+1)*f (i+1) ≤ f i*f (i+2))
    (k i : Nat) (hi : i ≤ k) :
    (f i)^k ≤ (f 0)^(k-i)*(f k)^i := by
  by_cases a : i = 0
  · subst i
    simp
  by_cases b : i = k
  · subst i
    simp
  have hk : 0 < k := by omega
  by_cases start : f 0 = 0
  · have vanish : ∀ t, f t = 0 := by
      intro t
      induction t with
      | zero => exact start
      | succ t ih =>
        have h := localSq t
        rw [ih,Nat.zero_mul] at h
        exact Nat.eq_zero_of_le_zero (EuclidNat.root (by simpa using h))
    rw [vanish i,Nat.zero_pow hk]
    exact Nat.zero_le _
  by_cases stop : f k = 0
  · rw [flat_zero f localSq stop i (by omega) hi,Nat.zero_pow hk]
    exact Nat.zero_le _
  let g := fun r => (f r)^k * (f 0)^r * (f k)^(k-r)
  have cv : ∀ r, r+2 ≤ k → g (r+1)*g (r+1) ≤ g r*g (r+2) := by
    intro r hr
    let A := f 0
    let B := f k
    have pe : (A^(r+1)*B^(k-(r+1))) * (A^(r+1)*B^(k-(r+1))) =
        (A^r*B^(k-r)) * (A^(r+2)*B^(k-(r+2))) := by
      rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm (A^r)]
      simp only [← Nat.pow_add]
      rw [show r+1+(r+1) = r+(r+2) by omega,
        show k-(r+1)+(k-(r+1)) = k-r+(k-(r+2)) by omega]
    have h := Nat.mul_le_mul (Nat.pow_le_pow_left (localSq r) k) (Nat.le_of_eq pe)
    simpa only [g,A,B,Nat.mul_pow,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h
  have bound : g i ≤ f 0 ^ k * f k ^ k :=
    peak g k _ cv (by simp [g]) (by simp [g,Nat.mul_comm]) i hi
  have h0 : 0 < f 0 := by omega
  have h1 : 0 < f k := by omega
  apply Nat.le_of_mul_le_mul_right (c := (f 0)^i * (f k)^(k-i)) _
    (Nat.mul_pos (Nat.pow_pos h0) (Nat.pow_pos h1))
  calc
    _ = g i := by unfold g; ac_rfl
    _ ≤ f 0 ^ k * f k ^ k := bound
    _ = _ := by
      rw [Nat.mul_mul_mul_comm ((f 0)^(k-i)), ← Nat.pow_add, ← Nat.pow_add,
        show k-i+i = k by omega,show i+(k-i) = k by omega]


/-- Full rational test for the chord M(j+i)^k ≤ M(j)^(k-i) M(j+k)^i. -/
def Interpolate (M : Nat → NNcut) : Prop :=
  ∀ (j k i : Nat), 0 < k → i ≤ k →
  ∀ {L R K T H U : Nat}, 0 < L → 0 < K → 0 < H →
    (M j).upper L R → (M (j+k)).upper K T →
    R^(k-i)*T^i*H^k ≤ U^k*(L^(k-i)*K^i) → (M (j+i)).upper H U

theorem interpolate (xs : List V) (w z : V → NNcut) :
    Interpolate (value xs w z) := by
  intro j k i hk hi L R K T H U hl hk' _ left right goal
  intro n hn a b ha hb
  let m := fun r => num xs a b (j+r)
  let B := L^(k-i)*K^i
  let D := n^(j+i+1)
  have denom : (n^(j+1))^(k-i)*(n^(j+k+1))^i = D^k := by
    have e : (j+1)*(k-i)+(j+k+1)*i = (j+i+1)*k := by
      rw [show j+k+1 = j+1+k by omega, Nat.add_mul (j+1) k i,
        ← Nat.add_assoc, ← Nat.mul_add (j+1), show k-i+i = k by omega,
        show j+i+1 = j+1+i by omega, Nat.add_mul (j+1) i k, Nat.mul_comm k i]
    unfold D
    rw [← Nat.pow_mul,← Nat.pow_mul, ← Nat.pow_add,e,Nat.pow_mul]
  have endpoints : m 0^(k-i)*m k^i * B ≤ R^(k-i)*T^i * D^k := by
    have h := Nat.mul_le_mul (Nat.pow_le_pow_left (left n hn a b ha hb) (k-i))
      (Nat.pow_le_pow_left (right n hn a b ha hb) i)
    rw [← denom]
    simpa only [m,B,Nat.add_zero,Nat.mul_pow,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  have cv := chord m (fun r => num_midpoint xs a b (j+r) 1) k i hi
  have hb' : 0 < B := Nat.mul_pos (Nat.pow_pos hl) (Nat.pow_pos hk')
  have result : (m i * H)^k ≤ (U * D)^k := by
    apply Nat.le_of_mul_le_mul_right (c := B) _ hb'
    calc
      _ = (m i)^k * B * H^k := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ R^(k-i)*T^i * D^k * H^k :=
        Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_right _ cv) endpoints)
      _ = R^(k-i)*T^i * H^k * D^k := by ac_rfl
      _ ≤ U^k * B * D^k := Nat.mul_le_mul_right _ goal
      _ = _ := by rw [Nat.mul_pow]; ac_rfl
  exact Nat.le_of_not_lt fun bad => Nat.not_lt_of_ge result (Nat.pow_lt_pow_left bad (by omega))

theorem Envelope.interpolate (e : Envelope M F) (h : ∀ i, Interpolate (F i)) :
    Interpolate M := by
  intro j k i hk hi l r d t p u hl hd hp left right goal
  exact (e _ hp).mpr fun s =>
    h s j k i hk hi hl hd hp ((e _ hl).mp left s) ((e _ hd).mp right s) goal

theorem Interpolate.grid_pow (h : Interpolate M)
    (j k i : Nat) (hk : 0 < k) (hi : i ≤ k) (hl : 0 < L) (hk' : 0 < K)
    (left : (M j).upper L R) (right : (M (j+k)).upper K T)
    (n : Nat) (hn : 0 < n) :
    let r := (M (j+i)).grid n hn - 1
    r^k*(L^(k-i)*K^i) ≤ R^(k-i)*T^i*n^k := by
  apply Nat.le_of_not_lt
  intro bad
  have g := (M (j+i)).grid_le hn (h j k i hk hi hl hk' hn left right (Nat.le_of_lt bad))
  by_cases z : (M (j+i)).grid n hn = 0
  · simp [z,Nat.zero_pow hk] at bad
  · omega

/-- A geometric majorant that holds at both ends holds throughout. -/
theorem Interpolate.geometric (h : Interpolate M)
    (j k i : Nat) (hk : 0 < k) (hi : i ≤ k) (hl : 0 < L) (hk' : 0 < K)
    (left : (M j).upper L R) (right : (M (j+k)).upper (L*K^k) (R*T^k)) :
    (M (j+i)).upper (L*K^i) (R*T^i) := by
  apply h j k i hk hi hl (Nat.mul_pos hl (Nat.pow_pos hk'))
    (Nat.mul_pos hl (Nat.pow_pos hk')) left right
  simp only [Nat.mul_pow]
  rw [← Nat.mul_assoc (R^(k-i)),← Nat.pow_add,show k-i+i = k by omega,
    ← Nat.mul_assoc (L^(k-i)),← Nat.pow_add,show k-i+i = k by omega,
    ← Nat.pow_mul T k i, ← Nat.pow_mul K k i,
    ← Nat.pow_mul T i k, ← Nat.pow_mul K i k,Nat.mul_comm i k]
  exact Nat.le_of_eq (by ac_rfl)

/-- Geometric interpolation for an arbitrary envelope of finite positive moments. -/
theorem envelope_geometric {xs : I → List V} {w z : I → V → NNcut}
    (e : Envelope M (fun s => value (xs s) (w s) (z s)))
    (j k i : Nat) (hk : 0 < k) (hi : i ≤ k) (hl : 0 < L) (hk' : 0 < K)
    (left : (M j).upper L R) (right : (M (j+k)).upper (L*K^k) (R*T^k)) :
    (M (j+i)).upper (L*K^i) (R*T^i) :=
  (e.interpolate fun s => interpolate (xs s) (w s) (z s)).geometric j k i hk hi hl hk' left right




/- Connection to the closed-cut product. The estimates on lower grid
approximants suffice even though the product is defined from above. -/
private theorem sq_upper {X : NNcut} (hl : 0 < L)
    (bound : ∀ m (hm : 0 < m), (X.grid m hm-1)*(X.grid m hm-1)*L ≤ R*(m*m)) :
    (NNcut.mul X X).upper L R := by
  apply NNcut.closed _ hl
  intro n hn
  let a := X.grid 1 (by decide)
  let m := n*L*(2*a+1)
  have hm : 0 < m := Nat.mul_pos (Nat.mul_pos hn hl) (Nat.succ_pos _)
  let g := X.grid m hm
  have h : g ≤ m*a := by
    apply X.grid_le hm
    simpa using NNcut.rescale (X.grid_upper 1 (by decide)) (by decide) hm
  have gap : g*g ≤ (g-1)*(g-1) + 2*(m*a) := by
    cases e : g with
    | zero => simp
    | succ b =>
      rw [e] at h
      rw [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ]
      omega
  apply NNcut.mono _ (Nat.mul_pos hm hm) (Nat.mul_pos hn hl) _
    (NNcut.mul_upper hm hm (X.grid_upper m hm) (X.grid_upper m hm))
  apply Nat.le_trans (Nat.mul_le_mul_right _ gap)
  rw [Nat.add_mul, Nat.add_mul (n*R) 1, Nat.one_mul]
  apply Nat.add_le_add
  · simpa only [g,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
      Nat.mul_le_mul_left n (bound m hm)
  · have le : n*L*(2*a) ≤ m := Nat.mul_le_mul_left _ (Nat.le_succ _)
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left m le)

theorem Midpoint.product (h : Midpoint M) (j d : Nat) :
    (NNcut.mul (M (j+d)) (M (j+d))).Le (NNcut.mul (M j) (M (j+d+d))) := by
  apply NNcut.le_mul.mpr
  intro l k r t hl hk left right
  exact sq_upper (Nat.mul_pos hl hk) (h.grid_sq j d hl hk left right)

/-- Stage-zero indexing. For p ≥ 2, the middle exponent is p-1. -/
theorem envelope_product {xs : I → List V} {w z : I → V → NNcut}
    (e : Envelope M (fun s => value (xs s) (w s) (z s)))
    (p : Nat) (hp : 2 ≤ p) :
    (NNcut.mul (M (p-1)) (M (p-1))).Le (NNcut.mul (M (p-2)) (M p)) := by
  intro L R
  have h := (e.midpoint fun s => midpoint (xs s) (w s) (z s)).product (p-2) 1 (L := L) (R := R)
  rwa [show p-2+1=p-1 by omega, show p-1+1=p by omega] at h

private theorem single_le {i : V} (hi : i ∈ xs) (f : V → Nat) :
    f i ≤ sumN xs f := by
  induction xs with
  | nil => simp at hi
  | cons r xs ih =>
    rw [sn_cons]
    rcases List.mem_cons.mp hi with eq|h
    · subst i
      exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

/-- One atom gives a lower bound at every exponent, including j = 0. -/
theorem atom_lower {w z : V → NNcut} {i : V} (hi : i ∈ xs)
    (hl : 0 < L) (hk : 0 < K)
    (hw : (NNcut.rat R L hl).Le (w i)) (hz : (NNcut.rat T K hk).Le (z i))
    (j : Nat) :
    (NNcut.rat (R*T^j) (L*K^j) (Nat.mul_pos hl (Nat.pow_pos hk))).Le
      (value xs w z j) := by
  classical
  let a := fun r => if r = i then R*K else 0
  let b := fun r => if r = i then T*L else 0
  have hd := Nat.mul_pos hl hk
  have ha : Under xs w (L*K) hd a := by
    intro r _ l t h u
    change a r * l ≤ t * (L*K)
    by_cases eq : r = i
    · subst r
      have g : R*l ≤ t*L := hw h u
      simpa only [a, if_pos rfl, Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using
        Nat.mul_le_mul_right K g
    · simp [a,eq]
  have hb : Under xs z (L*K) hd b := by
    intro r _ l t h u
    change b r * l ≤ t * (L*K)
    by_cases eq : r = i
    · subst r
      have g : T*l ≤ t*K := hz h u
      simpa only [b, if_pos rfl, Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using
        Nat.mul_le_mul_right L g
    · simp [b,eq]
  intro l t _ u
  change R*T^j*l ≤ t*(L*K^j)
  have g : a i * b i ^ j * l ≤ t * (L*K)^(j+1) :=
    Nat.le_trans (Nat.mul_le_mul_right _ (single_le hi (fun r => a r * b r ^ j)))
      (u _ hd a b ha hb)
  apply Nat.le_of_mul_le_mul_right (c := K*L^j) _ (Nat.mul_pos hk (Nat.pow_pos hl))
  simpa only [a,b,if_pos rfl,Nat.pow_succ,Nat.mul_pow,Nat.mul_assoc,Nat.mul_comm,
    Nat.mul_left_comm] using g

/-- A positive error atom suffices for the strict positivity needed
when using multiplicative cancellation in the interpolation argument. -/
theorem envelope_positive {xs : I → List V} {w z : I → V → NNcut}
    (e : Envelope M (fun s => value (xs s) (w s) (z s)))
    {s : I} {i : V} (hi : i ∈ xs s)
    (hw : (w s i).Positive) (hz : (z s i).Positive) (j : Nat) :
    (M j).Positive := by
  obtain ⟨l,hl,a⟩ := NNcut.positive_iff.mp hw
  obtain ⟨k,hk,b⟩ := NNcut.positive_iff.mp hz
  have pos := NNcut.positive_of_rat (by simp : 0 < 1*1^j)
    (atom_lower hi hl hk a b j)
  exact pos.mono fun h u => (e j h).mp u s

/-- Inputs to the stage-zero interpolation argument, in the original
p-indexing. The spectral application still needs the representation as
an envelope. Strict positivity follows from a single positive atom in
one member of the family. -/
theorem certificate_inputs {xs : I → List V} {w z : I → V → NNcut}
    (e : Envelope (fun j => M (j+1)) (fun s => value (xs s) (w s) (z s)))
    {s : I} {i : V} (hi : i ∈ xs s)
    (hw : (w s i).Positive) (hz : (z s i).Positive)
    {t k : Nat} (ht : 1 ≤ t) :
    (∀ j, t ≤ j → j ≤ k → (M j).Positive) ∧
    (∀ j, t < j → j < k →
      (NNcut.mul (M j) (M j)).Le (NNcut.mul (M (j-1)) (M (j+1)))) := by
  constructor
  · intro j h _
    have p : (M (j-1+1)).Positive := envelope_positive e hi hw hz (j-1)
    rwa [show j-1+1 = j by omega] at p
  · intro j h _ l r
    have a := envelope_product e j (by omega) (L := l) (R := r)

    rwa [show j-1+1 = j by omega, show j-2+1 = j-1 by omega] at a

private theorem atom_gap (a b c j : Nat) (ha : a ≤ c) (hb : b ≤ c) :
    a*b^j ≤ (a-1)*(b-1)^j + (j+1)*c^j := by
  induction j with
  | zero => simp; omega
  | succ j ih =>
    have bound : a*b^j ≤ c^(j+1) := by
      rw [Nat.pow_succ,Nat.mul_comm (c^j)]
      exact Nat.mul_le_mul ha (Nat.pow_le_pow_left hb _)
    have t : (j+1)*c^j*(b-1) ≤ (j+1)*c^(j+1) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    calc
      _ = a*b^j*b := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ a*b^j*(b-1+1) := Nat.mul_le_mul_left _ (by omega)
      _ = a*b^j*(b-1) + a*b^j := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ ((a-1)*(b-1)^j+(j+1)*c^j)*(b-1) + c^(j+1) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih) bound
      _ ≤ (a-1)*(b-1)^j*(b-1)+(j+1)*c^(j+1)+c^(j+1) := by
        rw [Nat.add_mul]
        exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) t) (Nat.le_refl _)
      _ = _ := by rw [Nat.succ_mul (j+1), Nat.pow_succ (b-1), Nat.mul_assoc, Nat.add_assoc]

/-- The lower and upper moments on a common grid differ by at most
C/n, with C independent of n. -/
theorem grid_gap (xs : List V) (w z : V → NNcut) (j n : Nat) (hn : 0 < n) :
    let a := fun i => (w i).grid n hn
    let b := fun i => (z i).grid n hn
    let c := fun i => (w i).grid 1 (by decide) + (z i).grid 1 (by decide)
    num xs a b j ≤ num xs (fun i => a i-1) (fun i => b i-1) j +
      n^j * sumN xs (fun i => (j+1)*(c i)^j) := by
  let c := fun i => (w i).grid 1 (by decide) + (z i).grid 1 (by decide)
  have lin (X : NNcut) : X.grid n hn ≤ n * X.grid 1 (by decide) := by
    apply X.grid_le hn
    simpa using NNcut.rescale (X.grid_upper 1 (by decide)) (by decide) hn
  simp only [num, ← mul_sn, ← sn_add]
  apply sn_le
  intro i _
  have ha := Nat.le_trans (lin (w i)) (Nat.mul_le_mul_left n
    (show (w i).grid 1 (by decide) ≤ c i from Nat.le_add_right _ _))
  have hb := Nat.le_trans (lin (z i)) (Nat.mul_le_mul_left n
    (show (z i).grid 1 (by decide) ≤ c i from Nat.le_add_left _ _))
  simpa only [c, Nat.mul_pow, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
    atom_gap _ _ _ j ha hb

/-- Equality with the infimum of the rational upper-grid evaluations.
Together with the definition by rational minorants, this pins down the
finite moment on both sides. -/
theorem le_value_grid {X : NNcut} (xs : List V) (w z : V → NNcut) (j : Nat) :
    X.Le (value xs w z j) ↔ ∀ n (hn : 0 < n),
      X.upper (n^(j+1)) (num xs (fun i => (w i).grid n hn) (fun i => (z i).grid n hn) j) := by
  constructor
  · exact fun h n hn => h (Nat.pow_pos hn) (sandwich xs w z j n hn).2
  intro g l r hl v
  apply X.closed hl
  intro m hm
  let c := fun i => (w i).grid 1 (by decide) + (z i).grid 1 (by decide)
  let C := sumN xs (fun i => (j+1)*(c i)^j)
  let n := m*l*(C+1)
  have hn : 0 < n := Nat.mul_pos (Nat.mul_pos hm hl) (Nat.succ_pos _)
  apply X.mono (Nat.pow_pos hn) (Nat.mul_pos hm hl) _ (g n hn)
  apply Nat.le_trans (Nat.mul_le_mul_right _ (grid_gap xs w z j n hn))
  rw [Nat.add_mul, Nat.add_mul (m*r) 1, Nat.one_mul]
  apply Nat.add_le_add
  · have e := v n hn _ _ (under_grid _ _ _ hn) (under_grid _ _ _ hn)
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_le_mul_left m e
  · change n^j*C*(m*l) ≤ n^(j+1)
    rw [Nat.pow_succ, Nat.mul_assoc,Nat.mul_comm C]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))

/-- Two atoms with distinct bases give strict inequality. -/
theorem strict_control :
    let f := num [1,3] (fun _ => 1) id
    f 1 * f 1 < f 0 * f 2 := by decide

/-- The signed analogue fails although every value is positive.
The atoms have weights 2,-1 and respective bases 2,1. -/
theorem signed_control :
    let f := fun j : Nat => 2 * 2^j - 1
    (∀ j, 0 < f j) ∧ f 0 * f 2 < f 1 * f 1 := by
  constructor
  · intro j
    change 0 < 2 * 2^j - 1
    have h : 0 < 2^j := Nat.pow_pos (by decide)
    omega
  · decide

end Moment
end StageZero

end


/-! ## Bridge -/
section

namespace StageZero
open NNcut NNcut.Interpolation
variable {V I J : Type} {E : V → V → Prop}
    {t k B : Nat} {c : NNcut} {M : Nat → NNcut}
    {atoms : I → List J} {w z : I → J → NNcut}

/-- M p uses exponent p-1. The index 0 is irrelevant. -/
def Represents (M : Nat → NNcut) (atoms : I → List J) (w z : I → J → NNcut) :=
  Moment.Envelope (fun j => M (j+1)) (fun s => Moment.value (atoms s) (w s) (z s))

theorem Represents.convex (e : Represents M atoms w z) {p : Nat} (hp : 2 ≤ p) :
    (mul (M p) (M p)).Le (mul (M (p-1)) (M (p+1))) := by
  intro l r hl h
  have g := Moment.envelope_product e p hp (L := l) (R := r)
  simp only [show p-1+1=p by omega,show p-2+1=p-1 by omega] at g
  exact g hl h

theorem Represents.pos (e : Represents M atoms w z) {s : I} {i : J}
    (hi : i ∈ atoms s) (hw : (w s i).Positive) (hz : (z s i).Positive)
    {j : Nat} (hj : 0 < j) : (M j).Positive := by
  have h := Moment.envelope_positive e hi hw hz (j-1)
  rwa [show j-1+1=j by omega] at h

theorem Represents.single (e : Represents M atoms w z) {s : I} {i : J}
    (hi : i ∈ atoms s) {n a d : Nat} (hn : 0 < n) (hd : 0 < d)
    (hw : (rat 1 n hn).Le (w s i)) (hz : (rat a d hd).Le (z s i))
    (hk : 0 < k) :
    (rat (a^(k-1)) (n*d^(k-1)) (Nat.mul_pos hn (Nat.pow_pos hd))).Le (M k) := by
  intro l r hl h
  have u : (M (k-1+1)).upper l r := by rwa [show k-1+1=k by omega]
  have b := Moment.atom_lower hi hn hd hw hz (k-1) hl ((e (k-1) hl).mp u s)
  rw [Nat.one_mul] at b
  exact b

/-- The analytic inputs are explicit. The validity of the spectral expansion
and of its approximation estimates is not asserted by this theorem. -/
theorem cycle_of_moments (F : Frame E) (xs : List V) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (g : High E t) (ht : 2 ≤ t) (hk : 2*t < k)
    (hb : 0 < B) (budget : 8*(slots t (k-(t+1))+1) ≤ B)
    (e : Represents M atoms w z) {s : I} {i : J} (hi : i ∈ atoms s)
    (hw : (w s i).Positive) (hz : (z s i).Positive)
    (rate : (rat 999 1000 (by decide)).Le c) (top : c.upper 1 1)
    (dom : ∀ j, t ≤ j → j ≤ k → (powerRadius F xs all j).Le (M j))
    {errT errK : NNcut}
    (atT : PlusBound (M t) (powerRadius F xs all t) errT)
    (atK : PlusBound (M k) (powerRadius F xs all k) errK)
    (cap : errT.Le (mul (rat 1 B hb) (ratePow c t)))
    (growth : errK.Le (mul errT (ratePow c (k-t))))
    (large : (ratePow c (k-1)).Le (M k)) : Cycle E k := by
  have base : (M t).Le errT :=
    atT.at_zero (short_radius F xs nd all g (by omega) (Nat.le_refl _))
  obtain ⟨small,tiny⟩ := budget_rates ht hk top hb (by omega) cap growth
  have low : (mul (rat 7 8 (by decide)) (M k)).Le (powerRadius F xs all k) :=
    atK.absorb (Le.trans tiny (mul_mono (le_refl _) large))
  apply cycle_of_failure F xs nd all g ht hk
  exact certificate_conflict _ M ht hk hb (by omega) rate
    (fun _ _ _ => e.pos hi hw hz (by omega))
    (fun _ _ _ => e.convex (by omega)) dom (Le.trans base small)
    (Le.trans base cap) large low
end StageZero

end


/-! ## Fixed -/
section

namespace StageZero.Fixed
open NNcut NNcut.Interpolation
set_option exponentiation.threshold 70000
set_option maxHeartbeats 2000000

def c := rat 999460 1000000 (by decide)
def b := rat 707211 1000000 (by decide)
def budget := 2^32668
theorem budget_pos : 0 < budget := Nat.pow_pos (by decide : 0 < 2)

/-- The full twice-remainder charge at length j. -/
noncomputable def error (j : Nat) :=
  mul (rat (2*65536^2) 1 (by decide)) (ratePow b (j-1))

/-- Both radii are now rational. Integer versions of
b-a ≥ a/t, b+(b-a)/2 < 1, and 28000*t/a+32000 < t². -/
theorem contour_numbers :
    (707211-707200)*65536 ≥ 707200 ∧
    2*707211+(707211-707200) < 2*1000000 ∧
    28000*65536*1000000+32000*707200 < 65536^2*707200 := by decide

theorem alpha_number : 4*999537^2999 ≤ 1000000^2999 := by decide +kernel

theorem big_cap : 2*65536^2*707211^65535 * (2^32668*1000000^65536) ≤
    999460^65536*1000000^65535 := by decide +kernel

theorem error_cap :
    (error 65536).Le (mul (rat 1 budget budget_pos) (ratePow c 65536)) := by
  unfold error b c
  rw [ratePow_rat,ratePow_rat,mul_rat,mul_rat,le_rat]
  exact big_cap

theorem rate_mono {x y : NNcut} (h : x.Le y) (j : Nat) :
    (ratePow x j).Le (ratePow y j) := by
  induction j with
  | zero => exact le_refl _
  | succ j ih =>
    rw [ratePow,ratePow]
    intro l r hl hr
    exact mul_mono ih h hl hr

theorem error_growth {t k : Nat} (ht : 0 < t) (hk : t ≤ k) :
    (error k).Le (mul (error t) (ratePow c (k-t))) := by
  have h : b.Le c := le_rat.mpr (by change 707211*1000000 ≤ 999460*1000000; decide)
  unfold error
  rw [mul_assoc]
  intro l r hl hr
  apply mul_mono (le_refl _) _ hl hr
  rw [show k-1=t-1+(k-t) by omega]
  intro u v hu hv
  exact (ratePow_add b (t-1) (k-t)).2 hu (mul_mono (le_refl _) (rate_mono h _) hu hv)

/-- A rational order test. For x = a/d in (0,1] and n*x^m ≥ 1,
m*(1-x) ≤ ln n. The equivalence to the analytic logarithm is external. -/
def OrderTest (n C j : Nat) : Prop :=
  ∀ m a d : Nat, 0 < d → a ≤ d → d^m ≤ n*a^m → C*m*(d-a) ≤ j*d

theorem order_power {n C j a d : Nat} (hj : 0 < j) (hd : 0 < d) (ha : a ≤ d)
    (gap : d < C*(d-a)) (ord : OrderTest n C j) :
    n*a^j ≤ d^j := by
  apply Nat.le_of_not_lt
  intro bad
  have h := ord j a d hd ha (Nat.le_of_lt bad)
  rw [Nat.mul_comm C j,Nat.mul_assoc] at h
  exact Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left gap hj) h

theorem order_main {n j : Nat} (hj : 0 < j) (ord : OrderTest n 1905 j) :
    n*999460^j ≤ 1000000^j :=
  order_power hj (by decide) (by decide) (by decide) ord

theorem order_deficit {n j : Nat} (hj : 0 < j) (ord : OrderTest n 16100 j) :
    n*999460^j ≤ 999537^j :=
  order_power hj (by decide) (by decide) (by decide) ord
end StageZero.Fixed

end


/-! ## Perron -/
section

namespace StageZero
open NNcut NNcut.Interpolation
variable {V : Type} {E : V → V → Prop}
def degree (F : Frame E) (v : V) := (F.nbr v).length

/-- The unit-amplitude vector on directed edges has eigenvalue 1
after removing the common integer scaling D. -/
theorem constant_eigen (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (minimum : ∀ v, 3 ≤ degree F v) {v u : V} (hu : E v u) :
    Block.applyPair xs (stepP E F.w) (fun _ => 1) (v,u) = (F.D : Int) := by
  have hv := minimum u
  unfold degree at hv
  have den := F.scale u
  rw [Nat.max_eq_right (by omega : 2 ≤ (F.nbr u).length - 1),Nat.mul_comm] at den
  rw [Block.apply_step,show (v,u).swap=(u,v) from rfl,Block.apply_off F nd all _ ((F.mem u v).mpr (F.symm hu))]
  unfold Block.off
  rw [Block.total_const,Int.mul_one,← den,Int.natCast_mul,Int.ofNat_sub (by omega)]
  rfl

theorem some_heavy (xs : List V) (hn : 0 < xs.length) (d : V → Nat) :
    ∃ v, v ∈ xs ∧ sumN xs d ≤ d v * xs.length := by
  apply Classical.byContradiction
  intro h
  have small : ∀ v, v ∈ xs → d v * xs.length + 1 ≤ sumN xs d :=
    fun v hv => Nat.lt_of_not_ge (fun e => h ⟨v,hv,e⟩)
  have b := sn_le (xs := xs) (f := fun v => d v * xs.length + 1)
    (g := fun _ => sumN xs d) small
  rw [sn_add,sn_mul,sn_const,sn_const,Nat.mul_one,Nat.mul_comm xs.length] at b
  omega

theorem mass_pos (F : Frame E) (xs : List V) (hn : 0 < xs.length)
    (minimum : ∀ v, 3 ≤ degree F v) : 0 < sumN xs (degree F) := by
  have h := sn_le (xs := xs) (f := fun _ => 3) (g := degree F) (fun v _ => minimum v)
  rw [sn_const] at h
  omega

/-- A constant-column return atom has mass d(v)/sum d. -/
theorem heavy_atom (F : Frame E) (xs : List V) (hn : 0 < xs.length)
    (hs : 0 < sumN xs (degree F)) :
    ∃ v, v ∈ xs ∧ (rat 1 xs.length hn).Le (rat (degree F v) (sumN xs (degree F)) hs) := by
  obtain ⟨v,hv,h⟩ := some_heavy xs hn (degree F)
  refine ⟨v,hv,le_rat.mpr ?_⟩
  change 1*sumN xs (degree F) ≤ degree F v * xs.length
  rwa [Nat.one_mul]
end StageZero

end


/-! ## WindowResult -/
section

namespace StageZero.Fixed
open NNcut NNcut.Interpolation
set_option exponentiation.threshold 70000
set_option maxHeartbeats 2000000
variable {V I J : Type} {E : V → V → Prop}
    {k n : Nat} {atoms : I → List J} {w z : I → J → NNcut} {M : Nat → NNcut}

/-- These are open analytic obligations. No constructor for this
structure from the graph hypotheses alone is supplied. -/
structure Estimates (r M : Nat → NNcut) (atoms : I → List J) (w z : I → J → NNcut) : Prop where
  representation : Represents M atoms w z
  major : ∀ j, 65536 ≤ j → j ≤ 2^16333 → (r j).Le (M j)
  even : ∀ j, 65536 ≤ j → j ≤ 2^16333 → j % 2 = 0 → PlusBound (M j) (r j) (error j)

/-- Conditional finite-window theorem with one specified lower atom.
Here n can be the order before pruning. -/
theorem with_atom (F : Frame E) (xs : List V) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (g : High E 65536)
    (data : Estimates (powerRadius F xs all) M atoms w z)
    (hk : 2*65536 < k) (upper : k ≤ 2^16333) (even : k % 2 = 0)
    {s : I} {i : J} (hi : i ∈ atoms s) (hn : 0 < n)
    {a : Nat} (ha : 0 < a)
    (hw : (rat 1 n hn).Le (w s i)) (hz : (rat a 1000000 (by decide)).Le (z s i))
    (order : n*999460^(k-1) ≤ a^(k-1)) :
    Cycle E k := by
  have large : (ratePow c (k-1)).Le (M k) := by
    intro l r hl hr
    refine Le.trans ?_ (data.representation.single hi hn (by decide) hw hz (show 0 < k by omega)) hl hr
    unfold c
    rw [ratePow_rat,le_rat]
    change 999460^(k-1)*(n*1000000^(k-1)) ≤ a^(k-1)*1000000^(k-1)
    rw [← Nat.mul_assoc,Nat.mul_comm _ n]
    exact Nat.mul_le_mul_right _ order
  have rate : (rat 999 1000 (by decide)).Le c := by
    apply le_rat.mpr
    change 999*1000000 ≤ 999460*1000
    decide
  have top : c.upper 1 1 := by change 999460*1 ≤ 1*1000000; decide
  have htk : 65536 ≤ k := by omega
  have budget' : 8*(slots 65536 (k-(65536+1))+1) ≤ budget := stage_zero_budget k hk upper
  exact cycle_of_moments F xs nd all g (by decide) hk budget_pos budget'
    data.representation hi (positive_of_rat (by decide) hw) (positive_of_rat ha hz)
    rate top (fun j hj h => data.major j hj (Nat.le_trans h upper))
    (data.even 65536 (Nat.le_refl _) (Nat.le_trans htk upper) (by decide))
    (data.even k htk upper even) error_cap (error_growth (by decide) htk) large

/-- For the minimum-degree-three application the needed atom weights
are the normalized masses of the constant eigenvector. -/
theorem minimum_three (F : Frame E) (xs : List V) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (hn : 0 < xs.length) (minimum : ∀ v, 3 ≤ degree F v) (g : High E 65536)
    (data : Estimates (powerRadius F xs all) M atoms w z)
    (column : ∀ v, v ∈ xs → ∃ s i, i ∈ atoms s ∧
      (rat (degree F v) (sumN xs (degree F)) (mass_pos F xs hn minimum)).Le (w s i) ∧
      (rat 1 1 (by decide)).Le (z s i))
    (hk : 2*65536 < k) (upper : k ≤ 2^16333) (even : k % 2 = 0)
    (order : OrderTest xs.length 1905 (k-1)) : Cycle E k := by
  obtain ⟨v,hv,h⟩ := heavy_atom F xs hn (mass_pos F xs hn minimum)
  obtain ⟨s,i,hi,hw,hz⟩ := column v hv
  have unit : (rat 1000000 1000000 (by decide)).Le (rat 1 1 (by decide)) := le_rat.mpr (Nat.le_refl _)
  exact with_atom F xs nd all g data hk upper even hi hn (by decide : 0 < 1000000)
    (Le.trans h hw) (Le.trans unit hz) (order_main (by omega) order)

theorem deficit_after_pruning (F : Frame E) (xs : List V) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (g : High E 65536) (hn : 0 < n)
    (data : Estimates (powerRadius F xs all) M atoms w z)
    {s : I} {i : J} (hi : i ∈ atoms s)
    (hw : (rat 1 n hn).Le (w s i)) (hz : (rat 999537 1000000 (by decide)).Le (z s i))
    (hk : 2*65536 < k) (upper : k ≤ 2^16333) (even : k % 2 = 0)
    (order : OrderTest n 16100 (k-1)) : Cycle E k :=
  with_atom F xs nd all g data hk upper even hi hn (by decide : 0 < 999537)
    hw hz (order_deficit (by omega) order)
end StageZero.Fixed

end


/-! ## Scalar -/
section

namespace StageZero.Scalar
open NNcut Fixed
set_option exponentiation.threshold 70000
variable {V J : Type} {E : V → V → Prop} {F : Frame E} {xs : List V}
    {p L R : Nat}

/-- Nonnegative integer directions suffice for nonnegative symmetric blocks. -/
structure Test (F : Frame E) where
  v : V
  u : V → Nat
  nz : 0 < energy (F.nbr v) u

noncomputable def matrix (F : Frame E) (xs : List V) (p : Nat) (v : V) : mat V :=
  fun a b => matPow xs (stepP E F.w) (p-1) (v,a) (b,v)

noncomputable def quotient (xs : List V) (p : Nat) (s : Test F) :=
  rat (sumN (F.nbr s.v) (fun i => s.u i * act (F.nbr s.v) (matrix F xs p s.v) s.u i))
    (F.D^(p-1)*energy (F.nbr s.v) s.u) (Nat.mul_pos (Nat.pow_pos F.pos) s.nz)

theorem quotient_iff (s : Test F) :
    (quotient xs p s).upper L R ↔
    L * sumN (F.nbr s.v) (fun i => s.u i * act (F.nbr s.v) (matrix F xs p s.v) s.u i) ≤
      R * F.D^(p-1) * energy (F.nbr s.v) s.u := by
  unfold quotient rat
  dsimp only
  rw [Nat.mul_comm _ L,Nat.mul_assoc R]

theorem no_energy {ys : List V} {u : V → Nat} (h : energy ys u = 0) (A : mat V) :
    sumN ys (fun i => u i * act ys A u i) = 0 := by
  apply Eq.trans _ (sn_zero ys)
  apply sn_congr
  intro i hi
  have g : u i * u i ≤ 0 := Nat.le_trans (sn_one hi (fun j => u j * u j)) (Nat.le_of_eq h)
  have e : u i = 0 := (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero g)).elim id id
  rw [e,Nat.zero_mul]

/-- A fixed finite set of atoms, with uniformly bounded weights.
The error term is itself one of the atoms. -/
structure Model (F : Frame E) (J : Type) where
  atoms : List J
  z : J → NNcut
  w : Test F → J → NNcut
  limit : Nat
  bounded : ∀ s i, i ∈ atoms → (w s i).upper 1 limit

def moment (A : Model F J) (s : Test F) :=
  Moment.value A.atoms (A.w s) A.z

theorem family_bound (A : Model F J) (j : Nat) :
    ∃ r, ∀ s, (moment A s j).upper 1 r := by
  let b := fun i => (A.z i).grid 1 (by decide)
  refine ⟨Moment.num A.atoms (fun _ => A.limit) b j,?_⟩
  intro s
  have h := (Moment.sandwich A.atoms (A.w s) A.z j 1 (by decide)).2
  rw [Nat.one_pow] at h
  apply mono _ (by decide) (by decide) _ h
  apply Nat.mul_le_mul_right
  apply sn_le
  intro i hi
  exact Nat.mul_le_mul_right _ ((A.w s i).grid_le (by decide) (A.bounded s i hi))

def envelope (A : Model F J) (p : Nat) :=
  Moment.supValue (moment A) (family_bound A) (p-1)

theorem represented (A : Model F J) :
    Represents (envelope A) (fun _ => A.atoms) A.w (fun _ => A.z) := by
  intro j l r _
  exact Iff.rfl

/-- Only scalar estimates on explicit graph powers. On the right,
moment includes A b^(p-1) and error is 2 A b^(p-1). -/
structure Comparison (xs : List V) (A : Model F J) : Prop where
  major : ∀ p, 65536 ≤ p → p ≤ 2^16333 → ∀ s : Test F,
      (quotient xs p s).Le (moment A s (p-1))
  even : ∀ p, 65536 ≤ p → p ≤ 2^16333 → p%2=0 → ∀ s : Test F,
      PlusBound (moment A s (p-1)) (quotient xs p s) (Fixed.error p)

end StageZero.Scalar

end


/-! ## Stage -/
section

namespace StageZero.Scalar
open NNcut Fixed
set_option exponentiation.threshold 70000
variable {V J : Type} {E : V → V → Prop} {F : Frame E} {xs : List V}
    {p L R k : Nat}

theorem quotient_test (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs) :
    (powerRadius F xs all p).upper L R ↔ ∀ s : Test F, (quotient xs p s).upper L R := by
  have h v := rayleigh_iff (F.nbr v) (matrix F xs p v) L (R*F.D^(p-1))
    (root_power_symm (E := E) nd all F.symm F.w (p-1) v)
  constructor
  · intro u s
    exact (quotient_iff s).mpr ((h _).mp (u _) s.u)
  · intro u v
    apply (h v).mpr
    intro x
    by_cases z : energy (F.nbr v) x = 0
    · rw [no_energy z, Nat.mul_zero]
      exact Nat.zero_le _
    exact (quotient_iff ⟨v,x,Nat.pos_of_ne_zero z⟩).mp (u _)

theorem estimates (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    {A : Model F J} (h : Comparison xs A) :
    Estimates (powerRadius F xs all) (envelope A) (fun _ => A.atoms) A.w (fun _ => A.z) := by
  refine ⟨represented A,?_,?_⟩
  · intro j lo hi l r hl hr
    apply (quotient_test F nd all).mpr
    intro s
    exact h.major j lo hi s hl (hr s)
  · intro j lo hi ev d a b hd ha hb s
    exact h.even j lo hi ev s d a b hd ((quotient_test F nd all).mp ha s) hb

def uniform (F : Frame E) (minimum : ∀ v, 3 ≤ degree F v) (v : V) : Test F where
  v := v
  u := fun _ => 1
  nz := by
    have m := minimum v
    simp only [energy,Nat.one_mul,sn_const,Nat.mul_one]
    exact Nat.lt_of_lt_of_le (by decide : 0 < 3) m

theorem stage_zero_if (F : Frame E) (xs : List V) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (hn : 0 < xs.length) (minimum : ∀ v, 3 ≤ degree F v)
    (g : High E 65536) (A : Model F J) (compare : Comparison xs A)
    (one : ∃ i, i ∈ A.atoms ∧ (rat 1 1 (by decide)).Le (A.z i) ∧
      ∀ v, (rat (degree F v) (sumN xs (degree F)) (mass_pos F xs hn minimum)).Le
        (A.w (uniform F minimum v) i))
    (hk : 2*65536 < k) (upper : k ≤ 2^16333) (even : k % 2 = 0)
    (order : OrderTest xs.length 1905 (k-1)) : Cycle E k := by
  obtain ⟨i,hi,hz,hw⟩ := one
  exact minimum_three F xs nd all hn minimum g (estimates nd all compare)
    (fun v _ => ⟨uniform F minimum v,i,hi,hw v,hz⟩) hk upper even order

end StageZero.Scalar

end


/-! ## EmbedBase -/
section

/-!
An incoming vector is the edge reversal of a test on the outgoing
edges at a vertex. Outside the directed edges it has zero padding.
-/
namespace StageZero.Embed
open Classical Scalar Block OrbitGraph
noncomputable section
variable {V : Type} {E : V → V → Prop} {F : Frame E} {xs : List V}

def incoming (s : Test F) (i : V × V) : Int :=
  if i.2 = s.v ∧ E s.v i.1 then (s.u i.1 : Int) else 0

def num (xs : List V) (p : Nat) (s : Test F) : Nat :=
  sumN (F.nbr s.v) (fun u => s.u u * act (F.nbr s.v) (matrix F xs p s.v) s.u u)

theorem cast_sumN (xs : List V) (f : V → Nat) :
    (sumN xs f : Int) = total xs (fun i => (f i : Int)) := by
  induction xs with
  | nil => rfl
  | cons a as ih => rw [sn_cons, total_cons, Int.ofNat_add, ih]

theorem solo {a : V} (nd : xs.Nodup) (ha : a ∈ xs) (f : V → Int)
    (hz : ∀ i, i ∈ xs → i ≠ a → f i = 0) : total xs f = f a := by
  induction xs with
  | nil => simp at ha
  | cons b as ih =>
    obtain ⟨hb, nt⟩ := List.nodup_cons.mp nd
    rw [total_cons]
    rcases List.mem_cons.mp ha with h | h
    · subst b
      have z : total as f = total as (fun _ => 0) := by
        exact total_congr (fun i hi => hz i (by simp [hi]) (fun he => hb (he ▸ hi)))
      rw [z, total_const, Int.mul_zero, Int.add_zero]
    · rw [hz b (by simp) (fun e => hb (e.symm ▸ h)), Int.zero_add]
      exact ih nt h (fun i hi => hz i (by simp [hi]))

theorem incoming_dot (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (s : Test F)
    (y : V × V → Int) :
    edgeDot F xs (incoming s) y =
      total (F.nbr s.v) (fun u => (s.u u : Int) * y (u,s.v)) := by
  rw [← swap_iso F nd all]
  unfold edgeDot dot
  rw [solo nd (all s.v) _ (by
    intro v _ hv
    simp [Prod.swap,incoming,hv,total_const])]
  apply total_congr
  intro u hu
  simp [Prod.swap, incoming, (F.mem _ _).mp hu]

theorem incoming_energy (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (s : Test F) :
    OrbitGraph.energy F xs (incoming s) 0 = StageZero.energy (F.nbr s.v) s.u := by
  apply Int.ofNat_inj.mp
  rw [energy_cast, orbit, incoming_dot nd all]
  unfold StageZero.energy
  rw [cast_sumN]
  apply total_congr
  intro u hu
  simp [incoming, (F.mem _ _).mp hu]

end
end StageZero.Embed

end


/-! ## Embed -/
section

/-!
The scalar numerator at length p is exactly the reversed orbit pairing
at time p-1. In particular even lengths give the signed term of (2)
with no absolute values. Odd lengths cost at most the half-time energy.
-/
namespace StageZero.Embed
open Classical Scalar Block OrbitGraph
noncomputable section
variable {V : Type} {E : V → V → Prop} {F : Frame E} {xs : List V}

theorem incoming_power (xs : List V) (s : Test F) (n : Nat) (i : V × V) :
    orbit F xs (incoming s) n i =
      total (F.nbr s.v) (fun b => (matPow xs (stepP E F.w) n i (b,s.v) : Int) * s.u b) := by
  induction n generalizing i with
  | zero =>
    rw [orbit]
    by_cases h : i.2 = s.v ∧ E s.v i.1
    · rw [incoming, if_pos h, solo (F.nd _) ((F.mem _ _).mpr h.2) _ (by
        intro j _ hj
        have ne : i ≠ (j,s.v) := fun e => hj (congrArg Prod.fst e).symm
        simp [matPow,ne])]
      have e : i = (i.1,s.v) := Prod.ext rfl h.1
      simp only [matPow, if_pos e, Int.ofNat_one, Int.one_mul]
    · rw [incoming,if_neg h]
      refine Eq.trans ?_ (total_congr (x := fun _ => 0) (by
        intro b hb
        have ne : i ≠ (b,s.v) := by
          intro e
          exact h (e.symm ▸ And.intro rfl ((F.mem _ _).mp hb))
        simp [matPow,ne]))
      rw [total_const, Int.mul_zero]
  | succ n ih =>
    rw [orbit]
    unfold step applyPair
    simp only [ih, matPow, cast_sumN, Int.ofNat_mul, ← total_mul, ← mul_total, Int.mul_assoc]
    rw [total_swap (F.nbr s.v) xs]
    apply total_congr
    intro y _
    rw [total_swap (F.nbr s.v) xs]

theorem num_edge (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (s : Test F) (p : Nat) :
    (num xs p s : Int) = edgeDot F xs (incoming s) (rev (orbit F xs (incoming s) (p-1))) := by
  rw [incoming_dot nd all]
  simp only [num, act, matrix, cast_sumN, Int.ofNat_mul, rev, Prod.swap, incoming_power]

theorem num_even (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (s : Test F) (i : Nat) :
    (num xs (2*i+2) s : Int) = cross F xs (incoming s) i := by
  rw [num_edge nd all, show 2*i+2-1 = 2*i+1 by omega]
  rfl

theorem num_odd (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (s : Test F) (i : Nat) :
    num xs (2*i+1) s ≤ OrbitGraph.energy F xs (incoming s) i := by
  apply EuclidNat.root
  apply Int.ofNat_le.mp
  rw [Int.ofNat_mul, Int.ofNat_mul, num_edge nd all, show 2*i+1-1 = i+i by omega,
    ← rev_orbit F nd all, energy_cast]
  have h := edge_cauchy F xs (orbit F xs (incoming s) i) (rev (orbit F xs (incoming s) i))
  unfold rev at h
  rw [swap_iso F nd all] at h
  exact h

end
end StageZero.Embed

end


/-! ## SimplePaths -/
section

/-!
A word with d edges in the open catalogue has a fixed initial vertex.
The summand fixes the next vertex and both endpoints of its last edge.
Gap x d T excludes every equal pair at distance at most T, so at T=d
it is exactly the vertex simplicity test. All entries below are integers
with common denominator D^(d-1) suppressed.
-/
namespace StageZero.Path
open Classical Scalar Block
variable {V : Type} {E : V → V → Prop} {xs : List V} {F : Frame E}
    {d T : Nat}

noncomputable section

def legal (C : Catalog E) (F : Frame E) (T d : Nat) : mat (V × V) :=
  fun i j => sumN (C.words i.1 d) (fun x =>
    if ends d i.2 j x ∧ Gap x d T then wt F.w x d else 0)

def J (C : Catalog E) (F : Frame E) (d : Nat) := legal C F d d

theorem simple_iff (x : Nat → V) (d : Nat) :
    Gap x d d ↔ ∀ a b, a < b → b ≤ d → x a ≠ x b := by
  constructor
  · intro h a b hab hb eq
    have := h a b hab hb eq
    omega
  · intro h a b hab hb eq
    exact False.elim (h a b hab hb eq)

theorem J_le_legal (C : Catalog E) (F : Frame E) (T d : Nat) (i j : V × V) :
    J C F d i j ≤ legal C F T d i j := by
  apply sn_le
  intro x _
  by_cases h : ends d i.2 j x ∧ Gap x d d
  · have h' : Gap x d T := fun a b l u e =>
      False.elim ((simple_iff x d).mp h.2 a b l u e)
    rw [if_pos h, if_pos ⟨h.1,h'⟩]
    exact Nat.le_refl _
  · rw [if_neg h]
    exact Nat.zero_le _

theorem legal_le_full (C : Catalog E) (F : Frame E) (T d : Nat) (i j : V × V) :
    legal C F T d i j ≤ full C F.w d i j := by
  apply sn_le
  intro x _
  by_cases h : ends d i.2 j x ∧ Gap x d T
  · rw [if_pos h, if_pos h.1]
    exact Nat.le_refl _
  · rw [if_neg h]
    exact Nat.zero_le _

theorem legal_eq_power (C : Catalog E) (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (g : High E T) (hd : 0 < d) (i j : V × V) (hi : E i.1 i.2) :
    legal C F T d i j = matPow xs (stepP E F.w) (d-1) i j := by
  refine Eq.trans ?_ (full_eq (b := j) C F.w xs nd all hd hi)
  apply sn_congr
  intro x hx
  have v := ((C.mem _ _ _).mp hx).1
  simp only [gap_of_girth F.ir g v.1 v.2.1, and_true]

theorem legal_le_power (C : Catalog E) (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (T : Nat) (hd : 0 < d) (i j : V × V) :
    legal C F T d i j ≤ matPow xs (stepP E F.w) (d-1) i j := by
  apply Nat.le_trans (legal_le_full C F T d i j)
  by_cases h : E i.1 i.2
  · exact Nat.le_of_eq (full_eq C F.w xs nd all hd h)
  unfold full
  rw [sn_congr (g := fun _ => 0) (by
    intro x hx
    apply if_neg
    intro e
    have v := ((C.mem _ _ _).mp hx).1
    have he := v.1 0 hd
    rw [v.2.2,e.1] at he
    exact h he), sn_zero]
  exact Nat.zero_le _

theorem J_le_power (C : Catalog E) (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (hd : 0 < d) (i j : V × V) :
    J C F d i j ≤ matPow xs (stepP E F.w) (d-1) i j :=
  legal_le_power C F nd all d hd i j

def run (F : Frame E) (A : mat (V × V)) (v : V) (u : V → Nat) (i : V × V) : Nat :=
  sumN (F.nbr v) (fun b => A i (b,v) * u b)

def output (F : Frame E) (xs : List V) (A : mat (V × V)) (v : V) (u : V → Nat) : Nat :=
  sumN xs (fun a => StageZero.energy (F.nbr a) (fun b => run F A v u (a,b)))

theorem output_mono (F : Frame E) (xs : List V) {A B : mat (V × V)}
    (h : ∀ i j, A i j ≤ B i j) (v : V) (u : V → Nat) :
    output F xs A v u ≤ output F xs B v u := by
  apply sn_le
  intro a _
  apply EuclidNat.energy_mono
  intro b _
  apply sn_le
  intro z _
  exact Nat.mul_le_mul_right _ (h _ _)

theorem output_power (F : Frame E) (xs : List V) (s : Test F) (i : Nat) :
    output F xs (matPow xs (stepP E F.w) i) s.v s.u =
      OrbitGraph.energy F xs (Embed.incoming s) i := by
  apply Int.ofNat_inj.mp
  rw [OrbitGraph.energy_cast]
  simp only [output, edgeDot, dot, StageZero.energy, run, Embed.cast_sumN,
    Int.ofNat_mul, Embed.incoming_power]

theorem J_energy (C : Catalog E) (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (hd : 0 < d) (s : Test F) :
    output F xs (J C F d) s.v s.u ≤ OrbitGraph.energy F xs (Embed.incoming s) (d-1) := by
  rw [← output_power F xs s (d-1)]
  exact output_mono F xs (J_le_power C F nd all hd) _ _

def prepend (F : Frame E) (xs : List V) (A : mat (V × V)) : mat (V × V) :=
  fun i j => sumN xs (fun y => sumN xs (fun z => stepP E F.w i (y,z) * A (y,z) j))

theorem prepend_le (F : Frame E) (xs : List V) (A : mat (V × V)) (i : Nat)
    (h : ∀ a b, A a b ≤ matPow xs (stepP E F.w) i a b) (a b : V × V) :
    prepend F xs A a b ≤ matPow xs (stepP E F.w) (i+1) a b := by
  rw [matPow]
  apply sn_le
  intro y _
  apply sn_le
  intro z _
  exact Nat.mul_le_mul_left _ (h _ _)

theorem prepend_energy (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (A : mat (V × V)) (i : Nat) (h : ∀ a b, A a b ≤ matPow xs (stepP E F.w) i a b)
    (s : Test F) :
    output F xs (prepend F xs A) s.v s.u ≤ F.D^2 * OrbitGraph.energy F xs (Embed.incoming s) i := by
  have h' := output_mono F xs (prepend_le F xs A i h) s.v s.u
  rw [output_power F xs s] at h'
  exact Nat.le_trans h' (OrbitGraph.contraction F nd all _ _)

end
end StageZero.Path

end


/-! ## Ratio -/
section

/-!
Root-free interpolation of nonnegative integer sequences. At any admissible
rational rate a/d, the sequence scaled by (d/a)^i is discretely convex.
Choose the greater of the two last ratios when both exceed the base rate.
This permits comparison in opposite directions at one common rate.
-/
namespace StageZero.Ratio

set_option maxHeartbeats 2000000

def Convex (x : Nat → Nat) (N : Nat) : Prop :=
  (∀ i, i ≤ N → 0 < x i) ∧
  ∀ i a d, i+2 ≤ N → 0 < a → 0 < d → 75*d ≤ 100*a →
    2*a*d*x (i+1) ≤ a*a*x i + d*d*x (i+2)

variable {x y : Nat → Nat} {N T A B a d i j : Nat}

private theorem mid (hx : Convex x N) (ha : 0 < a) (hd : 0 < d)
    (hu : 75*d ≤ 100*a) (hi : i+2 ≤ N) :
    a*d*x (i+1) + a*d*x (i+1) ≤ a*(a*x i) + d*(d*x (i+2)) := by
  have m := hx.2 i a d hi ha hd hu
  rw [Nat.mul_assoc 2, Nat.mul_assoc 2, Nat.two_mul] at m
  simpa only [Nat.mul_assoc] using m

private theorem step_back (hx : Convex x N) (ha : 0 < a) (hd : 0 < d)
    (hu : 75*d ≤ 100*a) (hi : i+2 ≤ N)
    (fall : d*x (i+2) ≤ a*x (i+1)) : d*x (i+1) ≤ a*x i := by
  have m := mid hx ha hd hu hi
  have f := Nat.mul_le_mul_left d fall
  rw [← Nat.mul_assoc d a, Nat.mul_comm d a] at f
  apply Nat.le_of_mul_le_mul_left _ ha
  rw [← Nat.mul_assoc a d]
  omega

private theorem step_front (hx : Convex x N) (ha : 0 < a) (hd : 0 < d)
    (hu : 75*d ≤ 100*a) (hi : i+2 ≤ N)
    (rise : a*x i ≤ d*x (i+1)) : a*x (i+1) ≤ d*x (i+2) := by
  have m := mid hx ha hd hu hi
  have f := Nat.mul_le_mul_left a rise
  rw [← Nat.mul_assoc a d] at f
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [← Nat.mul_assoc d a, Nat.mul_comm d a]
  omega

theorem backward (hx : Convex x N) (ha : 0 < a) (hd : 0 < d)
    (hu : 75*d ≤ 100*a) (hi : T ≤ i) (hin : i ≤ N) (hxt : x T ≤ A)
    (fall : T < i → d*x i ≤ a*x (i-1)) :
    x i*d^(i-T) ≤ A*a^(i-T) := by
  induction i with
  | zero =>
    have eq : T = 0 := by omega
    subst T
    simpa using hxt
  | succ i ih =>
    by_cases eq : T = i+1
    · subst T
      simpa using hxt
    have last : d*x (i+1) ≤ a*x i := fall (by omega)
    have prev : T < i → d*x i ≤ a*x (i-1) := by
      intro ti
      have e := step_back hx ha hd hu (i := i-1) (by omega)
      rw [show i-1+2=i+1 by omega, show i-1+1=i by omega] at e
      exact e last
    have b := ih (by omega) (by omega) prev
    rw [show i+1-T=i-T+1 by omega, Nat.pow_succ, Nat.pow_succ]
    calc
      _ = (d*x (i+1))*d^(i-T) := by ac_rfl
      _ ≤ (a*x i)*d^(i-T) := Nat.mul_le_mul_right _ last
      _ = (x i*d^(i-T))*a := by ac_rfl
      _ ≤ A*a^(i-T)*a := Nat.mul_le_mul_right _ b
      _ = _ := by ac_rfl

theorem forward (hx : Convex x N) (ha : 0 < a) (hd : 0 < d)
    (hu : 75*d ≤ 100*a) (hi : 0 < i) (hin : i ≤ N) (hxn : x N ≤ B)
    (rise : a*x (i-1) ≤ d*x i) : x i*a^(N-i) ≤ B*d^(N-i) := by
  suffices ∀ k, i + k ≤ N → x i*a^k ≤ x (i+k)*d^k ∧ a*x (i+k-1) ≤ d*x (i+k) by
    have b := (this (N-i) (by omega)).1
    rw [show i+(N-i)=N by omega] at b
    exact Nat.le_trans b (Nat.mul_le_mul_right _ hxn)
  intro k
  induction k with
  | zero =>
    intro _
    simpa using rise
  | succ k ih =>
    intro h
    obtain ⟨prev, inc⟩ := ih (by omega)
    have next := step_front hx ha hd hu (i := i+k-1) (by omega)
    rw [show i+k-1+1=i+k by omega, show i+k-1+2=i+(k+1) by omega] at next
    specialize next inc
    refine ⟨?_, by simpa using next⟩
    rw [Nat.pow_succ, Nat.pow_succ]
    calc
      _ = (x i*a^k)*a := by ac_rfl
      _ ≤ x (i+k)*d^k*a := Nat.mul_le_mul_right _ prev
      _ = (a*x (i+k))*d^k := by ac_rfl
      _ ≤ (d*x (i+(k+1)))*d^k := Nat.mul_le_mul_right _ next
      _ = _ := by ac_rfl

variable {c D : Nat}

theorem endpoint (hx : Convex x N) (hc : 0 < c) (hD : 0 < D)
    (hu : 75*D ≤ 100*c) (hxt : x T ≤ A) (hxn : x N ≤ B)
    (hb : A*c^(N-T) ≤ B*D^(N-T)) (hi : T ≤ i) (hin : i ≤ N) :
    x i*c^(N-i) ≤ B*D^(N-i) := by
  by_cases fall : T < i → D*x i ≤ c*x (i-1)
  · have b := backward hx hc hD hu hi hin hxt fall
    rw [show N-T=i-T+(N-i) by omega, Nat.pow_add, Nat.pow_add] at hb
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := i-T) hD)
    calc
      _ = x i*D^(i-T)*c^(N-i) := by ac_rfl
      _ ≤ A*c^(i-T)*c^(N-i) := Nat.mul_le_mul_right _ b
      _ = A*(c^(i-T)*c^(N-i)) := Nat.mul_assoc _ _ _
      _ ≤ B*(D^(i-T)*D^(N-i)) := hb
      _ = _ := by ac_rfl
  · have tl : T < i := by
      exact Nat.lt_of_not_ge (fun h => fall (fun g => by omega))
    exact forward hx hc hD hu (by omega) hin hxn
      (Nat.le_of_not_ge (fun h => fall (fun _ => h)))

theorem combine {X Y l e : Nat} (ha : 0 < a) (hd : 0 < d)
    (lo : X*d^l ≤ A*a^l) (up : Y*a^(l+e) ≤ B*d^(l+e)) :
    X*Y*a^e ≤ A*B*d^e := by
  rw [Nat.pow_add, Nat.pow_add] at up
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.pow_pos (n := l) ha) (Nat.pow_pos (n := l) hd))
  calc
    _ = (X*d^l)*(Y*(a^l*a^e)) := by ac_rfl
    _ ≤ (A*a^l)*(B*(d^l*d^e)) := Nat.mul_le_mul lo up
    _ = _ := by ac_rfl

theorem change_rate {X Y e : Nat} (hd : 0 < d)
    (rate : c*d ≤ a*D) (b : X*a^e ≤ Y*d^e) :
    X*c^e ≤ Y*D^e := by
  have p := Nat.pow_le_pow_left rate e
  rw [Nat.mul_pow, Nat.mul_pow] at p
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := e) hd)
  calc
    _ = X*(c^e*d^e) := Nat.mul_assoc _ _ _
    _ ≤ X*(a^e*D^e) := Nat.mul_le_mul_left _ p
    _ = X*a^e*D^e := (Nat.mul_assoc _ _ _).symm
    _ ≤ Y*d^e*D^e := Nat.mul_le_mul_right _ b
    _ = _ := by ac_rfl

private theorem extend {X Y e k : Nat} (h : c ≤ D)
    (he : e ≤ k) (b : X*c^e ≤ Y*D^e) :
    X*c^k ≤ Y*D^k := by
  rw [show k=e+(k-e) by omega, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul b (Nat.pow_le_pow_left h _)

private theorem together (ha : 0 < a) (hd : 0 < d)
    (rate : c*d ≤ a*D) (base : c ≤ D) (hi : T ≤ i)
    (hij : i+j=N ∨ i+j+1=N)
    (low : x i*d^(i-T) ≤ A*a^(i-T)) (high : y j*a^(N-j) ≤ B*d^(N-j)) :
    x i*y j*c^(T+1) ≤ A*B*D^(T+1) := by
  let e := N-j-(i-T)
  have em : N-j = i-T+e := by unfold e; omega
  rw [em] at high
  exact extend base (show e ≤ T+1 by unfold e; omega)
    (change_rate hd rate (combine ha hd low high))

theorem raised (hD : 0 < D)
    (base : 75*D ≤ 100*c) (rate : c*d ≤ a*D) :
    75*d ≤ 100*a := by
  apply Nat.le_of_mul_le_mul_right _ hD
  calc
    _ = 75*D*d := by ac_rfl
    _ ≤ 100*c*d := Nat.mul_le_mul_right _ base
    _ = 100*(c*d) := Nat.mul_assoc _ _ _
    _ ≤ 100*(a*D) := Nat.mul_le_mul_left _ rate
    _ = _ := by ac_rfl

private theorem common (hx : Convex x N) (hy : Convex y N)
    (hD : 0 < D) (hu : 75*D ≤ 100*c) (base : c ≤ D)
    (hxt : x T ≤ A) (hyn : y N ≤ B) (hi : T ≤ i) (hj : T < j)
    (hij : i+j=N ∨ i+j+1=N) (rate : c*y (j-1) ≤ y j*D)
    (cmp : x i*y (j-1) ≤ y j*x (i-1)) :
    x i*y j*c^(T+1) ≤ A*B*D^(T+1) := by
  have ha := hy.1 j (by omega)
  have hd := hy.1 (j-1) (by omega)
  have h := raised hD hu rate
  rw [Nat.mul_comm (x i)] at cmp
  exact together ha hd rate base hi hij
    (backward hx ha hd h hi (by omega) hxt (fun _ => cmp))
    (forward hy ha hd h (by omega) (by omega) hyn (by rw [Nat.mul_comm]; exact Nat.le_refl _))

private theorem bound (hx : Convex x N) (hy : Convex y N)
    (hc : 0 < c) (hD : 0 < D) (hu : 75*D ≤ 100*c) (base : c ≤ D)
    (hxt : x T ≤ A) (hxn : x N ≤ B) (hyt : y T ≤ A) (hyn : y N ≤ B)
    (hb : A*c^(N-T) ≤ B*D^(N-T)) (hi : T ≤ i) (hj : T ≤ j)
    (hij : i+j=N ∨ i+j+1=N) :
    x i*y j*c^(T+1) ≤ A*B*D^(T+1) := by
  by_cases fx : T < i → D*x i ≤ c*x (i-1)
  · exact together hc hD (Nat.le_refl _) base hi hij
      (backward hx hc hD hu hi (by omega) hxt fx)
      (endpoint hy hc hD hu hyt hyn hb hj (by omega))
  by_cases fy : T < j → D*y j ≤ c*y (j-1)
  · rw [Nat.mul_comm (x i)]
    exact together hc hD (Nat.le_refl _) base hj (by omega)
      (backward hy hc hD hu hj (by omega) hyt fy)
      (endpoint hx hc hD hu hxt hxn hb hi (by omega))
  have ti : T < i := Nat.lt_of_not_ge (fun h => fx (fun g => by omega))
  have tj : T < j := Nat.lt_of_not_ge (fun h => fy (fun g => by omega))
  rcases Nat.le_total (x i*y (j-1)) (y j*x (i-1)) with h|h
  · have rate : c*y (j-1) ≤ y j*D := by
      rw [Nat.mul_comm (y j)]
      exact Nat.le_of_not_ge (fun f => fy (fun _ => f))
    exact common hx hy hD hu base hxt hyn hi tj hij rate h
  · have rate : c*x (i-1) ≤ x i*D := by
      rw [Nat.mul_comm (x i)]
      exact Nat.le_of_not_ge (fun f => fx (fun _ => f))
    rw [Nat.mul_comm (x i)]
    exact common hy hx hD hu base hyt hxn hj ti (by omega) rate h

/-- The last comparison at the specified rate. -/
theorem penultimate (hc : 0 < c) (hu : 75*1000000^2 ≤ 100*c^2) (hx : Convex x N) (ht : T < N)
    (hxt : x T ≤ A) (hxn : x N ≤ B)
    (hb : A*c^(2*(N-T)) ≤ B*1000000^(2*(N-T))) :
    x (N-1)*c^2 ≤ B*1000000^2 := by
  rw [Nat.pow_mul, Nat.pow_mul] at hb
  have e := endpoint hx (Nat.pow_pos hc) (by decide : 0 < 1000000^2)
    hu hxt hxn hb (i := N-1) (by omega) (by omega)
  rw [show N-(N-1)=1 by omega, Nat.pow_one, Nat.pow_one] at e
  exact e

/-- Product estimate for two independently chosen tests. -/
theorem product (hc : 0 < c) (hu : 75*1000000^2 ≤ 100*c^2) (base : c ≤ 1000000) (hx : Convex x N) (ht : T < N)
    (hxt : x T ≤ A) (hxn : x N ≤ B)
    (hb : A*c^(2*(N-T)) ≤ B*1000000^(2*(N-T)))
    {y : Nat → Nat} (hy : Convex y N) (hyt : y T ≤ A) (hyn : y N ≤ B)
    {i j : Nat} (hi : T ≤ i) (hj : T ≤ j) (hij : i+j=N ∨ i+j+1=N) :
    x i*y j * c^(2*(T+1)) ≤ A*B*1000000^(2*(T+1)) := by
  rw [Nat.pow_mul, Nat.pow_mul] at hb ⊢
  have _ti : T ≤ N := Nat.le_of_lt ht
  exact bound hx hy (Nat.pow_pos hc) (by decide : 0 < 1000000^2)
    hu (Nat.pow_le_pow_left base 2) hxt hxn hyt hyn hb hi hj hij

end StageZero.Ratio

end


/-! ## FiniteRate -/
section

namespace StageZero.Finite
open Ratio Fixed
set_option exponentiation.threshold 70000
set_option maxHeartbeats 2500000
variable {T r Z N m n L R i j : Nat} {x y : Nat → Nat}

structure Curve (T N : Nat) (x : Nat → Nat) (m : Nat) : Prop where
  pos : 0 < m
  tilt : Convex x N
  init : x T * 2^T = 32*m

structure Plan (T r Z : Nat) : Prop where
  two : 2 ≤ T
  pos : 0 < r
  tilt : 75*1000000^2 ≤ 100*r^2
  top : r ≤ 1000000
  budget : 0 < Z
  cap : 4*Z*32*1000000^(2*(T+1)) ≤ 2^T*r^(2*(T+1))

theorem small (w : Plan T r Z) : 4*32*1000000^(2*T) ≤ 2^T*r^(2*T) := by
  have c := w.cap
  rw [Nat.mul_add,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc] at c
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 2*1) (by decide : 0 < 1000000))
  have h := Nat.le_mul_of_pos_right 4 w.budget
  calc
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 32 h))
    _ ≤ _ := c
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w.top _)

theorem scale {u : Nat} (hx : Curve T N x m) (hu : 0 < u) :
    Curve T N (fun i => x i*u) (m*u) := by
  refine ⟨Nat.mul_pos hx.pos hu, ⟨fun i h => Nat.mul_pos (hx.tilt.1 i h) hu,?_⟩,?_⟩
  · intro i a d hi ha hd h
    simpa only [Nat.add_mul,Nat.mul_assoc] using Nat.mul_le_mul_right u (hx.tilt.2 i a d hi ha hd h)
  · calc
      _ = x T * 2^T * u := by ac_rfl
      _ = _ := by rw [hx.init,Nat.mul_assoc]

theorem rate_start (w : Plan T r Z) (hx : Curve T N x m) : 4*x T*1000000^(2*T) ≤ m*r^(2*T) := by
  have b := small w
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^T from Nat.pow_pos (by decide))
  calc
    _ = 4*(x T * 2^T)*1000000^(2*T) := by ac_rfl
    _ = m*(4*32*1000000^(2*T)) := by rw [hx.init]; ac_rfl
    _ ≤ m*(2^T*r^(2*T)) := Nat.mul_le_mul_left _ b
    _ = _ := by ac_rfl

def Large (r N m B : Nat) := m*r^(2*N) ≤ 4*B*1000000^(2*N)

private theorem shrink {x y u v z : Nat} (hz : 0 < z)
    (h : 4*x*z*u ≤ 4*y*z*v) : x*u ≤ y*v := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by decide : 0 < 4) hz)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : x*u*(4*z) = 4*x*z*u))
    (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))

theorem ready (w : Plan T r Z) {B : Nat} (hx : Curve T N x m) (hn : 2*T < N)
    (hb : Large r N m B) :
    x T*r^(2*(N-T)) ≤ B*1000000^(2*(N-T)) := by
  have h : 2*N = 2*T+2*(N-T) := by omega
  unfold Large at hb
  rw [h,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc] at hb
  have h' := Nat.le_trans (Nat.mul_le_mul_right _ (rate_start w hx)) hb
  exact shrink (Nat.pow_pos (by decide : 0 < 1000000)) h'

def ReturnBound (x : Nat → Nat) (N m L R : Nat) :=
  2*x N*L ≤ m*R + x (N-1)*L

theorem tight (w : Plan T r Z) (hx : Curve T N x m) (hn : 2*T < N)
    (u : ReturnBound x N m L R) (h : Large r N m (x N)) :
    x N*(2*L) ≤ m*(3*R) := by
  have p := Ratio.penultimate w.pos w.tilt hx.tilt (by omega : T < N)
    (Nat.le_refl _) (Nat.le_refl _) (ready w hx hn h)
  have q := Nat.mul_le_mul_right L p
  rw [Nat.mul_right_comm _ _ L,Nat.mul_right_comm (x N) _ L] at q
  have z := Nat.le_trans (Nat.mul_le_mul_left (x (N-1)*L) w.tilt)
    (by rw [Nat.mul_left_comm,Nat.mul_left_comm (x N*L) 100]; exact Nat.mul_le_mul_left 100 q :
      x (N-1)*L*(100*r^2) ≤ x N*L*(100*1000000^2))
  unfold ReturnBound at u
  rw [Nat.mul_assoc] at u
  rw [Nat.mul_left_comm (x N),Nat.mul_left_comm m]
  omega

theorem Large.stretch {u v a b : Nat} (h : Large r N u v)
    (ht : v*a ≤ u*b) (hu : 0 < u) : Large r N a b := by
  unfold Large at *
  apply Nat.le_of_mul_le_mul_right _ hu
  calc
    _ = u*r^(2*N)*a := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ h
    _ = 4*1000000^(2*N)*(v*a) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ ht
    _ = _ := by ac_rfl

theorem endpoint (w : Plan T r Z) (hx : Curve T N x m) (hn : 2*T < N) (hl : 0 < L)
    (u : ReturnBound x N m L R) (h : Large r N (2*L) (3*R)) :
    x N*(2*L) ≤ m*(3*R) := by
  rcases Nat.le_total (x N*(2*L)) (m*(3*R)) with a|a
  · exact a
  apply tight w hx hn u
  rw [Nat.mul_comm m, Nat.mul_comm (x N)] at a
  exact h.stretch a (Nat.mul_pos (by decide) hl)

theorem previous (hx : Curve T N x m) (hn : 2 ≤ N)
    (u : x N*L ≤ m*R) : ReturnBound x (N-1) m L R := by
  have p := hx.tilt.2 (N-2) 1 1 (by omega) (by decide) (by decide) (by decide)
  rw [show N-2+1=N-1 by omega,show N-2+2=N by omega] at p
  simp only [Nat.mul_one,Nat.one_mul] at p
  have q := Nat.mul_le_mul_right L p
  rw [Nat.add_mul] at q
  unfold ReturnBound
  rw [show N-1-1=N-2 by omega]
  omega

end StageZero.Finite

end


/-! ## Transfer -/
section

/-! A rate comparison that retains a square-root gain at early indices. -/
namespace StageZero.Finite
open Ratio

set_option maxHeartbeats 2500000
variable {T r Z N m i : Nat} {x : Nat → Nat}

private theorem reserve (w : Plan T r Z) (hx : Curve T N x m) :
    Z*x T*1000000^(2*T) ≤ m*r^(2*T) := by
  have h := w.cap
  rw [Nat.mul_add,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc] at h
  have h' : Z*32*1000000^(2*T) ≤ 2^T*r^(2*T) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 2*1) (by decide : 0 < 1000000))
    have hZ : Z ≤ 4*Z := by omega
    calc
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hZ))
      _ ≤ _ := h
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w.top _)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := T) (by decide : 0 < 2))
  calc
    _ = Z*(x T*2^T)*1000000^(2*T) := by ac_rfl
    _ = m*(Z*32*1000000^(2*T)) := by rw [hx.init]; ac_rfl
    _ ≤ m*(2^T*r^(2*T)) := Nat.mul_le_mul_left _ h'
    _ = _ := by ac_rfl

private theorem retain {c d : Nat} (hc : 0 < c) (hd : 0 < d)
    (hu : 75*d ≤ 100*c) (hx : Convex x N) (hz : 0 < Z)
    (lo : T ≤ i) (hi : 2*i ≤ N)
    (ht : Z*x T*d^T ≤ m*c^T) (hn : x N*d^N ≤ m*c^N) :
    Z*(x i*x i)*d^(2*i) ≤ m*m*c^(2*i) := by
  by_cases fall : T < i → d*x i ≤ c*x (i-1)
  · have left := Ratio.backward hx hc hd hu lo (by omega) (Nat.le_refl _) fall
    have p : Z*x i*d^i ≤ m*c^i := by
      calc
        _ = Z*x i*d^(T+(i-T)) := by rw [Nat.add_sub_of_le lo]
        _ = (x i*d^(i-T))*(Z*d^T) := by rw [Nat.pow_add]; ac_rfl
        _ ≤ (x T*c^(i-T))*(Z*d^T) := Nat.mul_le_mul_right _ left
        _ = (Z*x T*d^T)*c^(i-T) := by ac_rfl
        _ ≤ (m*c^T)*c^(i-T) := Nat.mul_le_mul_right _ ht
        _ = _ := by rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le lo]
    have p' := Nat.le_trans (Nat.mul_le_mul_right (d^i) (Nat.le_mul_of_pos_left (x i) hz)) p
    calc
      _ = (Z*x i*d^i)*(x i*d^i) := by rw [Nat.two_mul,Nat.pow_add]; ac_rfl
      _ ≤ (m*c^i)*(m*c^i) := Nat.mul_le_mul p p'
      _ = _ := by rw [Nat.two_mul,Nat.pow_add]; ac_rfl
  · have ti : T < i := Nat.lt_of_not_ge (fun h => fall (fun g => by omega))
    have rate : c*x (i-1) ≤ x i*d := by
      rw [Nat.mul_comm (x i)]
      exact Nat.le_of_not_ge (fun f => fall (fun _ => f))
    have ha := hx.1 i (by omega)
    have hb := hx.1 (i-1) (by omega)
    have u := Ratio.raised hd hu rate
    have left := Ratio.backward hx ha hb u lo (by omega) (Nat.le_refl _)
      (fun _ => Nat.le_of_eq (Nat.mul_comm _ _))
    have right := Ratio.forward hx ha hb u (i := i) (by omega) (by omega) (Nat.le_refl _)
      (Nat.le_of_eq (Nat.mul_comm _ _))
    let e := N+T-2*i
    have e1 : N-i=i-T+e := by unfold e; omega
    have e2 : e+2*i=T+N := by unfold e; omega
    rw [e1] at right
    have p := Ratio.change_rate hb rate (Ratio.combine ha hb left right)
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := e) hc)
    calc
      _ = (x i*x i*c^e)*(Z*d^(2*i)) := by ac_rfl
      _ ≤ (x T*x N*d^e)*(Z*d^(2*i)) := Nat.mul_le_mul_right _ p
      _ = (Z*x T*x N)*d^(e+2*i) := by rw [Nat.pow_add]; ac_rfl
      _ = (Z*x T*d^T)*(x N*d^N) := by rw [e2,Nat.pow_add]; ac_rfl
      _ ≤ (m*c^T)*(m*c^N) := Nat.mul_le_mul ht hn
      _ = m*m*c^(T+N) := by rw [Nat.pow_add]; ac_rfl
      _ = _ := by rw [← e2,Nat.pow_add]; ac_rfl

/-- A small final value forces a gain at every index in the first half. -/
theorem transfer (w : Plan T r Z) (hx : Curve T N x m) (hn : 2*T < N)
    (lo : T ≤ i) (hi : 2*i ≤ N) (smallN : ¬ Large r N m (x N)) :
    Z*(x i)^2*1000000^(4*i) ≤ m^2*r^(4*i) := by
  -- The supplied window is wider than needed at this one index.
  have _window : T < N := Nat.lt_of_le_of_lt (by omega) hn
  have h := reserve w hx
  have b : x N*1000000^(2*N) ≤ m*r^(2*N) := by
    unfold Large at smallN
    rw [Nat.mul_assoc] at smallN
    omega
  rw [Nat.pow_mul,Nat.pow_mul] at h b
  have p := retain (Nat.pow_pos w.pos) (by decide : 0 < 1000000^2) w.tilt
    hx.tilt w.budget lo hi h b
  rw [← Nat.pow_mul, ← Nat.pow_mul, show 2*(2*i)=4*i by omega] at p
  simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using p

end StageZero.Finite

end


/-! ## FinitePair -/
section

namespace StageZero.Finite
open Ratio Fixed
set_option exponentiation.threshold 70000
set_option maxHeartbeats 2500000
variable {T r Z N m n L R i j : Nat} {x y : Nat → Nat}

private theorem simplify_pair {x y a c d b t : Nat}
    (ht : 0 < t) (hc : 0 < c) (hm : 0 < m) (hn : 0 < n) (hl : 0 < L)
    (cap : 4*b*32*d ≤ t*c) (init : a*t = 32*m)
    (h : x*(L*n)*(y*(L*m))*c ≤ a*(L*n)*(R*(m*n))*d) :
    2*x*(2*y)*(b*L) ≤ R*(m*n) := by
  apply Nat.le_of_mul_le_mul_right _
    (Nat.mul_pos (Nat.mul_pos hl (Nat.mul_pos hm hn)) (Nat.mul_pos ht hc))
  calc
    _ = x*(L*n)*(y*(L*m))*c*(4*b*t) := by rw [show 4=2*2 by decide]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ h
    _ = R*(m*n)*(L*n)*(a*t)*(4*b*d) := by ac_rfl
    _ = R*(m*n)*(L*(m*n))*(4*b*32*d) := by rw [init]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ cap
    _ = _ := by ac_rfl

theorem init_eq (hx : Curve T N x m) (hy : Curve T N y m) :
    x T = y T := by
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2)) (hx.init.trans hy.init.symm)

theorem pair (w : Plan T r Z) (hx : Curve T N x m) (hy : Curve T N y n) (hn : 2*T < N) (hl : 0 < L)
    (hx' : x N*L ≤ m*R) (hy' : y N*L ≤ n*R) (h : Large r N L R)
    (hi : T ≤ i) (hj : T ≤ j) (hij : i+j=N ∨ i+j+1=N) :
    2*x i*(2*y j)*(Z*L) ≤ R*(m*n) := by
  have X := scale hx (Nat.mul_pos hl hy.pos)
  have Y := scale hy (Nat.mul_pos hl hx.pos)
  rw [show n*(L*m)=m*(L*n) by ac_rfl] at Y
  have u : x N*(L*n) ≤ R*(m*n) := by
    rw [← Nat.mul_assoc, Nat.mul_comm R, Nat.mul_right_comm m]
    exact Nat.mul_le_mul_right _ hx'
  have v : y N*(L*m) ≤ R*(m*n) := by
    rw [← Nat.mul_assoc, Nat.mul_comm m n, Nat.mul_comm R, Nat.mul_right_comm n]
    exact Nat.mul_le_mul_right _ hy'

  have b : Large r N (m*(L*n)) (R*(m*n)) := by
    apply h.stretch _ hl
    exact Nat.le_of_eq (by ac_rfl)
  have rr := ready w X hn b
  have result := Ratio.product (x := fun i => x i*(L*n)) (y := fun i => y i*(L*m))
    (A := x T*(L*n)) (B := R*(m*n)) (N := N) (T := T) w.pos w.tilt w.top X.tilt (by omega : T < N) (Nat.le_refl _) u rr
    Y.tilt (Nat.le_of_eq (init_eq Y X)) v hi hj hij
  exact simplify_pair (x := x i) (y := y j) (a := x T) (t := 2^T)
    (c := r^(2*(T+1))) (d := 1000000^(2*(T+1))) (Nat.pow_pos (by decide)) (Nat.pow_pos w.pos)
    hx.pos hy.pos hl w.cap hx.init result

end StageZero.Finite

end


/-! ## OrbitPoly -/
section

namespace StageZero.OrbitGraph

theorem diff_step (a d D t B C K p q r : Int) :
    a*a*(D^2*B + D*t*p) - 2*a*d*(D^2*C + D*(t*2)*q) + d*d*(D^2*K + D*(t*2*2)*r) =
    D^2*(a*a*B - 2*a*d*C + d*d*K) + D*t*(a*a*p - 4*a*d*q + 4*d*d*r) := by
  simp only [Int.mul_add, Int.sub_eq_add_neg, Int.mul_neg, Int.neg_add,
    show (4:Int)=2*2 from rfl]
  ac_rfl

private theorem base (a g : Int) (ha : 0 ≤ a) (hg : 0 ≤ g) (had : 3*g ≤ 2*a) :
    2*a*a + 2*g*g ≤ 32*(a-g)*(a-g) := by
  have ha' := Int.mul_le_mul (show a ≤ 3*(a-g) by omega) (show a ≤ 3*(a-g) by omega)
    ha (by omega)
  have hg' := Int.mul_le_mul (show g ≤ 2*(a-g) by omega) (show g ≤ 2*(a-g) by omega)
    hg (by omega)
  rw [show 3*(a-g)*(3*(a-g)) = 9*((a-g)*(a-g)) by
    rw [show (9:Int)=3*3 from rfl]; ac_rfl] at ha'
  rw [show 2*(a-g)*(2*(a-g)) = 4*((a-g)*(a-g)) by
    rw [show (4:Int)=2*2 from rfl]; ac_rfl] at hg'
  rw [Int.mul_assoc, Int.mul_assoc 2 g, Int.mul_assoc 32]
  have hs := Int.mul_nonneg (show 0 ≤ a-g by omega) (show 0 ≤ a-g by omega)
  omega

theorem start_bound (a d D : Nat) (had : 3 * D^2 * d ≤ 2 * a)
    (e0 e2 : Int) (h0 : 0 ≤ e0) (h2 : 4 * e2 ≤ (D : Int)^2 * (D:Int)^2 * e0) :
    2 * (a:Int) * a * e0 + 8 * (d:Int) * d * e2 ≤
      (a:Int)*a*(32*e0) - 2*(a:Int)*d*((D:Int)^2*(32*e0)) +
      (d:Int)*d*((D:Int)^2*((D:Int)^2*(32*e0))) := by
  let g := (D:Int)^2 * d
  have hh : 3*g ≤ 2*(a:Int) := by
    have h := Int.ofNat_le.mpr had
    rw [Nat.pow_two] at h
    simp only [Int.ofNat_mul] at h
    unfold g
    rw [← Int.mul_assoc]
    simpa [Int.pow_succ] using h
  have hg : 0 ≤ g := by
    unfold g
    simp [Int.pow_succ]
    exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  calc
    _ = 2 * (a:Int) * a * e0 + (2 * (d:Int) * d) * (4 * e2) := by
      rw [show (8:Int)=2*4 from rfl]; ac_rfl
    _ ≤ 2 * (a:Int) * a * e0 + (2 * (d:Int) * d) * ((D:Int)^2 * (D:Int)^2 * e0) :=
      Int.add_le_add (Int.le_refl _)
        (Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg
          (Int.mul_nonneg (by decide) (by omega)) (by omega)))
    _ = (2 * (a:Int) * a + 2 * g * g) * e0 := by unfold g; rw [Int.add_mul]; ac_rfl
    _ ≤ 32 * ((a:Int)-g) * ((a:Int)-g) * e0 :=
      Int.mul_le_mul_of_nonneg_right (base a g (by omega) hg hh) h0
    _ = _ := by
      unfold g
      rw [Int.mul_assoc 32, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      simp only [Int.mul_sub, Int.sub_mul, Int.sub_eq_add_neg, Int.mul_neg, Int.neg_mul,
        Int.neg_neg, Int.neg_add, show (2:Int)=1+1 from rfl, Int.add_mul, Int.mul_add, Int.one_mul]
      ac_rfl

end StageZero.OrbitGraph

end


/-! ## OrbitConvex -/
section

/-!
Telescoping the signed bound with an initial reserve. The powers 2^i
are external to the directed-edge energy of the scaled walk.
-/
namespace StageZero.OrbitGraph
open Block
variable {V : Type} {E : V → V → Prop}
noncomputable section

def C (F : Frame E) (xs : List V) (x : V × V → Int) : Nat → Int
  | 0 => 32 * (energy F xs x 0 : Int)
  | i+1 => (F.D : Int)^2 * C F xs x i + (F.D : Int)*2^i*cross F xs x i


theorem sq_as_mul (a : Int) : a^2 = a*a := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

theorem mass_le_of_rec (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (x : V × V → Int) (B : Nat → Int)
    (base : (energy F xs x 0 : Int) ≤ B 0)
    (rec : ∀ i, B (i+1) = (F.D : Int)^2 * B i + (F.D : Int)*2^i*cross F xs x i)
    (i : Nat) : (2 : Int)^i * energy F xs x i ≤ B i := by
  induction i with
  | zero => rw [Int.pow_zero, Int.one_mul]; exact base
  | succ i ih =>
    have h := Int.mul_le_mul_of_nonneg_left (equation_two_signed F nd all x i)
      (Int.pow_nonneg (m := i) (by decide : (0 : Int) ≤ 2))
    rw [← Int.mul_assoc, ← Int.pow_succ, Int.mul_add, Int.mul_left_comm,
      Int.mul_left_comm _ (F.D : Int), ← Int.mul_assoc (F.D : Int) (2^i)] at h
    rw [rec, sq_as_mul]
    exact Int.le_trans h (Int.add_le_add (Int.mul_le_mul_of_nonneg_left ih (square _))
      (Int.le_refl _))

theorem mass_le_C (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (x : V × V → Int) (i : Nat) :
    (2 : Int)^i * energy F xs x i ≤ C F xs x i := by
  apply mass_le_of_rec F nd all x (C F xs x)
  · rw [C]
    omega
  · intro j
    rw [C]

theorem C_nonneg (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (x : V × V → Int) (i : Nat) :
    0 ≤ C F xs x i :=
  Int.le_trans (Int.mul_nonneg (Int.pow_nonneg (by decide)) (Int.ofNat_nonneg _))
    (mass_le_C F nd all x i)


/-- A signed two-term combination. -/
def comb (a b : Int) (x y : V × V → Int) := fun i => a * x i - b * y i

theorem step_comb (F : Frame E) (xs : List V) (a b : Int) (x y : V × V → Int) :
    step F xs (comb a b x y) = comb a b (step F xs x) (step F xs y) := by
  funext i
  simp only [step, applyPair, comb, Int.mul_sub, Int.mul_left_comm _ a,
    Int.mul_left_comm _ b, total_sub, mul_total]

theorem orbit_comb (F : Frame E) (xs : List V) (a b : Int) (x y : V × V → Int) (j : Nat) :
    orbit F xs (comb a b x y) j = comb a b (orbit F xs x j) (orbit F xs y j) := by
  induction j with
  | zero => simp only [orbit]
  | succ j ih => rw [orbit, ih, step_comb, ← orbit, ← orbit]

theorem orbit_shift (F : Frame E) (xs : List V) (x : V × V → Int) (i j : Nat) :
    orbit F xs (orbit F xs x i) j = orbit F xs x (i+j) := by
  induction j with
  | zero => rw [orbit, Nat.add_zero]
  | succ j ih => rw [orbit, ih, Nat.add_succ, ← orbit]

theorem dot_comb (F : Frame E) (xs : List V) (a b : Int)
    (x y u v : V × V → Int) :
    edgeDot F xs (comb a b x y) (comb a b u v) =
      a * (a * edgeDot F xs x u - b * edgeDot F xs x v) -
      b * (a * edgeDot F xs y u - b * edgeDot F xs y v) := by
  simp only [edgeDot, dot, comb, Int.sub_mul, Int.mul_assoc, Int.mul_sub,
    Int.mul_left_comm (x _) a, Int.mul_left_comm (x _) b, Int.mul_left_comm (y _) a,
    Int.mul_left_comm (y _) b, total_sub, mul_total]

  omega

theorem affine_square (a d p q r : Int) :
    a * (a * p - 2*d * q) - 2*d * (a * q - 2*d * r) =
    a*a*p - 4*a*d*q + 4*d*d*r := by
  rw [Int.mul_sub, Int.mul_sub, ← Int.mul_assoc a a]
  rw [show a * (2*d*q) = 2*(a*d*q) from by ac_rfl,
    show 2*d*(a*q) = 2*(a*d*q) from by ac_rfl,
    show 2*d*(2*d*r) = 2*2*(d*d*r) from by ac_rfl,
    show 4*a*d*q = 4*(a*d*q) from by ac_rfl,
    show 4*d*d*r = 4*(d*d*r) from by ac_rfl]
  omega

theorem cross_comb_shift (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (x : V × V → Int) (a d : Int) (i : Nat) :
    cross F xs (comb a (2*d) x (orbit F xs x 2)) i =
      a*a*cross F xs x i - 4*a*d*cross F xs x (i+1) + 4*d*d*cross F xs x (i+2) := by
  unfold cross
  rw [orbit_comb, orbit_shift]
  have revcomb (u v : V × V → Int) :
      rev (comb a (2*d) u v) = comb a (2*d) (rev u) (rev v) := rfl
  rw [revcomb, dot_comb, rev_orbit F nd all, rev_orbit F nd all,
    show 2+(2*i+1) = 2*(i+1)+1 by omega,
    show 2+(2*(i+1)+1) = 2*(i+2)+1 by omega]
  exact affine_square _ _ _ _ _


private theorem square_sub_bound (a d x y : Int) :
    (a*x - 2*d*y)*(a*x - 2*d*y) ≤ 2*a*a*(x*x) + 8*d*d*(y*y) := by
  let r := a*x
  let s := 2*d*y
  have h := square (r+s)
  rw [Int.add_mul, Int.mul_add, Int.mul_add] at h
  have m : 2*a*a*(x*x) = 2*(r*r) := by unfold r; ac_rfl
  have n : 8*d*d*(y*y) = 2*(s*s) := by
    unfold s
    rw [show (8 : Int) = 2*2*2 by decide]
    ac_rfl
  rw [m, n]
  change (r-s)*(r-s) ≤ _
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  omega

theorem energy_comb (F : Frame E) (xs : List V) (x y : V × V → Int) (a d : Int) :
    (energy F xs (comb a (2*d) x y) 0 : Int) ≤
      2*a*a*energy F xs x 0 + 8*d*d*energy F xs y 0 := by
  rw [energy_cast, energy_cast, energy_cast]
  simp only [orbit]
  have h := total_le (xs := xs) (fun v _ => total_le (xs := F.nbr v)
    (fun u _ => square_sub_bound a d (x (v,u)) (y (v,u))))
  simp only [total_add,mul_total] at h
  exact h

theorem early (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (x : V × V → Int)
    (h0 : cross F xs x 0 = 0) (h1 : cross F xs x 1 = 0) :
    4 * (energy F xs x 2 : Int) ≤ (F.D : Int)^2 * (F.D : Int)^2 * energy F xs x 0 := by
  have a := equation_two_signed F nd all x 0
  have b := equation_two_signed F nd all x 1
  rw [h0, Int.mul_zero, Int.add_zero] at a
  rw [h1, Int.mul_zero, Int.add_zero] at b
  change 2 * (energy F xs x 1 : Int) ≤ (F.D : Int)*F.D * energy F xs x 0 at a
  have h := Int.mul_le_mul_of_nonneg_left a (square (F.D : Int))
  rw [Int.mul_left_comm _ 2, ← Int.mul_assoc _ _ (energy F xs x 0 : Int)] at h
  rw [sq_as_mul]
  change 2 * (energy F xs x 2 : Int) ≤ (F.D : Int)*F.D * energy F xs x 1 at b
  omega


/-- Strong form of the second-difference inequality. It dominates
    the squared norm of the actual discrepancy orbit at each time. -/
theorem difference_mass (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (x : V × V → Int)
    (h0 : cross F xs x 0 = 0) (h1 : cross F xs x 1 = 0)
    (a d : Nat) (had : 3 * F.D^2 * d ≤ 2 * a) (i : Nat) :
    (2 : Int)^i * energy F xs (comb a (2*d) x (orbit F xs x 2)) i ≤
      (a:Int)*a*C F xs x i - 2*(a:Int)*d*C F xs x (i+1) + (d:Int)*d*C F xs x (i+2) := by
  let B := fun j => (a:Int)*a*C F xs x j - 2*(a:Int)*d*C F xs x (j+1) +
    (d:Int)*d*C F xs x (j+2)
  apply mass_le_of_rec F nd all _ B
  · have start := start_bound a d F.D had (energy F xs x 0) (energy F xs x 2)
      (Int.ofNat_nonneg _) (early F nd all x h0 h1)
    have init := energy_comb F xs x (orbit F xs x 2) a d
    have e : energy F xs (orbit F xs x 2) 0 = energy F xs x 2 := by
      unfold energy
      rw [orbit]
    rw [e] at init
    unfold B
    change _ ≤ (a:Int)*a*C F xs x 0 - 2*(a:Int)*d*C F xs x 1 + (d:Int)*d*C F xs x 2
    simp only [C, h0, h1, Int.mul_zero, Int.add_zero]
    exact Int.le_trans init start
  · intro j
    unfold B
    rw [cross_comb_shift F nd all]
    have recC (k : Nat) : C F xs x (k+1) =
        (F.D : Int)^2 * C F xs x k + (F.D : Int)*2^k*cross F xs x k := by rw [C]
    conv =>
      lhs
      rw [recC j, recC (j+1), recC (j+2), Int.pow_succ 2 (j+1), Int.pow_succ 2 j]
    exact diff_step _ _ _ _ _ _ _ _ _ _

theorem convex (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (x : V × V → Int)
    (h0 : cross F xs x 0 = 0) (h1 : cross F xs x 1 = 0)
    (a d : Nat) (had : 3 * F.D^2 * d ≤ 2 * a) (i : Nat) :
    2*(a:Int)*d*C F xs x (i+1) ≤ (a:Int)*a*C F xs x i + (d:Int)*d*C F xs x (i+2) := by
  have h : 0 ≤ (a:Int)*a*C F xs x i - 2*(a:Int)*d*C F xs x (i+1) +
      (d:Int)*d*C F xs x (i+2) :=
    Int.le_trans (Int.mul_nonneg (Int.pow_nonneg (by decide)) (Int.ofNat_nonneg _))
      (difference_mass F nd all x h0 h1 a d had i)
  omega

end
end StageZero.OrbitGraph

end


/-! ## EmbedZero -/
section

namespace StageZero.Embed
open Scalar Block OrbitGraph
variable {V : Type} {E : V → V → Prop} {F : Frame E} {xs : List V}

def size (N : Nat) (s : Test F) :=
  (2*F.D^2)^N * StageZero.energy (F.nbr s.v) s.u

noncomputable def point (xs : List V) (N : Nat) (s : Test F) (i : Nat) :=
  (C F xs (incoming s) i).toNat * (2*F.D^2)^(N-i)

theorem size_pos (N : Nat) (s : Test F) : 0 < size N s :=
  Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos F.pos))) s.nz

theorem num_zero (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (s : Test F)
    {t p : Nat} (g : High E t) (hp : 0 < p) (lo : p ≤ t) : num xs p s = 0 := by
  have h := (quotient_iff s).mp ((quotient_test F nd all).mp
    (short_radius F xs nd all g hp lo) s)
  rw [Nat.one_mul,Nat.zero_mul,Nat.zero_mul] at h
  exact Nat.eq_zero_of_le_zero h

theorem cross_zero (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (s : Test F)
    {t : Nat} (g : High E t) {i : Nat} (lo : 2*i+2 ≤ t) :
    cross F xs (incoming s) i = 0 := by
  rw [← num_even nd all, num_zero nd all s g (by omega) lo]
  rfl

theorem cross_nonneg (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (s : Test F) (i : Nat) :
    0 ≤ cross F xs (incoming s) i := by
  rw [← num_even nd all]
  exact Int.ofNat_nonneg _

end StageZero.Embed

end


/-! ## Point -/
section

/-!
Change scale in the graph second-difference inequality. The common
factor at time i is H^(N-i) with H = 2 D². An admissible rational
tilt a/d ≥ 3/4 becomes H a/d ≥ 3 D²/2 on the raw sequence.
-/
namespace StageZero.Finite
set_option exponentiation.threshold 70000
open Embed Scalar OrbitGraph
variable {V : Type} {E : V → V → Prop} {F : Frame E} {xs : List V} {N T : Nat}

theorem reserve_pos (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (s : Test F) (i : Nat) : 0 < C F xs (incoming s) i := by
  induction i with
  | zero =>
    rw [C, incoming_energy nd all]
    exact Int.mul_pos (by decide) (by have := s.nz; omega)
  | succ i ih =>
    rw [C, sq_as_mul]
    have hd : 0 < (F.D : Int) := by have := F.pos; omega
    have lhs := Int.mul_pos (Int.mul_pos hd hd) ih
    have rhs := Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hd)
      (Int.pow_nonneg (m := i) (by decide : (0:Int) ≤ 2))) (cross_nonneg nd all s i)
    omega

theorem reserve_start (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (s : Test F) (g : High E (2*T)) (i : Nat) (hi : i ≤ T) :
    (C F xs (incoming s) i).toNat = (F.D^2)^i * (32 * StageZero.energy (F.nbr s.v) s.u) := by
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg (C_nonneg F nd all _ _)]
  induction i with
  | zero =>
    rw [C, incoming_energy nd all, Nat.pow_zero, Nat.one_mul, Int.ofNat_mul]
    rfl
  | succ i ih =>
    rw [C, cross_zero nd all s g (by omega), Int.mul_zero, Int.add_zero, ih (by omega),
      @Nat.pow_succ' (F.D^2) i, Nat.mul_assoc, Int.ofNat_mul (F.D^2), Int.natCast_pow]

theorem point_start (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (s : Test F) (g : High E (2*T)) (i : Nat) (hi : i ≤ T) (hn : i ≤ N) :
    point xs N s i * 2^i = 32 * size N s := by
  unfold point size
  rw [reserve_start nd all s g i hi]
  conv =>
    rhs
    rw [← Nat.add_sub_of_le hn, Nat.pow_add, Nat.mul_pow]
  ac_rfl


private theorem scaled_tilt (D a d : Nat) (h : 75*d ≤ 100*a) :
    3 * D^2 * d ≤ 2 * (a * (2*D^2)) := by
  calc
    _ = 3*d * D^2 := by ac_rfl
    _ ≤ 2*(a*2) * D^2 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ac_rfl

private theorem tilt_at {B : Nat → Nat} {i a d H : Nat} (hi : i+2 ≤ N)
    (ht : 2*(a*H)*d*B (i+1) ≤ (a*H)*(a*H)*B i + d*d*B (i+2)) :
    2*a*d*(B (i+1) * H^(N-(i+1))) ≤
      a*a*(B i * H^(N-i)) + d*d*(B (i+2) * H^(N-(i+2))) := by
  have hm : H^(N-(i+1)) = H^(N-(i+2)) * H := by
    rw [show N-(i+1) = N-(i+2)+1 by omega, Nat.pow_succ]
  have he : H^(N-i) = H^(N-(i+2)) * H * H := by
    rw [show N-i = N-(i+1)+1 by omega, Nat.pow_succ, hm]
  have h := Nat.mul_le_mul_right (H^(N-(i+2))) ht
  rw [Nat.add_mul] at h
  rw [hm, he]
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

theorem point_tilt (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (s : Test F) (ht : 2 ≤ T) (g : High E (2*T)) (i a d : Nat) (hi : i+2 ≤ N)
    (ht : 75*d ≤ 100*a) :
    2*a*d*point xs N s (i+1) ≤ a*a*point xs N s i + d*d*point xs N s (i+2) := by
  apply tilt_at (B := fun j => (C F xs (incoming s) j).toNat) (H := 2*F.D^2) hi
  apply Int.ofNat_le.mp
  simp only [Int.ofNat_add, Int.ofNat_mul, Int.toNat_of_nonneg (C_nonneg F nd all _ _)]
  have h := convex F nd all (incoming s)
    (cross_zero nd all s g (by omega)) (cross_zero nd all s g (by omega))
    _ _ (scaled_tilt F.D a d ht) i
  simpa only [Int.ofNat_mul] using h

theorem curve (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (s : Test F) (ht : 2 ≤ T) (g : High E (2*T))
    (hn : 2*T < N) : Curve T N (point xs N s) (size N s) := by
  refine ⟨size_pos N s, ⟨?_, ?_⟩, point_start nd all s g _ (Nat.le_refl _) (by omega)⟩
  · intro i _
    exact Nat.mul_pos (by have := reserve_pos nd all s i; omega)
      (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos F.pos)))
  · intro i a d hi _ _ ht'
    exact point_tilt nd all s ht g i a d hi ht'

end StageZero.Finite

end


/-! ## EmbedReturn -/
section

/-!
Common-denominator identities for the finite sequence. point/size
records the normalized reserve. At even lengths p=2i+2 the return
quotient is exactly twice the new reserve minus the previous one.
The odd case uses the mass bound on the orbit at time i.
-/
namespace StageZero.Embed
open Scalar NNcut OrbitGraph
variable {V : Type} {E : V → V → Prop} {F : Frame E} {xs : List V}
variable {i N L R p : Nat}

theorem Cnat_step (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (s : Test F) (i : Nat) :
    (C F xs (incoming s) (i+1)).toNat =
      F.D^2 * (C F xs (incoming s) i).toNat + F.D * 2^i * num xs (2*i+2) s := by
  apply Int.ofNat_inj.mp
  simp only [Int.toNat_of_nonneg (C_nonneg F nd all _ _), Int.ofNat_add, Int.ofNat_mul,
    Int.natCast_pow, num_even nd all]
  rw [C]
  rfl

private def bump (D N i : Nat) := 2 * D * 2^i * (2*D^2)^(N-(i+1))

private theorem bump_pos (D : Nat) (hd : 0 < D) (N i : Nat) : 0 < bump D N i :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hd) (Nat.pow_pos (by decide)))
    (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos hd)))

theorem scale_pow (D : Nat) (h : i ≤ N) :
    (2*D^2)^N = 2^i * D^(2*i) * (2*D^2)^(N-i) := by
  rw [Nat.pow_mul, ← Nat.mul_pow, ← Nat.pow_add, Nat.add_sub_of_le h]

private theorem bump_pow (D : Nat) (h : i+1 ≤ N) :
    bump D N i * D^(2*i+1) = (2*D^2)^N := by
  rw [scale_pow D h, Nat.mul_succ, Nat.pow_succ D (2*i), Nat.pow_succ 2 i,
    Nat.pow_add, Nat.pow_two]
  unfold bump
  rw [Nat.pow_two]
  ac_rfl

private theorem step_eq (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (s : Test F)
    (h : i+1 ≤ N) :
    2*point xs N s (i+1) =
      bump F.D N i * num xs (2*i+2) s + point xs N s i := by
  unfold point bump
  rw [Cnat_step nd all, show N-i = N-(i+1)+1 by omega, Nat.pow_succ _ (N-(i+1)),
    Nat.add_mul, Nat.mul_add, Nat.add_comm]
  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem point_iff (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (s : Test F)
    (h : i+1 ≤ N) :
    (quotient xs (2*i+2) s).upper L R ↔
      2*point xs N s (i+1)*L ≤ size N s*R + point xs N s i * L := by
  rw [quotient_iff, show 2*i+2-1 = 2*i+1 by omega, step_eq nd all s h, Nat.add_mul,
    Nat.add_le_add_iff_right]
  change L * num xs (2*i+2) s ≤ _ ↔ _
  rw [← Nat.mul_le_mul_left_iff (bump_pos _ F.pos N i)]
  unfold size
  rw [← bump_pow _ h]
  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem point_odd (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (s : Test F)
    (h : i ≤ N) :
    (quotient xs (2*i+1) s).upper (size N s) (point xs N s i) := by
  rw [quotient_iff, show 2*i+1-1 = 2*i by omega]
  change size N s * num xs (2*i+1) s ≤ _
  have bound : 2^i * num xs (2*i+1) s ≤ (C F xs (incoming s) i).toNat := by
    apply Nat.le_trans (Nat.mul_le_mul_left (2^i) (num_odd nd all s i))
    apply Int.ofNat_le.mp
    rw [Int.ofNat_mul,Int.natCast_pow,Int.toNat_of_nonneg (C_nonneg F nd all _ _)]
    exact mass_le_C F nd all (incoming s) i
  unfold size point
  rw [scale_pow F.D h]
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ bound)))
  ac_rfl

theorem quotient_le (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (s : Test F)
    (hp : 0 < p) (h : p ≤ 2*N) :
    (quotient xs p s).Le (rat (2*point xs N s (p/2)) (size N s) (size_pos N s)) := by
  rw [le_rat]
  rcases (show (∃ j, p = 2*j+1) ∨ (∃ j, p = 2*j+2) by
    by_cases e : p%2 = 1
    · exact Or.inl ⟨p/2, by omega⟩
    · exact Or.inr ⟨p/2-1, by omega⟩) with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · rw [show (2*j+1)/2 = j by omega]
    exact NNcut.mono _ (size_pos N s) (size_pos N s)
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))
      (point_odd nd all s (by omega))
  · rw [show (2*j+2)/2 = j+1 by omega, point_iff nd all s (by omega : j+1 ≤ N),
      Nat.mul_comm (size N s)]
    exact Nat.le_add_right _ _

end StageZero.Embed

end


/-! ## OrbitScalar -/
section

/-!
Pass directly from pairs of normalized integer directions to products of
return radii. A rational upper bound on the final radius then suffices to
contradict the charge recurrence. No extremizing direction is assumed.
-/
namespace StageZero.OrbitScalar
open NNcut Scalar
set_option exponentiation.threshold 70000

variable {V I J : Type} {E : V → V → Prop} {X Y : NNcut} {L R : Nat}

/-- A positive grid ceiling of the supremum admits a directional witness
above the preceding grid point. This does not assert that a direction
attains the exact supremum. -/
theorem grid_witness (f : I → NNcut)
    (sup : ∀ d a, 0 < d → (X.upper d a ↔ ∀ s, (f s).upper d a))
    (n : Nat) (hn : 0 < n) (hg : 0 < X.grid n hn) :
    ∃ s, (rat (X.grid n hn - 1) n hn).Le (f s) := by
  apply Classical.byContradiction
  intro no
  have hx : X.upper n (X.grid n hn - 1) := by
    apply (sup _ _ hn).mpr
    intro s
    apply Classical.byContradiction
    exact fun h => no ⟨s, rat_le_of_not_upper hn h⟩
  have := X.grid_le hn hx
  omega

/-- Taking two independent suprema preserves a common product bound,
even for empty families of directions with supremum zero. -/
theorem sup_pair_upper (f : I → NNcut) (g : J → NNcut)
    (sx : ∀ d a, 0 < d → (X.upper d a ↔ ∀ s, (f s).upper d a))
    (sy : ∀ d a, 0 < d → (Y.upper d a ↔ ∀ t, (g t).upper d a))
    (hl : 0 < L) (h : ∀ s t, (mul (f s) (g t)).upper L R) :
    (mul X Y).upper L R := by
  apply (mul_upper_iff_grid hl).mpr
  intro n hn
  by_cases x : X.grid n hn = 0
  · simp [x]
  by_cases y : Y.grid n hn = 0
  · simp [y]
  obtain ⟨s,hs⟩ := grid_witness f sx n hn (Nat.pos_of_ne_zero x)
  obtain ⟨t,ht⟩ := grid_witness g sy n hn (Nat.pos_of_ne_zero y)
  exact rat_mul_lower hs ht hl (h s t)

theorem pair_upper (F : Frame E) {xs : List V} (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    {p q L R : Nat} (hl : 0 < L)
    (h : ∀ s t : Test F, (mul (quotient xs p s) (quotient xs q t)).upper L R) :
    (mul (powerRadius F xs all p) (powerRadius F xs all q)).upper L R :=
  sup_pair_upper (quotient xs p) (quotient xs q)
    (fun _ _ _ => quotient_test F nd all) (fun _ _ _ => quotient_test F nd all) hl h

/-- Clearing a fixed positive denominator in a pointwise family of
upper bounds yields the corresponding comparison of closed cuts. -/
theorem le_scaled {a d : Nat} (hd : 0 < d)
    (h : ∀ l r, 0 < l → Y.upper l r → X.upper (d*l) (a*r)) :
    X.Le (mul (rat a d hd) Y) := by
  apply le_mul.mpr
  intro u l v r hu hl hv hr
  apply X.mono (Nat.mul_pos hd hl) (Nat.mul_pos hu hl) _ (h l r hl hr)
  change a*u ≤ v*d at hv
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
    Nat.mul_le_mul_right (r*l) hv

/-- Direct contradiction with the weighted return inequality.
The supplied upper estimates must hold for every positive-denominator
upper bound on the final radius. No spectral assumption occurs here. -/
theorem contradiction (r : Nat → NNcut) {N : Nat} (hn : 65536 < N) (hk : 2*N ≤ 2^16333)
    (recurrence : (r (2*N)).Le (chargeCut r (2*N) (lengths 65536 (2*N))))
    (h : ∀ L R, 0 < L → (r (2*N)).upper L R → 0 < R ∧
      (r (2*N-2)).upper (7*L) (8*R) ∧ ∀ q, q ∈ lengths 65536 (2*N) →
      (mul (r (2*N-q)) (r q)).upper (Fixed.budget*7*L) (8*R)) : False := by
  let M := mul (rat 8 7 (by decide)) (r (2*N))
  have pos : (r (2*N)).Positive := fun hz => Nat.lt_irrefl 0 (h 1 0 (by decide) hz).1
  have posM : M.Positive := (positive_of_rat (by decide : 0 < 8) (le_refl _)).mul pos
  have lower : (mul (rat 7 8 (by decide)) M).Le (r (2*N)) := by
    unfold M
    rw [← NNcut.mul_assoc, mul_rat, NNcut.mul_comm]
    intro l t hl ht
    apply (mul_rat_upper_iff (by decide) hl).mpr
    exact mono _ hl (Nat.mul_pos hl (by decide)) (Nat.le_of_eq (by
      rw [show 7*8=8*7 by decide]; ac_rfl)) ht
  have small : 8*slots 65536 (2*N-(65536+1)) ≤ Fixed.budget :=
    Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_add_right _ 1))
      (stage_zero_budget _ (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 2)) hk)
  apply impossible M posM lower
  apply recurrence.trans
  apply charge_bound r M Fixed.budget_pos small
  · have sh : (r (2*N-2)).Le M :=
      le_scaled (by decide) (fun l t hl ht => (h l t hl ht).2.1)
    apply sh.trans
    exact le_scaled (by decide) (fun l t hl ht =>
      mono _ hl (Nat.mul_pos (by decide) hl) (by
        simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
          Nat.mul_le_mul_right (t*l) (by decide : 999^2 ≤ 1000^2)) ht)
  · intro q hq
    unfold M
    rw [← NNcut.mul_assoc,mul_rat,Nat.one_mul]
    exact le_scaled _ (fun l t hl ht => (h l t hl ht).2.2 q hq)

end StageZero.OrbitScalar

end


/-! ## AnyScalar -/
section

/-!
A variable girth cutoff and placement budget. The ratio 2/3 leaves
a strict margin over the earlier upper bound 63/100.
-/
namespace StageZero.OrbitScalar
open NNcut

private theorem margin {M x : NNcut} (pos : M.Positive)
    (lower : (mul (rat 2 3 (by decide)) M).Le x)
    (upper : x.Le (mul (rat 63 100 (by decide)) M)) : False := by
  have e : (rat 2 3 (by decide)).Le (rat 63 100 (by decide)) :=
    mul_cancel_right pos (lower.trans upper)
  have f : 2*100 ≤ 63*3 := e (by decide : 0 < 100) (R := 63) (Nat.le_refl _)
  omega

theorem any_contradiction (r : Nat → NNcut) {T N B : Nat}
    (ht : 2 ≤ T) (hn : 2*T < N) (hb : 0 < B)
    (budget : 8*slots (2*T) (2*N-(2*T+1)) ≤ B)
    (recurrence : (r (2*N)).Le (chargeCut r (2*N) (lengths (2*T) (2*N))))
    (h : ∀ L R, 0 < L → (r (2*N)).upper L R → 0 < R ∧
      (r (2*N-2)).upper (2*L) (3*R) ∧ ∀ q, q ∈ lengths (2*T) (2*N) →
      (mul (r (2*N-q)) (r q)).upper (B*2*L) (3*R)) : False := by
  have hN : 0 < N := by omega
  let M := mul (rat 3 2 (by decide)) (r (2*N))
  have pos : (r (2*N)).Positive := by
    intro hz
    have z : (r (2*N)).upper N 0 := mono _ (by decide) hN (by simp) hz
    exact Nat.lt_irrefl 0 (h N 0 hN z).1
  have posM : M.Positive := (positive_of_rat (by decide : 0 < 3) (le_refl _)).mul pos
  have lower : (mul (rat 2 3 (by decide)) M).Le (r (2*N)) := by
    unfold M
    rw [← NNcut.mul_assoc, mul_rat, NNcut.mul_comm]
    intro l t hl ht'
    apply (mul_rat_upper_iff (by decide) hl).mpr
    exact mono _ hl (Nat.mul_pos hl (by decide)) (Nat.le_of_eq (by
      rw [show 2*3=3*2 by decide]; ac_rfl)) ht'
  apply margin posM lower
  apply recurrence.trans
  apply charge_bound r M hb budget
  · have sh : (r (2*N-2)).Le M :=
      le_scaled (by decide) (fun l t hl hh => (h l t hl hh).2.1)
    apply sh.trans
    exact le_scaled (by decide) (fun l t hl hh =>
      mono _ hl (Nat.mul_pos (by decide) hl) (by
        simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
          Nat.mul_le_mul_right (t*l) (by decide : 999^2 ≤ 1000^2)) hh)
  · intro q hq
    unfold M
    rw [← NNcut.mul_assoc,mul_rat,Nat.one_mul]
    exact le_scaled _ (fun l t hl hh => (h l t hl hh).2.2 q hq)

end StageZero.OrbitScalar

end


/-! ## Mass -/
section

namespace StageZero.Mass
open Block OrbitGraph Scalar Embed
variable {V : Type} {E : V → V → Prop}

/-- The unnormalized constant vector has squared norm equal to edge volume. -/
theorem volume (F : Frame E) (xs : List V) :
    edgeDot F xs (fun _ => 1) (fun _ => 1) = (sumN xs (degree F) : Int) := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    unfold edgeDot at *
    rw [total_cons,sn_cons,Int.ofNat_add,ih]
    simp only [dot,Int.mul_one,total_const,degree]

/-- Left multiplication by the constant vector gives a conserved quantity
    for the normalized operator. On the integer walk it scales by D. -/
theorem step_mass (F : Frame E) {xs : List V}
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (minimum : ∀ v, 3 ≤ degree F v)
    (x : V × V → Int) :
    edgeDot F xs (step F xs x) (fun _ => 1) =
      edgeDot F xs x (fun _ => 1) * F.D := by
  rw [show (fun _ : V × V => (1 : Int)) = rev (fun _ => 1) from rfl,
    rev_adjoint F nd all]
  unfold edgeDot dot
  simp only [rev,Int.mul_one,← total_mul]
  apply total_congr
  intro v _
  apply total_congr
  intro u hu
  exact congrArg (fun z => x (v,u) * z)
    (constant_eigen F nd all minimum (F.symm ((F.mem _ _).mp hu)))

theorem walk_mass (F : Frame E) {xs : List V}
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (minimum : ∀ v, 3 ≤ degree F v)
    (x : V × V → Int) (i : Nat) :
    edgeDot F xs (orbit F xs x i) (fun _ => 1) =
      edgeDot F xs x (fun _ => 1) * (F.D^i : Nat) := by
  induction i with
  | zero => simp [orbit]
  | succ i ih =>
    rw [orbit,step_mass F nd all minimum,ih,Nat.pow_succ,Int.ofNat_mul,Int.mul_assoc]

/-- Projection to the constant vector. No connectivity assumption. -/
theorem from_mass (F : Frame E) {xs : List V}
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (minimum : ∀ v, 3 ≤ degree F v)
    (x : V × V → Int) (i d : Nat) (hm : edgeDot F xs x (fun _ => 1) = (d : Int)) :
    F.D^(2*i)*(d*d) ≤ OrbitGraph.energy F xs x i * sumN xs (degree F) := by
  have h := edge_cauchy F xs (orbit F xs x i) (fun _ => 1)
  rw [walk_mass F nd all minimum, hm, volume, ← energy_cast] at h
  apply Int.ofNat_le.mp
  rw [Nat.two_mul, Nat.pow_add]
  simpa only [Int.ofNat_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using h

theorem uniform_mass (F : Frame E) {xs : List V}
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (minimum : ∀ v, 3 ≤ degree F v) (v : V) :
    edgeDot F xs (incoming (uniform F minimum v)) (fun _ => 1) = (degree F v : Int) := by
  rw [incoming_dot nd all]
  simp [uniform,degree,total_const]

theorem heavy_at (F : Frame E) {xs : List V}
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (minimum : ∀ v, 3 ≤ degree F v)
    (v : V) (hv : sumN xs (degree F) ≤ degree F v * xs.length) (i : Nat) :
    F.D^(2*i)*degree F v ≤
      OrbitGraph.energy F xs (incoming (uniform F minimum v)) i * xs.length := by
  have h := from_mass F nd all minimum _ i _ (uniform_mass F nd all minimum v)
  have h' := Nat.le_trans h (Nat.mul_le_mul_left _ hv)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < degree F v from Nat.lt_of_lt_of_le (by decide) (minimum v))
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h'

/-- A single test works at all lengths. In normalized units, at least
    the reciprocal graph order survives as squared norm at every iterate. -/
theorem heavy (F : Frame E) {xs : List V}
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (minimum : ∀ v, 3 ≤ degree F v) :
    ∃ s : Test F, ∀ i, F.D^(2*i)*StageZero.energy (F.nbr s.v) s.u ≤
      OrbitGraph.energy F xs (incoming s) i * xs.length := by
  obtain ⟨v,_,hv⟩ := some_heavy xs hn (degree F)
  refine ⟨uniform F minimum v, fun i => ?_⟩
  simpa only [uniform,StageZero.energy,Nat.one_mul,sn_const,Nat.mul_one,degree]
    using heavy_at F nd all minimum v hv i

end StageZero.Mass

end


/-! ## LogOrder -/
section

/-!
Natural logarithm at a positive integer via the lower Darboux integral
of 1/x on [1,n].  Only rational partitions and bounds are needed. The
partition has common positive denominator D, and L is an independent
positive denominator for the lower contributions. Both vary freely.

For endpoints a/D, b/D with a ≤ b, the exact contribution is
  (b/D - a/D) / (b/D) = (b-a)/b.
The empty partition is permitted for n = 1. Repetitions contribute zero.
-/
namespace StageZero.LogOrder
open NNcut

variable {n C j L a b c d m : Nat}

/-- All rational lower bounds on a right-endpoint sum. The common
denominator D of the partition cancels out of each term. -/
inductive LowerSum (L : Nat) : Nat → Nat → Nat → Prop
  | nil (a : Nat) : LowerSum L a a 0
  | cons {a b c t s : Nat} (ab : a ≤ b) (lo : t*b ≤ (b-a)*L)
      (tail : LowerSum L b c s) : LowerSum L a c (t+s)

/-- The right-endpoint sum with every contribution taken exactly. -/
inductive ExactSum (L : Nat) : Nat → Nat → Nat → Prop
  | nil (a : Nat) : ExactSum L a a 0
  | cons {a b c t s : Nat} (ab : a ≤ b) (eq : t*b = (b-a)*L)
      (tail : ExactSum L b c s) : ExactSum L a c (t+s)

theorem ExactSum.lower (h : ExactSum L a b m) : LowerSum L a b m := by
  induction h with
  | nil => exact .nil _
  | cons ab eq _ ih => exact .cons ab (Nat.le_of_eq eq) ih

theorem ExactSum.scale (h : ExactSum L a b m) (k : Nat) :
    ExactSum (L*k) a b (m*k) := by
  induction h with
  | nil => rw [Nat.zero_mul]; exact .nil _
  | cons ab eq _ ih =>
    rw [Nat.add_mul]
    exact .cons ab (by rw [Nat.mul_right_comm,eq,Nat.mul_assoc]) ih

/-- Exact evaluation at a finer denominator dominates any given lower
certificate. This also constructs the common denominator for the sum. -/
theorem LowerSum.exact (h : LowerSum L a b m) (ha : 0 < a) :
    ∃ k s, 0 < k ∧ m*k ≤ s ∧ ExactSum (L*k) a b s := by
  induction h with
  | nil => exact ⟨1,0,by decide,by simp,.nil _⟩
  | @cons a b c t s ab lo _ ih =>
    have hb := Nat.lt_of_lt_of_le ha ab
    obtain ⟨k,u,hk,hu,he⟩ := ih hb
    refine ⟨k*b,(b-a)*(L*k)+u*b,Nat.mul_pos hk hb,?_,?_⟩
    · rw [Nat.add_mul]
      apply Nat.add_le_add
      · simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
          Nat.mul_le_mul_right k lo
      · rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right b hu
    · rw [← Nat.mul_assoc]
      exact .cons ab (by rw [Nat.mul_assoc]) (he.scale b)

/-- For n ≥ 1 this is the integral definition of C log n ≤ j. -/
def LogLE (n C j : Nat) : Prop :=
  ∀ D L m, 0 < D → 0 < L → LowerSum L D (n*D) m → C*m ≤ j*L

theorem exact_iff : LogLE n C j ↔
    ∀ D L m, 0 < D → 0 < L → ExactSum L D (n*D) m → C*m ≤ j*L := by
  constructor
  · exact fun h D L m hd hl s => h D L m hd hl s.lower
  intro h D L m hd hl s
  obtain ⟨k,u,hk,hu,he⟩ := s.exact hd
  apply Nat.le_of_mul_le_mul_right _ hk
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hu) (h D _ _ hd (Nat.mul_pos hl hk) he)

theorem LowerSum.scale_points (h : LowerSum L a b m) (k : Nat) :
    LowerSum L (a*k) (b*k) m := by
  induction h with
  | nil => exact .nil _
  | cons ab lo _ ih =>
    apply LowerSum.cons (Nat.mul_le_mul_right k ab) _ ih
    rw [← Nat.sub_mul]
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_right k lo

theorem LowerSum.extend (h : LowerSum L a b m) (le : b ≤ c) : LowerSum L a c m := by
  induction h with
  | nil => exact .cons (t := 0) le (by simp) (.nil c)
  | cons ab lo _ ih => exact .cons ab lo (ih le)

/-- Partition points a^m, d a^(m-1), ..., d^m have constant
right-endpoint contribution (d-a)/d. -/
theorem geometric (ha : a ≤ d) (m : Nat) :
    LowerSum d (a^m) (d^m) (m*(d-a)) := by
  induction m with
  | zero => simp only [Nat.pow_zero,Nat.zero_mul]; exact .nil _
  | succ m ih =>
    rw [Nat.pow_succ,Nat.pow_succ,Nat.succ_mul,Nat.add_comm]
    apply LowerSum.cons (Nat.mul_le_mul_left (a^m) ha) _ (ih.scale_points d)
    rw [← Nat.mul_sub]
    exact Nat.le_of_eq (by ac_rfl)

theorem order_test (h : LogLE n C j) : Fixed.OrderTest n C j := by
  intro m a d hd ha span
  have pa : 0 < a^m := by
    apply Nat.lt_of_not_ge
    intro hz
    have z : a^m = 0 := by omega
    rw [z,Nat.mul_zero] at span
    exact Nat.not_lt_of_ge span (Nat.pow_pos hd)
  rw [Nat.mul_assoc]
  exact h _ _ _ pa hd ((geometric ha m).extend span)

theorem order_main (hj : 0 < j) (h : LogLE n 1905 j) :
    n*999460^j ≤ 1000000^j := Fixed.order_main hj (order_test h)

theorem order_deficit (hj : 0 < j) (h : LogLE n 16100 j) :
    n*999460^j ≤ 999537^j := Fixed.order_deficit hj (order_test h)


/-! ## Upper sums and identification of the integral -/

/-- Left-endpoint sums, with exact rational contributions. -/
inductive UpperSum (L : Nat) : Nat → Nat → Nat → Prop
  | nil (a : Nat) : UpperSum L a a 0
  | cons {a b c t s : Nat} (ab : a ≤ b) (eq : t*a = (b-a)*L)
      (tail : UpperSum L b c s) : UpperSum L a c (t+s)

theorem UpperSum.scale (h : UpperSum L a b m) (k : Nat) :
    UpperSum (L*k) a b (m*k) := by
  induction h with
  | nil => rw [Nat.zero_mul]; exact .nil _
  | cons ab eq _ ih =>
    rw [Nat.add_mul]
    exact .cons ab (by rw [Nat.mul_right_comm,eq,Nat.mul_assoc]) ih

theorem LowerSum.scale (h : LowerSum L a b m) (k : Nat) :
    LowerSum (L*k) a b (m*k) := by
  induction h with
  | nil => rw [Nat.zero_mul]; exact .nil _
  | cons ab lo _ ih =>
    rw [Nat.add_mul]
    exact .cons ab (by rw [Nat.mul_right_comm,← Nat.mul_assoc]; exact Nat.mul_le_mul_right k lo) ih

theorem LowerSum.le (h : LowerSum L a b m) : a ≤ b := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons ab _ _ ih => exact Nat.le_trans ab ih

theorem LowerSum.rectangle (h : LowerSum L a b m) : m*a ≤ (b-a)*L := by
  induction h with
  | nil => simp
  | @cons a b c t s ab lo tail ih =>
    have bc := tail.le
    rw [Nat.add_mul,show c-a=b-a+(c-b) by omega,Nat.add_mul]
    exact Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_left _ ab) lo)
      (Nat.le_trans (Nat.mul_le_mul_left _ ab) ih)

/-- Split at an arbitrary point. If it lies inside an interval, use
the old right endpoint as a lower estimate for both pieces. -/
theorem LowerSum.split (h : LowerSum L a b m) (ha : 0 < a) (ac : a ≤ c) (cb : c ≤ b) :
    ∃ k u v, 0 < k ∧ m*k ≤ u+v ∧ LowerSum (L*k) a c u ∧ LowerSum (L*k) c b v := by
  induction h with
  | @nil a =>
    have e : c = a := by omega
    subst c
    exact ⟨1,0,0,by decide,by simp,.nil _,.nil _⟩
  | @cons a b d t s ab lo tail ih =>
    have hb := Nat.lt_of_lt_of_le ha ab
    by_cases bc : b ≤ c
    · obtain ⟨k,u,v,hk,le,hu,hv⟩ := ih hb bc cb
      refine ⟨k,t*k+u,v,hk,?_,.cons ab ?_ hu,hv⟩
      · rw [Nat.add_mul,Nat.add_assoc]
        exact Nat.add_le_add_left le _
      · simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_right k lo
    · have ca : c ≤ b := by omega
      refine ⟨b,(c-a)*L,(b-c)*L+s*b,hb,?_,?_,.cons ca ?_ (tail.scale b)⟩
      · rw [Nat.add_mul,← Nat.add_assoc,← Nat.add_mul (c-a),show c-a+(b-c)=b-a by omega]
        exact Nat.add_le_add_right lo _
      · have l : (c-a)*L*c ≤ (c-a)*(L*b) := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_left _ ca
        exact .cons ac l (.nil _)
      · rw [Nat.mul_assoc]; exact Nat.le_refl _

theorem UpperSum.le (h : UpperSum L a b m) : a ≤ b := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons ab _ _ ih => exact Nat.le_trans ab ih

variable {K u : Nat}

/-- Any right sum lies below any left sum, including when calculated
on unrelated partitions of the same interval. -/
theorem UpperSum.controls (h : UpperSum K a b u) (ha : 0 < a)
    (s : LowerSum L a b m) : m*K ≤ u*L := by
  induction h generalizing L m with
  | nil =>
    have r := s.rectangle
    rw [Nat.sub_self,Nat.zero_mul] at r
    have z := Nat.le_of_mul_le_mul_right (b := 0) (by simpa using r) ha
    simp [Nat.eq_zero_of_le_zero z]
  | @cons a b c t v ab eq tail ih =>
    have bc := tail.le
    obtain ⟨k,x,y,hk,le,hx,hy⟩ := s.split ha ab bc
    apply Nat.le_of_mul_le_mul_right _ hk
    calc
      _ = m*k*K := by ac_rfl
      _ ≤ (x+y)*K := Nat.mul_le_mul_right K le
      _ ≤ (t+v)*(L*k) := by
        rw [Nat.add_mul,Nat.add_mul]
        apply Nat.add_le_add _ (ih (Nat.lt_of_lt_of_le ha ab) hy)
        apply Nat.le_of_mul_le_mul_right _ ha
        calc
          _ = x*a*K := by ac_rfl
          _ ≤ (b-a)*(L*k)*K := Nat.mul_le_mul_right _ hx.rectangle
          _ = (b-a)*K*(L*k) := by ac_rfl
          _ = _ := by rw [← eq]; ac_rfl
      _ = _ := by ac_rfl

theorem UpperSum.scale_points (h : UpperSum L a b m) (k : Nat) :
    UpperSum L (a*k) (b*k) m := by
  induction h with
  | nil => exact .nil _
  | cons ab eq _ ih =>
    apply UpperSum.cons (Nat.mul_le_mul_right k ab) _ ih
    rw [← Nat.sub_mul]
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
      congrArg (fun z => z*k) eq

theorem UpperSum.dominates {D H : Nat} (h : UpperSum K H (n*H) u) (hh : 0 < H)
    (s : LowerSum L D (n*D) m) (hd : 0 < D) : m*K ≤ u*L := by
  have s' := s.scale_points H
  rw [Nat.mul_comm D H,Nat.mul_right_comm n D H] at s'
  exact (h.scale_points D).controls (Nat.mul_pos hh hd) s'

/-- The supremum of all rational right-endpoint sums, with the standard
nonnegative extension by zero at n = 0. -/
def log (n : Nat) : NNcut where
  upper := LogLE n
  exists_one := by
    refine ⟨n,?_⟩
    intro D L m hd _ s
    rw [Nat.one_mul]
    apply Nat.le_of_mul_le_mul_right _ hd
    apply Nat.le_trans s.rectangle
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.le_of_eq (by ac_rfl))
  mono := by
    intro l r k t hl hk le h D L m hd hL s
    rw [Nat.mul_comm k]
    apply (rat m L hL).mono hl hk le
    change m*l ≤ r*L
    rw [Nat.mul_comm m]
    exact h _ _ _ hd hL s
  closed := by
    intro l r hl h D L m hd hL s
    rw [Nat.mul_comm l]
    apply (rat m L hL).closed hl
    intro k hk
    change m*(k*l) ≤ (k*r+1)*L
    rw [Nat.mul_comm m]
    exact h _ hk _ _ _ hd hL s

theorem log_iff : (log n).upper C j ↔ LogLE n C j := Iff.rfl

theorem log_lower {D : Nat} (s : ExactSum L D (n*D) m) (hd : 0 < D) (hl : 0 < L) :
    (rat m L hl).Le (log n) := by
  intro l r _ h
  change m*l ≤ r*L
  rw [Nat.mul_comm m]
  exact h D L m hd hl s.lower

theorem log_upper {D : Nat} (s : UpperSum L D (n*D) m) (hd : 0 < D) :
    (log n).upper L m := by
  intro H K u hh _ t
  rw [Nat.mul_comm L]
  exact s.dominates hd t hh

/-- Uniform integer mesh. The left sum minus the right sum telescopes
to 1/a − 1/(a+k), represented by p/L − q/L. -/
theorem uniform (a k : Nat) (ha : 0 < a) :
    ∃ L u v p q, 0 < L ∧ p*a = L ∧ q*(a+k) = L ∧ v+q = u+p ∧
      ExactSum L a (a+k) u ∧ UpperSum L a (a+k) v := by
  induction k generalizing a with
  | zero =>
    exact ⟨a,0,0,1,1,ha,Nat.one_mul a,Nat.one_mul a,rfl,.nil _,.nil _⟩
  | succ k ih =>
    obtain ⟨L,u,v,p,q,hl,hp,hq,tel,lo,hi⟩ := ih (a+1) (Nat.succ_pos _)
    rw [show a+k.succ = a+1+k by omega]
    refine ⟨L*a,p*a+u*a,L+v*a,L,q*a,Nat.mul_pos hl ha,rfl,?_,?_,?_,?_⟩
    · rw [Nat.mul_right_comm,hq]
    · have t := congrArg (fun z => z*a) tel
      simp only [Nat.add_mul] at t
      omega
    · apply ExactSum.cons (Nat.le_succ _) _ (lo.scale a)
      rw [Nat.succ_eq_add_one,Nat.add_sub_cancel_left,Nat.one_mul,Nat.mul_right_comm,hp]
    · apply UpperSum.cons (Nat.le_succ _) _ (hi.scale a)
      rw [Nat.succ_eq_add_one,Nat.add_sub_cancel_left,Nat.one_mul]

/-- For partition mesh 1/D on [1,n] there are exact rational lower
and upper sums enclosing log n with difference at most 1/D. -/
theorem squeeze (hn : 0 < n) (D : Nat) (hd : 0 < D) :
    ∃ L u v, 0 < L ∧ ExactSum L D (n*D) u ∧ UpperSum L D (n*D) v ∧ v*D ≤ u*D+L := by
  have h : D ≤ n*D := Nat.le_mul_of_pos_left _ hn
  have e := uniform D (n*D-D) hd
  rw [Nat.add_sub_of_le h] at e
  obtain ⟨L,u,v,p,q,hl,hp,_,tel,lo,hi⟩ := e
  refine ⟨L,u,v,hl,lo,hi,?_⟩
  rw [← hp,← Nat.add_mul,← tel]
  exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)


/-- The lower integral equals the upper integral. In cut order the
supremum of the right sums is the infimum of the left sums. -/
theorem le_log_iff_upper (hn : 0 < n) (X : NNcut) :
    X.Le (log n) ↔ ∀ D L m, 0 < D → 0 < L → UpperSum L D (n*D) m → X.upper L m := by
  constructor
  · exact fun h _ _ _ hd hl s => h hl (log_upper s hd)
  intro h l r hl hr
  apply X.closed hl
  intro k hk
  obtain ⟨L,u,v,hL,lo,hi,le⟩ := squeeze hn _ (Nat.mul_pos hk hl)
  have small : u*l ≤ r*L := log_lower lo (Nat.mul_pos hk hl) hL hl hr
  apply X.mono hL (Nat.mul_pos hk hl) _ (h _ _ _ (Nat.mul_pos hk hl) hL hi)
  apply Nat.le_trans le
  rw [Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add_right (by
    simpa only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using Nat.mul_le_mul_left k small) _

/-- Endpoint case n = 1 checks the degenerate interval. -/
theorem one (C j : Nat) : LogLE 1 C j := by
  intro D L m hd _ s
  rw [Nat.one_mul] at s
  have h := s.rectangle
  rw [Nat.sub_self,Nat.zero_mul] at h
  have z := Nat.le_of_mul_le_mul_right (b := 0) (by simpa using h) hd
  simp [Nat.eq_zero_of_le_zero z]

/-- Negative control. One right rectangle already excludes log 2 ≤ 0. -/
theorem not_two_zero : ¬LogLE 2 1 0 := by
  intro h
  have s : LowerSum 2 1 (2*1) 1 := .cons (t := 1) (b := 2) (by decide) (by decide) (.nil _)
  have := h 1 2 1 (by decide) (by decide) s
  omega

end StageZero.LogOrder

end


/-! ## FiniteEnd -/
section

namespace StageZero.Finite
open Scalar Embed NNcut
set_option exponentiation.threshold 70000
set_option maxHeartbeats 2000000
variable {V : Type} {E : V → V → Prop} {F : Frame E} {xs : List V} {T r Z N L R k : Nat}

theorem bound_iff (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (s : Test F)
    (h : 0 < N) : (quotient xs (2*N) s).upper L R ↔
    ReturnBound (point xs N s) N (size N s) L R := by
  have e := point_iff nd all s (N := N) (L := L) (R := R) (i := N-1) (by omega)
  rwa [show 2*(N-1)+2 = 2*N by omega,show N-1+1=N by omega] at e

theorem graph_end (plan : Plan T r Z) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (g : High E (2*T)) (hn : 2*T < N) (hk : 8*slots (2*T) (2*N-(2*T+1)) ≤ Z)
    (mass : ∃ s : Test F, Large r N (size N s) (point xs N s N)) : Cycle E (2*N) := by
  have ht := plan.two
  obtain ⟨s,hs⟩ := mass
  apply cycle_of_failure F xs nd all g (by omega) (by omega)
  intro recurrence
  apply OrbitScalar.any_contradiction _ ht hn plan.budget hk recurrence
  intro L R hl h
  have u (t : Test F) := (bound_iff nd all t (by omega : 0 < N)).mp
    ((quotient_test F nd all).mp h t)
  have c (t : Test F) := curve nd all t ht g hn
  have z := tight plan (c s) hn (u s) hs
  have large := hs.stretch z (size_pos N s)
  have ep (t : Test F) := endpoint plan (c t) hn hl (u t) large

  refine ⟨?_,?_,?_⟩
  · have p := Nat.lt_of_lt_of_le (Nat.mul_pos ((c s).tilt.1 N (Nat.le_refl _))
      (Nat.mul_pos (by decide) hl)) z
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,Nat.mul_zero] at p
    exact Nat.lt_irrefl _ p
  · rw [show 2*N-2 = 2*(N-2)+2 by omega]
    apply (quotient_test F nd all).mpr
    intro t
    have w := previous (c t) (by omega) (ep t)
    apply (point_iff nd all t (N := N) (by omega)).mpr
    rw [show N-2+1=N-1 by omega,show N-2=N-1-1 by omega]
    exact w
  · intro q hq
    obtain ⟨a,b⟩ := len_mem.mp hq
    rw [Nat.mul_assoc Z]
    have d := Nat.mul_pos plan.budget (Nat.mul_pos (by decide : 0 < 2) hl)
    apply OrbitScalar.pair_upper F nd all d
    intro t v
    apply (mul_mono (quotient_le nd all t (N := N) (by omega) (by omega))
      (quotient_le nd all v (N := N) (by omega) (by omega))) d
    rw [mul_rat]
    have e := pair plan (c t) (c v) hn (Nat.mul_pos (by decide) hl) (ep t) (ep v) large
      (i := (2*N-q)/2) (j := q/2) (by omega) (by omega) (by omega)
    exact e

theorem lift_mass (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (s : Test F)
    {a n : Nat} (ha : r ≤ a) (hn : 0 < n) (hN : 0 < N)
    (ord : n*r^(2*N-1) ≤ a^(2*N-1))
    (h : (F.D*a)^(2*N)*StageZero.energy (F.nbr s.v) s.u ≤
      OrbitGraph.energy F xs (incoming s) N * n * 1000000^(2*N)) :
    Large r N (size N s) (point xs N s N) := by
  have u := Nat.mul_le_mul ord ha
  rw [Nat.mul_assoc,← Nat.pow_succ,← Nat.pow_succ,show (2*N-1).succ=2*N by omega] at u
  have l : 2^N * OrbitGraph.energy F xs (incoming s) N ≤ point xs N s N := by
    rw [point, Nat.sub_self,Nat.pow_zero,Nat.mul_one]
    apply Int.ofNat_le.mp
    rw [Int.ofNat_mul,Int.natCast_pow,Int.toNat_of_nonneg (OrbitGraph.C_nonneg F nd all _ _)]
    exact OrbitGraph.mass_le_C F nd all _ _
  rw [Nat.mul_pow] at h
  unfold Large size
  rw [Nat.mul_pow,← Nat.pow_mul]
  apply Nat.le_of_mul_le_mul_right _ hn
  let e := StageZero.energy (F.nbr s.v) s.u
  calc
    _ = 2^N * ((F.D^(2*N) * (n*r^(2*N))) * e) := by unfold e; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right e (Nat.mul_le_mul_left _ u))
    _ ≤ _ := Nat.mul_le_mul_left _ h
    _ = 2^N * OrbitGraph.energy F xs (incoming s) N * (1000000^(2*N)*n) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ l
    _ ≤ _ := by rw [← Nat.mul_assoc, Nat.mul_assoc 4, Nat.mul_assoc 4]; omega

theorem main_power (plan : Plan T r Z) (F : Frame E) (xs : List V) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (hn : 0 < xs.length) (minimum : ∀ v, 3 ≤ degree F v) (g : High E (2*T))
    (hk : 2*(2*T) < k) (upper : 8*slots (2*T) (k-(2*T+1)) ≤ Z) (even : k%2=0)
    (order : xs.length*r^(k-1) ≤ 1000000^(k-1)) : Cycle E k := by
  obtain ⟨N,rfl⟩ : ∃ N, k=2*N := ⟨k/2,by omega⟩
  obtain ⟨s,h⟩ := Mass.heavy F nd all hn minimum
  apply graph_end plan nd all g (by omega) upper (F := F)
  refine ⟨s,lift_mass nd all s plan.top hn (by omega) order ?_⟩
  rw [Nat.mul_pow,Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (h N)


end StageZero.Finite

end


/-! ## Prune -/
section

/-!
# Pruning an induced subgraph

We count neighbours on the current list at every step. Removing a vertex of
current degree at most one lowers total deficit by at least one. The retained
list therefore has length at least the original length minus the original
total deficit. Frame weights are rebuilt on the retained subtype.
-/

namespace StageZero.Prune
variable {V : Type} {E : V → V → Prop}

private noncomputable def edge (E : V → V → Prop) (x y : V) : Nat := by
  classical
  exact if E x y then 1 else 0

/-- Number of neighbours of x on the retained list. -/
noncomputable def localDegree (E : V → V → Prop) (xs : List V) (x : V) :=
  sumN xs (edge E x)

noncomputable def deficit (E : V → V → Prop) (xs : List V) :=
  sumN xs (fun x => 3 - localDegree E xs x)

private theorem sum_perm {xs ys : List V} (p : xs.Perm ys) (f : V → Nat) :
    sumN xs f = sumN ys f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [sn_cons, ih]
  | swap => simp only [sn_cons]; omega
  | trans _ _ ih ih' => exact ih.trans ih'

private theorem transfer {xs ys : List V} (nd : xs.Nodup) (f g : V → Nat)
    (h : ∀ x, x ∈ xs → f x ≠ 0 → x ∈ ys ∧ f x ≤ g x) : sumN xs f ≤ sumN ys g := by
  have q := charge nd ys (fun _ => [()]) f (fun y _ => g y) id (fun _ => ())
    (fun x hx hf => ⟨(h x hx hf).1, by simp, (h x hx hf).2⟩)
    (fun _ _ _ _ e _ => e)
  simpa only [sn_cons,sn_nil,Nat.add_zero] using q

theorem degree_eq (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ x, x ∈ xs) (x : V) : degree F x = localDegree E xs x := by
  unfold degree localDegree
  conv => lhs; rw [← Nat.mul_one (F.nbr x).length, ← sn_const]
  apply Nat.le_antisymm
  · apply transfer (F.nd x)
    intro y hy _
    exact ⟨all _, by simp [edge,(F.mem x y).mp hy]⟩
  · apply transfer nd
    intro y _ h
    have he : E x y := Classical.byContradiction (fun hn => h (by simp [edge,hn]))
    exact ⟨(F.mem x y).mpr he, by simp [edge,he]⟩

private theorem perm_deficit {xs ys : List V} (p : xs.Perm ys) :
    deficit E xs = deficit E ys := by
  unfold deficit localDegree
  rw [sum_perm p]
  apply sn_congr
  intro x _
  rw [sum_perm p (edge E x)]

private theorem peel {x : V} {ys : List V} (F : Frame E)
    (low : localDegree E (x::ys) x ≤ 1) :
    deficit E ys + 1 ≤ deficit E (x::ys) := by
  have hd : localDegree E ys x ≤ 1 := by
    unfold localDegree at *
    rw [sn_cons] at low
    omega
  have q : deficit E ys ≤
      sumN ys (fun v => 3 - localDegree E (x::ys) v) + localDegree E ys x := by
    unfold deficit localDegree
    rw [← sn_add]
    apply sn_le
    intro v _
    rw [sn_cons]
    have eq : edge E v x = edge E x v := by
      by_cases h : E v x
      · simp [edge,h,F.symm h]
      · have hn : ¬ E x v := fun e => h (F.symm e)
        simp [edge,h,hn]
    omega
  change _ ≤ sumN (x::ys) (fun v => 3 - localDegree E (x::ys) v)
  rw [sn_cons]
  omega


/-- The number removed is at most the drop in deficit. No girth or size
condition is needed for this estimate. -/
theorem retained (F : Frame E) (xs : List V) :
    ∃ ys : List V, ys.Sublist xs ∧ deficit E ys + xs.length ≤ deficit E xs + ys.length ∧
      ∀ x, x ∈ ys → 2 ≤ localDegree E ys x := by
  classical
  suffices go : ∀ n : Nat, ∀ zs : List V, zs.length = n →
      ∃ ys : List V, ys.Sublist zs ∧ deficit E ys + zs.length ≤ deficit E zs + ys.length ∧
        ∀ x, x ∈ ys → 2 ≤ localDegree E ys x from go _ xs rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro zs hz
    by_cases h : ∃ x, x ∈ zs ∧ localDegree E zs x ≤ 1
    · obtain ⟨x,hx,hd⟩ := h
      let ts := zs.erase x
      have p : zs.Perm (x::ts) := List.perm_cons_erase hx
      have hl := p.length_eq
      rw [List.length_cons] at hl
      have drop : deficit E ts + 1 ≤ deficit E zs := by
        rw [perm_deficit p]
        apply peel F
        unfold localDegree at *
        rwa [← sum_perm p]
      obtain ⟨ys,sub,budget,minDeg⟩ := ih ts.length (by omega) ts rfl
      exact ⟨ys,sub.trans List.erase_sublist,by omega,minDeg⟩
    · exact ⟨zs,List.Sublist.refl _,Nat.le_refl _,fun x hx =>
        Nat.le_of_not_lt (fun hd => h ⟨x,hx,by omega⟩)⟩

private theorem attached_nodup {xs : List V} (nd : xs.Nodup) : xs.attach.Nodup := by
  apply List.Pairwise.of_map (S := (· ≠ ·)) Subtype.val (fun _ _ h e => h (congrArg _ e))
  rw [List.attach_map_subtype_val]
  exact nd

private theorem attached_degree (xs : List V)
    (B : Frame (fun x y : {v // v ∈ xs} => E x.val y.val))
    (nd : xs.Nodup) (w : {v // v ∈ xs}) :
    degree B w = localDegree E xs w.val := by
  rw [degree_eq B (attached_nodup nd) (List.mem_attach xs)]
  change sumN xs.attach (fun v => edge E w.val v.val) = sumN xs (edge E w.val)
  unfold sumN
  rw [List.attach_map_val]

theorem lift_cycle {W : Type} {G : W → W → Prop} (f : W → V)
    (inj : ∀ {a b}, f a = f b → a = b) (sub : ∀ {a b}, G a b → E (f a) (f b))
    (k : Nat) (cy : Cycle G k) : Cycle E k := by
  obtain ⟨hk,x,walk,closed,distinct⟩ := cy
  exact ⟨hk,fun i => f (x i),fun i hi => sub (walk i hi),congrArg f closed,
    fun i j ij jk eq => distinct i j ij jk (inj eq)⟩


/-- Pruning at any deficit fraction 1/c strictly less than one. We retain
at least n minus the original total deficit, preserve girth, and lift all
simple cycle lengths along the subtype inclusion. -/
theorem prune_at (F : Frame E) (xs : List V) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (hn : 0 < xs.length) {t c : Nat} (g : High E t) (hc : 1 < c)
    (h : c * sumN xs (fun v => 3 - degree F v) ≤ xs.length) :
    ∃ (W : Type) (G : W → W → Prop) (B : Frame G) (ys : List W),
      ys.Nodup ∧ (∀ w, w ∈ ys) ∧ 0 < ys.length ∧ ys.length ≤ xs.length ∧
      xs.length ≤ ys.length + sumN xs (fun v => 3 - degree F v) ∧
      (∀ w, 2 ≤ degree B w) ∧ (c * sumN ys (fun w => 3 - degree B w) ≤ ys.length) ∧
      High G t ∧ ∀ k, Cycle G k → Cycle E k := by
  have orig : sumN xs (fun v => 3 - degree F v) = deficit E xs := by
    apply sn_congr
    intro x _
    rw [degree_eq F nd all]
  rw [orig] at h ⊢
  obtain ⟨zs,sub,budget,minDeg⟩ := retained F xs
  have len := sub.length_le
  have ndz := nd.sublist sub
  have pos : 0 < zs.length := by
    have lo := Nat.le_trans (Nat.mul_le_mul_right _ (show 2 ≤ c from hc)) h
    omega
  have kept : c * deficit E zs ≤ zs.length := by
    have cost : deficit E zs + (xs.length - zs.length) ≤ deficit E xs := by omega
    have q := Nat.le_trans (Nat.mul_le_mul_left c cost) h
    rw [Nat.mul_add] at q
    have lower := Nat.le_mul_of_pos_left (xs.length-zs.length) (show 0 < c by omega)
    omega
  let W := {v // v ∈ zs}
  let G : W → W → Prop := fun x y => E x.val y.val
  let ys : List W := zs.attach
  have full : ∀ w, w ∈ ys := List.mem_attach zs
  let B : Frame G := Frame.ofList ys full (fun {_ _} h => F.symm h) (fun v => F.ir v.val)
  have transferCycle : ∀ k, Cycle G k → Cycle E k :=
    lift_cycle (fun x : W => x.val) (fun h => Subtype.ext h) (fun h => h)
  have lenY : ys.length = zs.length := List.length_attach
  have eq : sumN ys (fun w => 3 - degree B w) = deficit E zs := by
    calc
      _ = sumN ys (fun w => 3 - localDegree E zs w.val) := by
        apply sn_congr
        intro w _
        rw [attached_degree zs B ndz]
      _ = _ := by
        unfold deficit sumN ys
        rw [List.attach_map_val (f := fun v => 3 - localDegree E zs v)]
  refine ⟨W,G,B,ys,attached_nodup ndz,full,by omega,by omega,by omega,?_,?_,?_,transferCycle⟩
  · intro w
    rw [attached_degree zs B ndz]
    exact minDeg w.val w.property
  · rwa [eq,lenY]
  · exact fun k hk cy => g k hk (transferCycle k cy)

theorem prune (F : Frame E) (xs : List V) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (hn : 0 < xs.length) (g : High E 65536)
    (h : 1000*sumN xs (fun v => 3-degree F v) ≤ xs.length) :
    ∃ (W : Type) (G : W → W → Prop) (B : Frame G) (ys : List W),
      ys.Nodup ∧ (∀ w, w ∈ ys) ∧ 0 < ys.length ∧ ys.length ≤ xs.length ∧
      (∀ w, 2 ≤ degree B w) ∧ (1000*sumN ys (fun w => 3-degree B w) ≤ ys.length) ∧
      High G 65536 ∧ ∀ k, Cycle G k → Cycle E k := by
  obtain ⟨W,G,B,ys,ndy,full,pos,len,_,minimum,budget,high,up⟩ :=
    prune_at F xs nd all hn g (c := 1000) (by decide) h
  exact ⟨W,G,B,ys,ndy,full,pos,len,minimum,budget,high,up⟩

end StageZero.Prune

end


/-! ## Rounding -/
section

/-! Exact loss bound from a linear lower estimate on dyadic survival. -/
namespace StageZero.Deficit

set_option maxHeartbeats 2000000
set_option exponentiation.threshold 70000

private theorem between {x : Nat → Nat} {N : Nat}
    (pos : ∀ i, i ≤ N → 0 < x i)
    (concave : ∀ i, i+2 ≤ N → x i*x (i+2) ≤ x (i+1)*x (i+1))
    (ends : x 0 ≤ x N) {i : Nat} (hi : i ≤ N) : x 0 ≤ x i := by
  have drop (j : Nat) (hj : j < N) (hj0 : x j < x 0) : x (j+1) < x j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have d : x (j+1) < x j := by
        by_cases h : x j < x 0
        · exact ih (by omega) h
        · omega
      have q := Nat.mul_lt_mul_of_pos_right d (pos (j+1) (by omega))
      have f := concave j (by omega)
      apply Nat.lt_of_not_ge
      intro bad
      have u := Nat.mul_le_mul_left (x j) bad
      exact Nat.not_le_of_gt q (Nat.le_trans u f)
  apply Nat.le_of_not_lt
  intro bad
  have h (m : Nat) (hm : i+m ≤ N) : x (i+m) < x 0 := by
    induction m with
    | zero => exact bad
    | succ m ih =>
      have p := ih (by omega)
      exact Nat.lt_trans (drop (i+m) (by omega) p) p
  have e := h (N-i) (by omega)
  rw [show i+(N-i)=N by omega] at e
  exact Nat.not_le_of_gt e ends

private theorem chord {n r : Nat} (hn : 0 < n) (hr : r ≤ n) :
    (2*n)^n ≤ (2*n-r)^n * 2^r := by
  let x (i : Nat) := (2*n-i)^n * 2^i
  have pos (i : Nat) (hi : i ≤ n) : 0 < x i :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by decide))
  have ends : x 0 ≤ x n := by
    unfold x
    rw [Nat.sub_zero, Nat.pow_zero, Nat.mul_one, show 2*n-n=n by omega,
      Nat.mul_pow, Nat.mul_comm (2^n)]
    exact Nat.le_refl _
  have concave (i : Nat) (hi : i+2 ≤ n) : x i*x (i+2) ≤ x (i+1)*x (i+1) := by
    let k := 2*n-(i+2)
    have h : (k+2)*k ≤ (k+1)*(k+1) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.two_mul]
      omega
    have b : (2*n-i)*(2*n-(i+2)) ≤ (2*n-(i+1))*(2*n-(i+1)) := by
      rw [show 2*n-i=k+2 by unfold k; omega, show 2*n-(i+1)=k+1 by unfold k; omega]
      exact h
    have p := Nat.pow_le_pow_left b n
    rw [Nat.mul_pow, Nat.mul_pow] at p
    have e : 2^i * 2^(i+2) = 2^(i+1) * 2^(i+1) := by
      rw [← Nat.pow_add, ← Nat.pow_add, show i+(i+2)=i+1+(i+1) by omega]
    unfold x
    calc
      _ = ((2*n-i)^n*(2*n-(i+2))^n)*(2^i*2^(i+2)) := by ac_rfl
      _ ≤ ((2*n-(i+1))^n*(2*n-(i+1))^n)*(2^(i+1)*2^(i+1)) :=
        Nat.mul_le_mul p (Nat.le_of_eq e)
      _ = _ := by ac_rfl
  simpa only [x, Nat.sub_zero, Nat.pow_zero, Nat.mul_one] using between pos concave ends hr

private theorem approx {n a b : Nat} (hn : 0 < n) (rate : 4*a^n ≤ b^n) (i : Nat) :
    a^i * 2^(2*i/n) * (2*n) ≤ b^i * (2*n - (2*i%n)) := by
  let q := 2*i/n
  let r := 2*i%n
  have eq : q*n+r=2*i := by
    rw [Nat.mul_comm q]
    exact Nat.div_add_mod _ _
  have ch := chord hn (show r ≤ n from Nat.le_of_lt (Nat.mod_lt _ hn))
  have p := Nat.pow_le_pow_left rate i
  have result :
      (a^i*2^q*(2*n))^n*2^r ≤ (b^i*(2*n-r))^n*2^r := by
    have h : (2^q)^n*2^r=4^i := by
      rw [← Nat.pow_mul, ← Nat.pow_add, eq, Nat.pow_mul]
    have z (u : Nat) : (u^n)^i = (u^i)^n := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm n]
    rw [Nat.mul_pow, Nat.mul_pow (a^i), Nat.mul_pow (b^i)]
    calc
      _ = (((2^q)^n*2^r)*(a^i)^n)*(2*n)^n := by ac_rfl
      _ = (4*a^n)^i*(2*n)^n := by rw [h, Nat.mul_pow 4, z a]
      _ ≤ (b^n)^i*((2*n-r)^n*2^r) := Nat.mul_le_mul p ch
      _ = _ := by rw [z b]; ac_rfl
  apply Nat.le_of_not_lt
  intro fail
  have lt := Nat.pow_lt_pow_left fail (Nat.ne_of_gt hn)
  exact Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos (by decide : 0 < 2))) result

/-- Uniform rounding at every integer step count, including step zero. -/
theorem rounding (i : Nat) :
    999537^i * 2^(2*i/2999) * 5998 ≤ 1000000^i * (5998 - (2*i%2999)) :=
  approx (by decide : 0 < 2999) Fixed.alpha_number i


private theorem roundingTotal {q r i z M B g p : Int}
    (zi : 0 ≤ z) (ii : 0 ≤ i) (small : 2999*B ≤ 2*M) (eq : 2999*q+r = 2*i)
    (u : (q+2)*z*M ≤ 2*p*g + i*B*z) :
    (5998-r)*z*M ≤ 5998*p*g := by
  have h : 2999*(i*B*z) ≤ (2999*q+r)*z*M := by
    rw [eq]
    calc
      _ = i*(2999*B)*z := by ac_rfl
      _ ≤ i*(2*M)*z := Int.mul_le_mul_of_nonneg_right
        (Int.mul_le_mul_of_nonneg_left small ii) zi
      _ = _ := by ac_rfl
  rw [Int.add_mul, Int.add_mul, Int.mul_assoc 2999, Int.mul_assoc 2999] at h
  rw [Int.add_mul, Int.add_mul, Int.mul_assoc 2, Int.mul_assoc 2] at u
  rw [Int.sub_mul, Int.sub_mul, Int.mul_assoc 5998, Int.mul_assoc 5998]
  omega

/-- Mean survival after summing the linear estimates over starting edges. -/
theorem mean {i D M B : Nat} {g : Int}
    (small : 2999*B ≤ 2*M)
    (t : ∀ l : Nat, ((l:Int)+2)*(D : Int)^i * M ≤
      2*(2:Int)^l * g + ((i : Int) * B * (D:Int)^i)) :
    (((D*999537)^i * M : Nat) : Int) ≤ 1000000^i * g := by
  let q := 2*i/2999
  let r := 2*i%2999
  have eq : 2999*(q:Int)+(r:Int) = 2*(i:Int) := by
    have e : 2999*q+r=2*i := Nat.div_add_mod _ _
    omega
  have p := roundingTotal (z := (D:Int)^i) (M := M) (B := B)
    (Int.pow_nonneg (by omega)) (by omega) (by omega) eq (t q)
  have hr : r < 2999 := Nat.mod_lt _ (by decide)
  have l := Int.ofNat_le.mpr (rounding i)
  change ((999537^i * 2^q * 5998 : Nat) : Int) ≤ ((1000000^i * (5998-r) : Nat) : Int) at l
  rw [Int.ofNat_mul, Int.ofNat_mul, Int.ofNat_mul, Int.ofNat_sub (by omega)] at l
  simp only [Int.natCast_pow, Int.cast_ofNat_Int] at l
  rw [Nat.mul_pow, Int.ofNat_mul, Int.ofNat_mul, Int.natCast_pow, Int.natCast_pow, Int.cast_ofNat_Int]
  apply Int.le_of_mul_le_mul_right _
    (Int.mul_pos (Int.pow_pos (m := q) (by decide : (0:Int) < 2)) (by decide : (0:Int) < 5998))
  calc
    _ = (999537^i * (2:Int)^q * 5998) * ((D:Int)^i * M) := by ac_rfl
    _ ≤ (1000000^i * (5998-(r:Int))) * ((D:Int)^i * M) :=
      Int.mul_le_mul_of_nonneg_right l (Int.mul_nonneg (Int.pow_nonneg (by omega)) (by omega))
    _ = 1000000^i * ((5998-(r:Int))*(D:Int)^i*M) := by ac_rfl
    _ ≤ 1000000^i * (5998*(2:Int)^q*g) :=
      Int.mul_le_mul_of_nonneg_left p (Int.pow_nonneg (by decide))
    _ = _ := by ac_rfl

end StageZero.Deficit

end


/-! ## Deficit -/
section

/-!
The ordinary nonbacktracking transition is doubly stochastic on a core
of minimum degree two. Multiplying its row at a degree-two transition
by one half gives the clamped operator. Everything below is integral,
with a factor D per transition. The cost counts expected visits to
degree two, scaled in the same way.
-/
namespace StageZero.Deficit
open Block OrbitGraph Embed Scalar
variable {V : Type} {E : V → V → Prop}
noncomputable section

def bad (F : Frame E) (v : V) := 3 - degree F v

theorem factor (F : Frame E) (minimum : ∀ v, 2 ≤ degree F v) (v : V) :
    (1 + (bad F v : Int)) * F.w v * ((degree F v : Int) - 1) = (F.D : Int) := by
  have m := minimum v
  have s : max 2 (degree F v - 1) * F.w v = F.D := F.scale v
  have k : (1 + bad F v) * (degree F v - 1) = max 2 (degree F v - 1) := by
    by_cases h : degree F v = 2
    · simp [bad,h]
      decide
    · rw [show bad F v = 0 by unfold bad; omega,Nat.add_zero,Nat.one_mul]
      omega
  rw [← s,← k,Int.ofNat_mul,Int.ofNat_mul,Int.ofNat_add,Int.ofNat_sub (by omega)]
  simp only [Int.ofNat_one,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

def standard (F : Frame E) (xs : List V) (x : V × V → Int) (i : V × V) :=
  (1 + (bad F i.2 : Int)) * step F xs x i

def cost (F : Frame E) (xs : List V) : Nat → V × V → Int
  | 0 => fun _ => 0
  | i+1 => fun e => standard F xs (cost F xs i) e + bad F e.2 * (F.D : Int)^(i+1)

private theorem off_lower {xs : List V} {u : V} (h : u ∈ xs)
    (x : V → Int) (a : Int) (b : ∀ v, v ∈ xs → a ≤ x v) :
    ((xs.length : Int)-1)*a ≤ off xs x u := by
  induction xs with
  | nil => simp at h
  | cons v xs ih =>
    have ht := total_le (xs := xs) (fun i hi => b i (List.mem_cons_of_mem _ hi))
    rw [total_const] at ht
    unfold off
    rw [List.length_cons,Int.ofNat_add,Int.ofNat_one,Int.add_sub_cancel,total_cons]
    rcases List.mem_cons.mp h with h | h
    · subst v
      omega
    · have bh := ih h (fun i hi => b i (List.mem_cons_of_mem _ hi))
      unfold off at bh
      rw [Int.sub_mul,Int.one_mul] at bh
      have bv := b v (List.mem_cons_self ..)
      omega

theorem standard_lower (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (minimum : ∀ v, 2 ≤ degree F v)
    (x y : V × V → Int) (a k : Int)
    (bound : ∀ u v, E u v → a ≤ k*x (u,v) + y (u,v))
    (u v : V) (h : E u v) :
    (F.D : Int)*a ≤ k*standard F xs x (u,v) + standard F xs y (u,v) := by
  have hv := (F.mem _ _).mpr (F.symm h)
  have l := off_lower hv (fun i => k*x (v,i) + y (v,i)) a
    (fun i hi => bound v i ((F.mem _ _).mp hi))
  have p : 0 ≤ (1 + (bad F v : Int)) * F.w v :=
    Int.mul_nonneg (by omega) (Int.ofNat_nonneg _)
  have t := Int.mul_le_mul_of_nonneg_left l p
  rw [← Int.mul_assoc, ← show degree F v = (F.nbr v).length from rfl, factor F minimum v] at t
  unfold standard step
  rw [apply_step,apply_step,show (u,v).swap=(v,u) from rfl,apply_off F nd all _ hv,
    apply_off F nd all _ hv]
  have eq : off (F.nbr v) (fun i => k*x (v,i)+y (v,i)) u =
      k*off (F.nbr v) (fun i => x (v,i)) u + off (F.nbr v) (fun i => y (v,i)) u := by
    simp only [off,total_add,mul_total,Int.mul_sub]
    omega
  rw [eq] at t
  simpa only [Int.mul_add,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using t

theorem cost_nonneg (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (minimum : ∀ v, 2 ≤ degree F v)
    (i : Nat) (u v : V) (h : E u v) : 0 ≤ cost F xs i (u,v) := by
  induction i generalizing u v with
  | zero => exact Int.le_refl _
  | succ i ih =>
    have t := standard_lower F nd all minimum (fun _ => 0) (cost F xs i) 0 0
      (fun a b g => by simpa only [Int.zero_mul,Int.zero_add] using ih a b g) u v h
    simp only [Int.mul_zero,Int.zero_mul,Int.zero_add] at t
    rw [cost]
    exact Int.add_nonneg t (Int.mul_nonneg (Int.ofNat_nonneg _)
      (Int.pow_nonneg (Int.ofNat_nonneg _)))

/-- A family of affine lower bounds for survival, indexed by an integer
    tangent parameter. The clamped transition shifts it down by one. -/
theorem tangent (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (minimum : ∀ v, 2 ≤ degree F v)
    (i l : Nat) (u v : V) (h : E u v) :
    ((l : Int)+2)*(F.D : Int)^i ≤
      2*(2 : Int)^l*orbit F xs (fun _ => 1) i (u,v) + cost F xs i (u,v) := by
  induction i generalizing l u v with
  | zero =>
    have b : (l:Int)+2 ≤ 2*(2:Int)^l := by
      induction l with
      | zero => decide
      | succ l ih =>
        rw [Int.pow_succ,← Int.mul_assoc,Int.natCast_succ]
        omega
    simpa only [Int.pow_zero,Int.mul_one,Int.add_zero,orbit,cost] using b
  | succ i ih =>
    have t (j : Nat) := standard_lower F nd all minimum (orbit F xs (fun _ => 1) i)
      (cost F xs i) (((j:Int)+2)*(F.D : Int)^i) (2*(2 : Int)^j) (ih j) u v h
    have ht : ∀ j : Nat, ((j:Int)+2)*(F.D : Int)^(i+1) ≤
        2*(2 : Int)^j * ((1+(bad F v:Int))*orbit F xs (fun _ => 1) (i+1) (u,v))
        + standard F xs (cost F xs i) (u,v) := by
      intro j
      simpa only [orbit,Int.pow_succ,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
        using (show _ ≤ 2*(2 : Int)^j * ((1+(bad F v:Int))*step F xs
          (orbit F xs (fun _ => 1) i) (u,v)) + standard F xs (cost F xs i) (u,v)
          from t j)
    rw [cost]
    have mv := minimum v
    have b : bad F v = 0 ∨ bad F v = 1 := by unfold bad; omega
    rcases b with b | b
    · simpa only [b,Int.natCast_zero,Int.add_zero,Int.one_mul,Int.zero_mul] using ht l
    · simp only [b,Int.ofNat_one,Int.one_mul, show (1:Int)+1=2 by decide] at ht ⊢
      cases l with
      | zero =>
        have n := standard_lower F nd all minimum (fun _ => 0) (cost F xs i) 0 0
          (fun a b g => by simpa only [Int.zero_mul,Int.zero_add] using cost_nonneg F nd all minimum i a b g) u v h
        have z := ht 0
        simp only [Int.mul_zero,Int.zero_mul,Int.zero_add,Int.natCast_zero,
          Int.pow_zero,Int.mul_one] at n z ⊢
        omega
      | succ l =>
        have z := ht l
        rw [Int.natCast_succ, Int.pow_succ 2, ← Int.mul_assoc 2]
        rw [show (l:Int)+1+2 = (l:Int)+2+1 by omega,Int.add_mul,Int.one_mul]
        rw [Int.mul_assoc _ 2]
        omega

/-- Stationarity of directed-edge counting measure for the ordinary walk,
    before dividing by the common denominator. -/
theorem stationary (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (minimum : ∀ v, 2 ≤ degree F v)
    (x : V × V → Int) :
    edgeDot F xs (standard F xs x) (fun _ => 1) =
      edgeDot F xs x (fun _ => 1) * F.D := by
  let z := fun i : V × V => 1 + (bad F i.1 : Int)
  have hz : ∀ u v, E u v → rev (step F xs z) (u,v) = (F.D:Int) := by
    intro u v h
    rw [rev_step,apply_off F nd all z ((F.mem _ _).mpr h)]
    simp only [off,z,total_const]
    rw [← factor F minimum u]
    simp only [degree,Int.mul_sub,Int.sub_mul,Int.mul_one,Int.one_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  have eq : edgeDot F xs (standard F xs x) (fun _ => 1) =
      edgeDot F xs (step F xs x) (rev z) := by
    simp only [standard,edgeDot,dot,z,rev,Prod.swap,Int.mul_one,Int.one_mul,Int.mul_comm]
  rw [eq,rev_adjoint F nd all]
  simp only [edgeDot,dot,Int.mul_one,← total_mul]
  exact total_congr (fun u _ => total_congr
    (fun v hv => congrArg (fun t => x (u,v) * t) (hz u v ((F.mem _ _).mp hv))))

theorem bad_mass (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (minimum : ∀ v, 2 ≤ degree F v) :
    edgeDot F xs (fun i => (bad F i.2:Int)) (fun _ => 1) =
      ((2*sumN xs (bad F) : Nat):Int) := by
  rw [← swap_iso F nd all,Int.ofNat_mul,cast_sumN,← mul_total]
  apply total_congr
  intro v _
  simp only [dot,total_const,Prod.swap,Int.mul_one]
  have m := minimum v
  change (degree F v : Int) * bad F v = (↑(2:Nat) : Int) * bad F v
  by_cases e : degree F v = 2
  · rw [e]
  · rw [show bad F v = 0 by unfold bad; omega,Int.ofNat_zero,Int.mul_zero,Int.mul_zero]

theorem total_cost (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (minimum : ∀ v, 2 ≤ degree F v)
    (i : Nat) :
    edgeDot F xs (cost F xs i) (fun _ => 1) =
      (i:Int) * ((2*sumN xs (bad F) : Nat):Int) * (F.D:Int)^i := by
  induction i with
  | zero => simp [edgeDot,dot,cost,total_const]
  | succ i ih =>
    have eq :
        edgeDot F xs (cost F xs (i+1)) (fun _ => 1) =
          edgeDot F xs (standard F xs (cost F xs i)) (fun _ => 1) +
          edgeDot F xs (fun e => (bad F e.2:Int)) (fun _ => 1) * (F.D:Int)^(i+1) := by
      rw [cost]
      simp only [edgeDot,dot,Int.mul_one,total_add,total_mul]
    rw [eq,stationary F nd all minimum,ih,bad_mass F nd all minimum]
    simp only [Int.natCast_succ,Int.add_mul,Int.one_mul,Int.pow_succ,Int.mul_assoc]

theorem total_tangent (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (minimum : ∀ v, 2 ≤ degree F v)
    (i l : Nat) :
    ((l:Int)+2)*(F.D:Int)^i * sumN xs (degree F) ≤
      2*(2:Int)^l * edgeDot F xs (orbit F xs (fun _ => 1) i) (fun _ => 1) +
      (i:Int) * ((2*sumN xs (bad F):Nat):Int) * (F.D:Int)^i := by
  have h := total_le (xs := xs) (fun u _ => total_le (xs := F.nbr u)
    (fun v hv => tangent F nd all minimum i l u v ((F.mem _ _).mp hv)))
  rw [← Mass.volume F xs, ← total_cost F nd all minimum i]
  simp only [edgeDot,dot,Int.mul_one,← mul_total,← total_add]
  exact h

theorem survival (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (minimum : ∀ v, 2 ≤ degree F v)
    (small : 1000 * sumN xs (fun v => 3 - degree F v) ≤ xs.length)
    (i : Nat) :
    (((F.D*999537)^i * sumN xs (degree F) : Nat):Int) ≤
      1000000^i * edgeDot F xs (orbit F xs (fun _ => 1) i) (fun _ => 1) := by
  apply mean _ (total_tangent F nd all minimum i)
  have h := sn_le (xs := xs) (f := fun _ => 3) (g := fun v => degree F v + bad F v)
    (fun v _ => by change 3 ≤ degree F v + (3 - degree F v); omega)
  rw [sn_const,sn_add] at h
  change 1000 * sumN xs (bad F) ≤ xs.length at small
  omega

/-- Uniform test valid on the core. -/
def witness (F : Frame E) (minimum : ∀ v, 2 ≤ degree F v) (v : V) : Test F where
  v := v
  u := fun _ => 1
  nz := by
    simp only [StageZero.energy,Nat.one_mul,sn_const,Nat.mul_one]
    exact Nat.lt_of_lt_of_le (by decide : 0 < 2) (minimum v)

def rowMass (F : Frame E) (xs : List V) (i : Nat) (v : V) :=
  total (F.nbr v) (fun u => orbit F xs (fun _ => 1) i (v,u))

theorem restricted (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (minimum : ∀ v, 2 ≤ degree F v)
    (i : Nat) (v : V) :
    rowMass F xs i v * rowMass F xs i v ≤
      (OrbitGraph.energy F xs (incoming (witness F minimum v)) i : Int) * sumN xs (degree F) := by
  let x := incoming (witness F minimum v)
  have h := rev_orbit F nd all x (fun _ => 1) i 0
  rw [Nat.add_zero,orbit,show rev (fun _ : V × V => (1:Int)) = (fun _ => 1) from rfl] at h
  unfold x at h
  rw [incoming_dot nd all] at h
  simp only [witness,rev,Prod.swap,Int.ofNat_one,Int.one_mul] at h
  have hh : edgeDot F xs (orbit F xs x i) (fun _ => 1) = rowMass F xs i v := h
  rw [← hh, energy_cast, ← Mass.volume F xs]
  exact edge_cauchy _ _ _ _

private theorem point {n t L d M e y : Int} (hn : 0 < n) (ht : 0 < t)
    (hd : 0 ≤ d) (hm : 0 < M)
    (cs : y*y ≤ e*M) (low : n*(L*L)*e < t*t*d) :
    2*n*L*y < t*(n*d+M) := by
  apply Int.lt_of_not_ge
  intro h
  have hs := Int.mul_self_le_mul_self (Int.mul_nonneg (Int.le_of_lt ht)
    (Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt hn) hd) (Int.le_of_lt hm))) h
  have h1 := Int.mul_le_mul_of_nonneg_left cs (square (n*L))
  have h2 := Int.mul_lt_mul_of_pos_left low
    (Int.mul_pos hn hm)
  have h3 := Int.mul_nonneg (square t) (square (n*d-M))
  rw [show 2*n = n+n by omega] at hs
  simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc,
    Int.mul_left_comm, Int.mul_comm] at hs h1 h2 h3
  omega

private theorem spread {xs : List V} (e d : V → Nat) (y : V → Int) {t L : Nat}
    (ht : 0 < t) (hn : 0 < xs.length) (hm : 0 < sumN xs d)
    (cs : ∀ v, y v*y v ≤ (e v:Int) * sumN xs d)
    (ha : ((t * sumN xs d : Nat):Int) ≤ L * total xs y) :
    ∃ v, t*t*d v ≤ xs.length * (L*L) * e v := by
  apply Classical.byContradiction
  intro no
  let n := (xs.length:Int)
  let m := (sumN xs d:Int)
  have strict (v : V) :
      2*n*L*y v + 1 ≤ (t:Int)*(n*d v+m) := by
    have h := Int.ofNat_lt.mpr (Nat.lt_of_not_ge (fun g => no ⟨v,g⟩))
    simp only [Int.ofNat_mul] at h
    exact point (Int.ofNat_lt.mpr hn) (Int.ofNat_lt.mpr ht) (Int.ofNat_nonneg _)
      (Int.ofNat_lt.mpr hm) (cs v) h
  have h := total_le (xs := xs) (fun v _ => strict v)
  simp only [total_add,mul_total,← cast_sumN xs d,total_const,Int.mul_one] at h
  rw [Int.ofNat_mul] at ha
  have p := Int.mul_le_mul_of_nonneg_left ha (show 0 ≤ 2*n by unfold n; omega)
  rw [show 2*n=n+n by omega] at h p
  unfold n m at *
  simp only [Int.add_mul,Int.mul_add,Int.mul_left_comm,Int.mul_comm,Int.mul_assoc] at h p
  omega

/-- The directed edges at one root carry enough mass for this iterate.
    In contrast to the degree-three case, the root may depend on i. -/
theorem heavy (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (hn : 0 < xs.length) (minimum : ∀ v, 2 ≤ degree F v)
    (small : 1000 * sumN xs (fun v => 3 - degree F v) ≤ xs.length)
    (i : Nat) :
    ∃ s : Test F, (F.D*999537)^(2*i) * StageZero.energy (F.nbr s.v) s.u ≤
      xs.length * 1000000^(2*i) * OrbitGraph.energy F xs (incoming s) i := by
  have hm : 0 < sumN xs (degree F) := by
    have h := sn_le (xs := xs) (f := fun _ => 2) (g := degree F) (fun v _ => minimum v)
    rw [sn_const] at h
    omega
  have ht : 0 < (F.D*999537)^i := Nat.pow_pos (Nat.mul_pos F.pos (by decide))
  have h := survival F nd all minimum small i
  simp only [edgeDot,dot,Int.mul_one] at h
  have ha : (((F.D*999537)^i * sumN xs (degree F):Nat):Int) ≤
      ((1000000^i:Nat):Int) * total xs (rowMass F xs i) := by
    rw [Int.natCast_pow, Int.cast_ofNat_Int]
    exact h
  obtain ⟨v,hv⟩ := spread (fun v => OrbitGraph.energy F xs (incoming (witness F minimum v)) i)
    (degree F) (rowMass F xs i) ht hn hm (restricted F nd all minimum i) ha
  refine ⟨witness F minimum v,?_⟩
  simpa only [Nat.two_mul,Nat.pow_add,witness,StageZero.energy,Nat.one_mul,sn_const,Nat.mul_one,
    degree] using hv

end
end StageZero.Deficit

end


/-! ## GeneralWindow -/
section

namespace StageZero
open Prune Finite
set_option exponentiation.threshold 70000
variable {V : Type} {E : V → V → Prop} {T r Z e k C : Nat}

theorem deficit_power (w : Plan T r Z) (hr : r ≤ 999537) (F : Frame E) (xs : List V) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (hn : 0 < xs.length) (cost : 1000*sumN xs (fun v => 3-degree F v) ≤ xs.length)
    (g : High E (2*T)) (hk : 2*(2*T) < k) (upper : 8*slots (2*T) (k-(2*T+1)) ≤ Z) (even : k%2=0)
    (order : xs.length*r^(k-1) ≤ 999537^(k-1)) : Cycle E k := by
  obtain ⟨N,rfl⟩ : ∃ N, k=2*N := ⟨k/2,by omega⟩
  obtain ⟨W,G,B,ys,d,f,p,h,_,m,t,y,lift⟩ := prune_at F xs nd all hn g (c := 1000) (by decide) cost
  obtain ⟨s,good⟩ := Deficit.heavy B d f p m t N
  apply lift
  apply graph_end w d f y (by omega) upper (F := B)
  have u := Nat.le_trans (Nat.mul_le_mul_right _ h) order
  refine ⟨s,lift_mass d f s hr p (by omega) u ?_⟩
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using good


theorem slots_cap (w : Plan T r (2^(2*e+2))) (hk : 2*(2*T) < k) (upper : k ≤ 2^e) :
    8*slots (2*T) (k-(2*T+1)) ≤ 2^(2*e+2) := by
  have ht := w.two
  exact Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_add_right _ 1))
    (scaled_budget k (2*T) e (by omega) hk upper)

/-- All graphs are given by a simple adjacency relation and a list
containing each vertex exactly once. -/
theorem window (w : Plan T r (2^(2*e+2))) (gap : 1000000 < C*(1000000-r))
    (E : V → V → Prop) (xs : List V) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ localDegree E xs v) (g : High E (2*T))
    (hk : 2*(2*T) < k) (upper : k ≤ 2^e) (even : k%2=0)
    (order : (LogOrder.log xs.length).upper C (k-1)) : Cycle E k := by
  let F := Frame.ofList (E := E) xs all (fun {_ _} => sym) ir
  exact main_power w F xs nd all hn (fun v => by rw [degree_eq F nd all v]; exact minimum v)
    g hk (slots_cap w hk upper) even (Fixed.order_power (by omega) (by decide) w.top gap (LogOrder.order_test order))

/-- The logarithm is taken at the original order, before pruning. -/
theorem window_deficit (w : Plan T r (2^(2*e+2))) (gap : 999537 < C*(999537-r))
    (E : V → V → Prop) (xs : List V) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (cost : 1000*deficit E xs ≤ xs.length) (g : High E (2*T))
    (hk : 2*(2*T) < k) (upper : k ≤ 2^e) (even : k%2=0)
    (order : (LogOrder.log xs.length).upper C (k-1)) : Cycle E k := by
  let F := Frame.ofList (E := E) xs all (fun {_ _} => sym) ir
  have hr : r ≤ 999537 := by
    apply Nat.le_of_not_gt
    intro bad
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt bad), Nat.mul_zero] at gap
    omega
  apply deficit_power w hr F xs nd all hn _ g hk (slots_cap w hk upper) even
    (Fixed.order_power (by omega) (by decide) hr gap (LogOrder.order_test order))
  simpa only [degree_eq F nd all] using cost


end StageZero

end


/-! ## FiniteWindow -/
section

namespace StageZero
open Finite Prune
set_option exponentiation.threshold 70000
set_option maxHeartbeats 3000000
variable {V : Type} {k : Nat}

/-- An explicit trade-off at fixed girth. The rate is in millionths. -/
theorem plan_long : Plan 32768 999474 (2^(2*16354+2)) :=
  ⟨by decide,by decide,by decide,by decide,Nat.pow_pos (by decide),by decide +kernel⟩

theorem plan_early : Plan 32768 999018 (2^(2*16333+2)) :=
  ⟨by decide,by decide,by decide,by decide,Nat.pow_pos (by decide),by decide +kernel⟩

theorem plan_fast : Plan 32768 870000 (2^(2*9795+2)) :=
  ⟨by decide,by decide,by decide,by decide,Nat.pow_pos (by decide),by decide +kernel⟩

theorem plan_short : Plan 64 870000 (2^(2*14+2)) :=
  ⟨by decide,by decide,by decide,by decide,Nat.pow_pos (by decide),by decide +kernel⟩

theorem finite_window (E : V → V → Prop) (xs : List V) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ localDegree E xs v) (g : High E 65536)
    (hk : 2*65536 < k) (upper : k ≤ 2^16333) (even : k%2=0)
    (order : (LogOrder.log xs.length).upper 1905 (k-1)) : Cycle E k :=
  window (e := 16333) plan_early (C := 1905) (by decide)
    E xs nd all hn (fun {_ _} => sym) ir minimum g hk upper even order

theorem deficit_window (E : V → V → Prop) (xs : List V) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (cost : 1000*deficit E xs ≤ xs.length) (g : High E 65536)
    (hk : 2*65536 < k) (upper : k ≤ 2^16333) (even : k%2=0)
    (order : (LogOrder.log xs.length).upper 16100 (k-1)) : Cycle E k :=
  window_deficit (e := 16333) plan_early (C := 16100) (by decide)
    E xs nd all hn (fun {_ _} => sym) ir cost g hk upper even order

theorem early_window (E : V → V → Prop) (xs : List V) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ localDegree E xs v) (g : High E 65536)
    (hk : 2*65536 < k) (upper : k ≤ 2^16333) (even : k%2=0)
    (order : (LogOrder.log xs.length).upper 1019 (k-1)) : Cycle E k :=
  window (e := 16333) plan_early (C := 1019) (by decide)
    E xs nd all hn (fun {_ _} => sym) ir minimum g hk upper even order

theorem early_deficit (E : V → V → Prop) (xs : List V) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (cost : 1000*deficit E xs ≤ xs.length) (g : High E 65536)
    (hk : 2*65536 < k) (upper : k ≤ 2^16333) (even : k%2=0)
    (order : (LogOrder.log xs.length).upper 1926 (k-1)) : Cycle E k :=
  window_deficit (e := 16333) plan_early (C := 1926) (by decide)
    E xs nd all hn (fun {_ _} => sym) ir cost g hk upper even order

theorem long_window (E : V → V → Prop) (xs : List V) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ localDegree E xs v) (g : High E 65536)
    (hk : 2*65536 < k) (upper : k ≤ 2^16354) (even : k%2=0)
    (order : (LogOrder.log xs.length).upper 1902 (k-1)) : Cycle E k :=
  window (e := 16354) plan_long (C := 1902) (by decide)
    E xs nd all hn (fun {_ _} => sym) ir minimum g hk upper even order

theorem long_deficit (E : V → V → Prop) (xs : List V) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (cost : 1000*deficit E xs ≤ xs.length) (g : High E 65536)
    (hk : 2*65536 < k) (upper : k ≤ 2^16354) (even : k%2=0)
    (order : (LogOrder.log xs.length).upper 15866 (k-1)) : Cycle E k :=
  window_deficit (e := 16354) plan_long (C := 15866) (by decide)
    E xs nd all hn (fun {_ _} => sym) ir cost g hk upper even order

theorem fast_window (E : V → V → Prop) (xs : List V) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (cost : 1000*deficit E xs ≤ xs.length) (g : High E 65536)
    (hk : 2*65536 < k) (upper : k ≤ 2^9795) (even : k%2=0)
    (order : (LogOrder.log xs.length).upper 8 (k-1)) : Cycle E k :=
  window_deficit (e := 9795) plan_fast (C := 8) (by decide)
    E xs nd all hn (fun {_ _} => sym) ir cost g hk upper even order

theorem short_window (E : V → V → Prop) (xs : List V) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (cost : 1000*deficit E xs ≤ xs.length) (g : High E 128)
    (hk : 2*128 < k) (upper : k ≤ 2^14) (even : k%2=0)
    (order : (LogOrder.log xs.length).upper 8 (k-1)) : Cycle E k :=
  window_deficit (e := 14) plan_short (C := 8) (by decide)
    E xs nd all hn (fun {_ _} => sym) ir cost g hk upper even order

end StageZero

end


/-! ## Column -/
section

/-!
Column decay forced by a missing length. The incoming vector is an
arbitrary nonzero natural-valued test on the directed edges entering
one vertex. The walk power is T^i = (D P)^i. Energies are squared
Euclidean norms so the conclusion compares fourth powers of norms.
-/

namespace StageZero.Finite
open Embed Scalar
set_option exponentiation.threshold 70000
set_option maxHeartbeats 2000000

variable {V : Type} {E : V → V → Prop} {T N i r Z k : Nat}

private theorem cancel_scale {x m z y b a u : Nat}
    (hu : 0 < u) (he : u*y ≤ x) (hm : m = u*z)
    (h : Z*x^2*b ≤ m^2*a) : Z*y^2*b ≤ z^2*a := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 2) hu)
  calc
    _ = Z*(u*y)^2*b := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ Z*x^2*b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _))
    _ ≤ m^2*a := h
    _ = _ := by rw [hm,Nat.mul_pow]; ac_rfl

theorem column_from_point (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (s : Test F) (hi : i ≤ N)
    (h : Z*(point xs N s i)^2 * 1000000^(4*i) ≤ (size N s)^2 * r^(4*i)) :
    Z*(OrbitGraph.energy F xs (incoming s) i)^2 * 1000000^(4*i) ≤
    (F.D^(2*i)*StageZero.energy (F.nbr s.v) s.u)^2 * r^(4*i) := by
  let u := 2^i * (2*F.D^2)^(N-i)
  have hu : 0 < u :=
    Nat.mul_pos (Nat.pow_pos (by decide))
      (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos F.pos)))
  apply cancel_scale hu _ _ h
  · have m : 2^i * OrbitGraph.energy F xs (incoming s) i ≤
        (OrbitGraph.C F xs (incoming s) i).toNat := by
      apply Int.ofNat_le.mp
      rw [Int.ofNat_mul, Int.natCast_pow,
        Int.toNat_of_nonneg (OrbitGraph.C_nonneg F nd all _ _)]
      exact OrbitGraph.mass_le_C F nd all _ _
    unfold point u
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ m
  · unfold size u
    rw [scale_pow F.D hi]
    ac_rfl


/-- At a forbidden even length 2N, every single-root incoming test
    satisfies the interpolated column bound at each T ≤ i ≤ N/2. -/
theorem column_plan (w : Plan T r Z) (F : Frame E) {xs : List V}
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (g : High E (2*T)) (hn : 2*T < N)
    (upper : 8*slots (2*T) (2*N-(2*T+1)) ≤ Z) (absent : ¬ Cycle E (2*N))
    (s : Test F) (lo : T ≤ i) (hi : 2*i ≤ N) :
    Z*(OrbitGraph.energy F xs (incoming s) i)^2 * 1000000^(4*i) ≤
    (F.D^(2*i)*StageZero.energy (F.nbr s.v) s.u)^2 * r^(4*i) := by
  have smallN : ¬ Large r N (size N s) (point xs N s N) := fun h =>
    absent (graph_end w nd all g hn upper (F := F) ⟨s,h⟩)
  exact column_from_point F nd all s (by omega : i ≤ N)
    (transfer w (curve nd all s w.two g hn) hn lo hi smallN)

/-- The first wide-interval cutoff. No degree or order condition enters
    this consequence of a missing length. -/
theorem column (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (g : High E 65536) {k : Nat}
    (hk : 2^33 ≤ k) (upper : k ≤ 2^16333) (even : k%2=0)
    (absent : ¬ Cycle E k) (s : Scalar.Test F) {i : Nat}
    (lo : 65536 ≤ i) (hi : i < 2^31) :
    2^32668 * (OrbitGraph.energy F xs (Embed.incoming s) i)^2 * 1000000^(4*i) ≤
    (F.D^(2*i)*StageZero.energy (F.nbr s.v) s.u)^2 * 999018^(4*i) := by
  obtain ⟨N,rfl⟩ : ∃ N, k = 2*N := ⟨k/2,by omega⟩
  have budget := slots_cap (e := 16333) plan_early (by omega : 2*(2*32768) < 2*N) upper
  exact column_plan plan_early F nd all g (by omega) budget absent s (by omega) (by omega)

end StageZero.Finite

end


/-! ## SimpleColumn -/
section

/-!
Consequences of a missing even length in the first wide interval.
ColumnBound uses all nonnegative integer input vectors, including zero,
with no assumption on vertex degree. Its output energy sums over all
directed edges. The matrix is divided by D^j and its norm is bounded by R/L.
-/
namespace StageZero.Path
open Scalar
set_option exponentiation.threshold 70000
set_option maxHeartbeats 1000000
variable {V : Type} {E : V → V → Prop} {xs : List V} {F : Frame E}
    {d i j k L R : Nat} {A : mat (V × V)}

noncomputable section

def ColumnBound (F : Frame E) (xs : List V) (A : mat (V × V)) (j L R : Nat) :=
  ∀ v u, L*L * output F xs A v u ≤
    (R*F.D^j)*(R*F.D^j) * StageZero.energy (F.nbr v) u

theorem output_zero (F : Frame E) (xs : List V) (A : mat (V × V)) (v : V) (u : V → Nat)
    (hz : StageZero.energy (F.nbr v) u = 0) : output F xs A v u = 0 := by
  have gone (a : V × V) : run F A v u a = 0 := by
    refine Eq.trans ?_ (sn_zero (F.nbr v))
    apply sn_congr
    intro b hb
    have e := sn_one hb (fun j => u j * u j)
    change u b * u b ≤ StageZero.energy (F.nbr v) u at e
    rw [hz] at e
    have h : u b = 0 := (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero e)).elim id id
    rw [h,Nat.mul_zero]
  simp only [output, StageZero.energy, gone, Nat.mul_zero, sn_zero]

theorem column_of_tests (h : ∀ s : Test F, L*L * output F xs A s.v s.u ≤
    (R*F.D^j)*(R*F.D^j) * StageZero.energy (F.nbr s.v) s.u) :
    ColumnBound F xs A j L R := by
  intro v u
  by_cases hz : StageZero.energy (F.nbr v) u = 0
  · rw [output_zero F xs A v u hz, Nat.mul_zero]
    exact Nat.zero_le _
  exact h ⟨v,u,Nat.pos_of_ne_zero hz⟩

private theorem square_limit {e m r b D : Nat}
    (h : 2^32668 * e^2 * b^(4*i) ≤ (D^(2*i)*m)^2 * r^(4*i)) :
    (2^8167 * b^i)*(2^8167 * b^i)*e ≤ (r^i * D^i)*(r^i * D^i)*m := by
  apply EuclidNat.root
  rw [show 32668 = (8167 * 2) * 2 by decide, show 4*i=i*2*2 by omega,
    show 2*i=i*2 by omega, Nat.pow_mul 2, Nat.pow_mul 2, Nat.pow_mul b,
    Nat.pow_mul b, Nat.pow_mul r, Nat.pow_mul r, Nat.pow_mul D] at h
  simp only [Nat.pow_two, Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at h ⊢
  exact h

theorem main_limit (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (g : High E 65536) (hk : 2^33 ≤ k)
    (upper : k ≤ 2^16333) (even : k%2=0) (absent : ¬ Cycle E k)
    (lo : 65536 ≤ i) (hi : i < 2^31) (s : Test F) :
    (2^8167 * 1000000^i)*(2^8167 * 1000000^i) * OrbitGraph.energy F xs (Embed.incoming s) i ≤
      (999018^i * F.D^i)*(999018^i * F.D^i) * StageZero.energy (F.nbr s.v) s.u :=
  square_limit (Finite.column F nd all g hk upper even absent s lo hi)

theorem transfer (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (g : High E 65536) (hk : 2^33 ≤ k)
    (upper : k ≤ 2^16333) (even : k%2=0) (absent : ¬ Cycle E k)
    (lo : 65536 ≤ i) (hi : i < 2^31)
    (dom : ∀ a b, A a b ≤ matPow xs (stepP E F.w) i a b) :
    ColumnBound F xs A i (2^8167 * 1000000^i) (999018^i) ∧
    ColumnBound F xs (prepend F xs A) (i+1) (2^8167 * 1000000^i) (999018^i) := by
  have lim := main_limit F nd all g hk upper even absent lo hi
  constructor
  · apply column_of_tests
    intro s
    have h := output_mono F xs dom s.v s.u
    rw [output_power F xs s] at h
    exact Nat.le_trans (Nat.mul_le_mul_left _ h) (lim s)
  · apply column_of_tests
    intro s
    have h := prepend_energy F nd all A i dom s
    refine Nat.le_trans (Nat.mul_le_mul_left _ h) ?_
    rw [Nat.mul_left_comm _ (F.D^2), Nat.pow_succ F.D i]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (lim s)) (Nat.le_of_eq ?_)
    rw [Nat.pow_two]
    ac_rfl

/-- Both projected simple-path matrices, with bound
    2^(-8167) (999018/1000000)^(d-1). A catalogue is constructed by
    Path.catalog from the graph and the same finite cover. -/
theorem simple_column (C : Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (g : High E 65536) (hk : 2^33 ≤ k)
    (upper : k ≤ 2^16333) (even : k%2=0) (absent : ¬ Cycle E k)
    (lo : 65536 < d) (hi : d ≤ 2^31) :
    ColumnBound F xs (J C F d) (d-1) (2^8167 * 1000000^(d-1)) (999018^(d-1)) ∧
    ColumnBound F xs (prepend F xs (J C F d)) d (2^8167 * 1000000^(d-1)) (999018^(d-1)) := by
  have h := transfer F nd all g hk upper even absent
    (by omega : 65536 ≤ d-1) (by omega) (J_le_power C F nd all (by omega : 0 < d))
  rwa [show d-1+1=d by omega] at h

theorem legal_column (C : Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (g : High E 65536) (hk : 2^33 ≤ k)
    (upper : k ≤ 2^16333) (even : k%2=0) (absent : ¬ Cycle E k)
    (lo : 65536 < d) (hi : d ≤ 2^31) (T : Nat) :
    ColumnBound F xs (legal C F T d) (d-1) (2^8167 * 1000000^(d-1)) (999018^(d-1)) ∧
    ColumnBound F xs (prepend F xs (legal C F T d)) d
      (2^8167 * 1000000^(d-1)) (999018^(d-1)) := by
  have h := transfer F nd all g hk upper even absent
    (by omega : 65536 ≤ d-1) (by omega) (legal_le_power C F nd all T (by omega : 0 < d))
  rwa [show d-1+1=d by omega] at h

end
end StageZero.Path

end


/-! ## SimpleCycleColumn -/
section

/-!
Restricted return bounds for the first wide interval. The simple-cycle
matrix filters actual rooted closed words of length p by distinctness
on indices 0 through p-1. The endpoint carries no closing turn. A
projection of the full power onto a single outgoing block suffices.
-/
namespace StageZero.Path
open Classical
set_option exponentiation.threshold 70000
set_option maxHeartbeats 1000000
variable {V : Type} {E : V → V → Prop} {xs : List V} {F : Frame E}
    {d j k L R p : Nat}

noncomputable section

def simpleRet (C : StageZero.Catalog E) (F : Frame E) (p : Nat) (v : V) : mat V :=
  fun a b => sumN (C.words v p) (fun x =>
    if 3 ≤ p ∧ ∀ i j, i < j → j < p → x i ≠ x j then entry F.w p a b x else 0)

def simpleRadius (F : Frame E) (xs : List V) (all : ∀ v, v ∈ xs) (p : Nat) : NNcut :=
  blockCut xs all F.nbr (simpleRet (StageZero.catalog E xs all) F p)
    (F.D^(p-1)) (Nat.pow_pos F.pos)

theorem simpleRet_le (C : StageZero.Catalog E) (F : Frame E) (p : Nat) (v a b : V) :
    simpleRet C F p v a b ≤ ret C F.w v p a b := by
  apply sn_le
  intro x _
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

theorem simpleRadius_le (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (hp : 0 < p) : (simpleRadius F xs all p).Le (powerRadius F xs all p) := by
  intro l r _ h v
  let C := StageZero.catalog E xs all
  exact Bound.of_le (fun a _ b _ => simpleRet_le C F p v a b)
    ((power_control F C xs nd all p hp l r).mp h v)

theorem column_to_root (F : Frame E) (all : ∀ v, v ∈ xs)
    (bound : ColumnBound F xs (matPow xs (stepP E F.w) j) j L R) :
    (powerRadius F xs all (j+1)).upper L R := by
  intro v u
  refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) (bound v u)
  exact sn_one (all v) (fun a => StageZero.energy (F.nbr a)
    (fun b => run F (matPow xs (stepP E F.w) j) v u (a,b)))

theorem power_column (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (g : High E 65536) (hk : 2^33 ≤ k)
    (upper : k ≤ 2^16333) (even : k%2=0) (absent : ¬ Cycle E k)
    (lo : 65536 < d) (hi : d ≤ 2^31) :
    ColumnBound F xs (matPow xs (stepP E F.w) d) d
      (2^8167 * 1000000^(d-1)) (999018^(d-1)) := by
  obtain ⟨i,rfl⟩ : ∃ i, d = i+1 := ⟨d-1, by omega⟩
  exact (transfer F nd all g hk upper even absent
    (by omega : 65536 ≤ i) (by omega) (A := matPow xs (stepP E F.w) i)
    (fun _ _ => Nat.le_refl _)).2

theorem cycle_column (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (g : High E 65536) (hk : 2^33 ≤ k)
    (upper : k ≤ 2^16333) (even : k%2=0) (absent : ¬ Cycle E k)
    (lo : 65536 < d) (hi : d ≤ 2^31) :
    (powerRadius F xs all (d+1)).upper (2^8167 * 1000000^(d-1)) (999018^(d-1)) ∧
    (simpleRadius F xs all (d+1)).upper (2^8167 * 1000000^(d-1)) (999018^(d-1)) := by
  have h := column_to_root F all (power_column F nd all g hk upper even absent lo hi)
  exact ⟨h,simpleRadius_le F nd all (by omega : 0 < d+1)
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) h⟩

end
end StageZero.Path

end


/-! ## LegalRec -/
section

/-!
Equation (5) at an arbitrary cutoff. No girth hypothesis at that cutoff,
no maximum degree hypothesis, and no external input to the recurrence.
The use of a list with all vertices is solely to enumerate the words and
to take the maximum over the root. No duplicate in the word enumeration
is possible, even if the vertex list itself contains duplicates.
-/
namespace StageZero.LegalRec
open Classical
noncomputable section
variable {V : Type} {E : V → V → Prop} {xs : List V} {k T i p q L : Nat}
  (F : Frame E) (C : Book E T) (P : Path.Catalog E) (v a b : V)

theorem ret_simple (lo : 2 < k) (hi : k ≤ T) :
    ret C F.w v k a b = Path.simpleRet C.base F k v a b := by
  rw [ret,Book.words,sn_filter,Path.simpleRet]
  apply sn_congr
  intro x hx
  have h := ((C.base.mem _ _ _).mp hx).1.2.2
  simp only [decide_eq_true_eq,simple_iff hi (h.1.trans h.2.symm),
    show 3 ≤ k by omega,true_and]

private theorem include_sum {X : Type} {ys zs : List X}
    (nd : ys.Nodup) (f g : X → Nat)
    (h : ∀ x, x ∈ ys → f x ≠ 0 → x ∈ zs ∧ f x ≤ g x) :
    sumN ys f ≤ sumN zs g := by
  have z := charge nd zs (fun _ => [()]) f (fun x _ => g x) id (fun _ => ())
    (fun x hx hh => ⟨(h x hx hh).1,by simp,(h x hx hh).2⟩)
    (fun _ _ _ _ e _ => e)
  simpa only [sn_cons,sn_nil,Nat.add_zero] using z

theorem ret_legal (hi : T < k) :
    ret C F.w v k a b = Path.legal P F T k (v,a) (b,v) := by
  unfold ret Path.legal
  apply Nat.le_antisymm
  · apply include_sum (C.nd v k)
    intro x hx hn
    obtain ⟨⟨⟨w,n,r,c⟩,e⟩,l⟩ := (C.mem _ _ _).mp hx
    have ha : x 1 = a ∧ x (k-1) = b := Classical.byContradiction (fun h => hn (if_neg h))
    have g : Path.ends k a (b,v) x := ⟨ha.1,Prod.ext ha.2 c⟩
    refine ⟨(P.mem _ _ _).mpr ⟨⟨w,n,r⟩,e⟩,?_⟩
    rw [entry,if_pos ha,if_pos ⟨g,(gap_iff hi).mp l⟩]
    exact Nat.le_refl _
  · apply include_sum (P.nd v k)
    intro x hx hn
    obtain ⟨⟨w,n,r⟩,e⟩ := (P.mem _ _ _).mp hx
    have g : Path.ends k a (b,v) x ∧ Gap x k T :=
      Classical.byContradiction (fun h => hn (if_neg h))
    obtain ⟨hb,hc⟩ := Prod.mk.inj g.1.2
    refine ⟨(C.mem _ _ _).mpr ⟨⟨⟨w,n,r,hc⟩,e⟩,(gap_iff hi).mpr g.2⟩,?_⟩
    rw [if_pos g,entry,if_pos ⟨g.1.1,hb⟩]
    exact Nat.le_refl _

def legalRadius (P : Path.Catalog E) (F : Frame E)
    (xs : List V) (all : ∀ v, v ∈ xs) (T k : Nat) : NNcut :=
  blockCut xs all F.nbr (fun v a b => Path.legal P F T k (v,a) (b,v))
    (F.D^(k-1)) (Nat.pow_pos F.pos)

theorem legal_vanish (all : ∀ v, v ∈ xs) (hk : 0 < k) (hi : k ≤ T) :
    (legalRadius P F xs all T k).upper 1 0 := by
  have vanish : ∀ v a b, Path.legal P F T k (v,a) (b,v) = 0 := by
    intro v a b
    unfold Path.legal
    refine Eq.trans ?_ (sn_zero (P.words v k))
    apply sn_congr
    intro x hx
    apply if_neg
    intro h
    have c := (Prod.mk.inj h.1.2).2
    have z := ((P.mem _ _ _).mp hx).1.2.2
    have g := h.2 0 k hk (Nat.le_refl _) (z.trans c.symm)
    omega
  intro v u
  simp [act,energy,vanish]

/-- r(p) is the norm of the simple-cycle return for short p, and the norm
of the legal return for long p. Values at p≤2 are never used. -/
def mixed (P : Path.Catalog E) (F : Frame E)
    (xs : List V) (all : ∀ v, v ∈ xs) (T p : Nat) : NNcut :=
  if p ≤ T then Path.simpleRadius F xs all p else legalRadius P F xs all T p

theorem mixed_control (all : ∀ v, v ∈ xs) (r : Nat → Nat) (hp : 2 < p)
    (h : (mixed P F xs all T p).upper L (r p)) :
    Control F (⟨catalog E xs all⟩ : Book E T) L r p := by
  let B : Book E T := ⟨catalog E xs all⟩
  intro u
  by_cases hi : p ≤ T
  · rw [mixed,if_pos hi] at h
    exact Bound.of_le (fun a _ b _ => Nat.le_of_eq (ret_simple F B u a b hp hi)) (h u)
  · rw [mixed,if_neg hi] at h
    exact Bound.of_le (fun a _ b _ => Nat.le_of_eq (ret_legal F B P u a b (by omega))) (h u)

/-- T is an arbitrary integer cutoff, unrelated to girth.
The common denominator for this numerator is 2L². -/
theorem equation_five_grid (all : ∀ v, v ∈ xs) (ht : 2 ≤ T) (hk : 2*T < k)
    (absent : ¬ Cycle E k) (r : Nat → Nat)
    (h : ∀ j, 2 < j → j < k → (mixed P F xs all T j).upper L (r j)) :
    (legalRadius P F xs all T k).upper (2*L*L) (num T k L r) := by
  have high : High E 2 := fun _ hd c => by have := c.1; omega
  let W : Window E 2 k := ⟨F.ir,high,by decide,by omega,absent⟩
  let B : Book E T := ⟨catalog E xs all⟩
  intro v
  exact Bound.of_le (fun a _ b _ =>
    Nat.le_of_eq (ret_legal F B P v a b (show T < k by omega)).symm)
    (transfer F B v W ht hk r fun _ hp hu => mixed_control F P all r hp (h _ hp hu))

def rhs (T k : Nat) (r : Nat → NNcut) : NNcut :=
  NNcut.gridInf r (fun L => 2*L*L) (num T k)
    (fun _ h => Nat.mul_pos (Nat.mul_pos (by decide) h) h)

theorem equation_five (all : ∀ v, v ∈ xs) (ht : 2 ≤ T) (hk : 2*T < k)
    (absent : ¬ Cycle E k) :
    (legalRadius P F xs all T k).Le (rhs T k (mixed P F xs all T)) := by
  apply NNcut.le_gridInf.mpr
  intro l hl
  exact equation_five_grid F P all ht hk absent _ fun j _ _ =>
    (mixed P F xs all T j).grid_upper l hl

end
end StageZero.LegalRec

end


/-! ## JoinSum -/
section

namespace StageZero.Join
noncomputable section
open Path
set_option maxHeartbeats 2500000
variable {V : Type} {E : V → V → Prop} {xs : List V}
  {T j i A B z d L M P Q h m : Nat} {w : Nat → Nat}

def spill (j T : Nat) (s r : Nat → Nat) :=
  sumN (List.range (j+1)) (fun u => sumN (List.range (j+1)) (fun v =>
    if u+v+2 ≤ T then s (u+v+2)*r (j-u)*r (j-v) else 0))

theorem count (j T : Nat) (w : Nat → Nat) :
    sumN (List.range (j+1)) (fun u => sumN (List.range (j+1)) (fun v =>
      if u+v+2 ≤ T then w (u+v+1) else 0)) ≤
    sumN (List.range T) (fun a => (a+1)*w a) := by
  let g := fun (u a : Nat) => if u ≤ a then w a else 0
  calc
    _ ≤ sumN (List.range (j+1)) (fun u => sumN (List.range T) (g u)) := by
      apply sn_le
      intro u _
      apply Nat.le_trans (charge List.nodup_range (List.range T) (fun _ => [()])
        _ (fun a _ => g u a) (fun v => u+v+1) (fun _ => ()) ?_ ?_)
      · simp
      · intro v _ nz
        dsimp only at *
        split at nz
        · next h => exact ⟨List.mem_range.mpr (by omega),by simp,by simp [g,h,show u ≤ u+v+1 by omega]⟩
        · contradiction
      · intro v _ b _ e _; dsimp only at e; omega
    _ ≤ _ := by
      rw [sn_swap]
      apply sn_le
      intro a _
      have p := charge (List.nodup_range (n := j+1)) (List.range (a+1)) (fun _ => [()])
        (fun u => g u a) (fun _ _ => w a) id (fun _ => ()) (by
          intro u _ nz
          dsimp only [g,id] at nz ⊢
          split at nz
          · exact ⟨List.mem_range.mpr (Nat.lt_succ_of_le (by assumption)),by simp, by split <;> omega⟩
          · contradiction) (fun _ _ _ _ e _ => e)
      simpa [sn_const] using p

theorem one_spill {s x y u v w : Nat}
    (ha : 0 < A) (hb : 0 < B) (hab : A ≤ B)
    (hs : M*B^(u+v+1)*s = w*A^(u+v+1)*L)
    (hx : Q*A^u*x = P*B^u*L) (hy : Q*A^v*y = P*B^v*L) :
    M*Q^2*(s*x*y) ≤ L^3*P^2*w := by
  apply Nat.le_of_mul_le_mul_left (c := B^(u+v+1)*A^u*A^v) _
    (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hb) (Nat.pow_pos ha)) (Nat.pow_pos ha))
  calc
    _ = M*B^(u+v+1)*s*(Q*A^u*x)*(Q*A^v*y) := by rw [Nat.pow_two]; ac_rfl
    _ = w*A^(u+v+1)*L*(P*B^u*L)*(P*B^v*L) := by rw [hs,hx,hy]
    _ = B^(u+v)*A^u*A^v*(L^3*P^2*w)*A := by
      simp only [Nat.pow_succ,Nat.pow_zero,Nat.pow_add,Nat.one_mul]; ac_rfl
    _ ≤ B^(u+v)*A^u*A^v*(L^3*P^2*w)*B := Nat.mul_le_mul_left _ hab
    _ = _ := by rw [Nat.pow_succ B (u+v)]; ac_rfl

theorem spill_bound {s r : Nat → Nat}
    (ha : 0 < A) (hb : 0 < B) (hab : A ≤ B) (hm : 0 < M)
    (hs : ∀ i, i < T → M*B^i*s (i+1) = w i*A^i*L)
    (hr : ∀ i, i ≤ j → Q*A^(j-i)*r i = P*B^(j-i)*L)
    (hk : 1000000*sumN (List.range T) (fun a => (a+1)*w a) ≤ M) :
    1000*Q^2*spill j T s r ≤ L^3*P^2 := by
  have q : M*Q^2*spill j T s r ≤
      L^3*P^2*sumN (List.range T) (fun a => (a+1)*w a) := by
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ (count j T w))
    unfold spill
    rw [← mul_sn,← mul_sn]
    apply sn_le
    intro u hu
    rw [← mul_sn,← mul_sn]
    apply sn_le
    intro v hv
    split
    · next h =>
      have a := List.mem_range.mp hu
      have b := List.mem_range.mp hv
      have x := hr (j-u) (by omega)
      have y := hr (j-v) (by omega)
      rw [show j-(j-u) = u by omega] at x
      rw [show j-(j-v) = v by omega] at y
      exact one_spill ha hb hab (hs (u+v+1) (by omega)) x y
    · simp
  apply Nat.le_of_mul_le_mul_right _ hm
  calc
    _ = 1000*(M*Q^2*spill j T s r) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left 1000 q
    _ = L^3*P^2 * (1000*sumN (List.range T) (fun a => (a+1)*w a)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem collected {r H e : Nat} (hr : Q*r = P*L) (hH : 100*Q*Q*d*H = h*P*P*z*L)
    (he : 1000*Q^2*e ≤ L^3*P^2) :
    1000*d*Q^2 * (L*r*r + L*L*H + e) ≤
      (1001*d + 10*h*z)*(L^3*P^2) := by
  have u : 1000*d*Q^2 * (L*r*r) = 1000*d*(L^3*P^2) := by
    calc
      _ = 1000*d*L*(Q*r)*(Q*r) := by rw [Nat.pow_two]; ac_rfl
      _ = _ := by rw [hr]; simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; ac_rfl
  have v : 1000*d*Q^2 * (L*L*H) = 10*h*z*(L^3*P^2) := by
    calc
      _ = 10*L*L*(100*Q*Q*d*H) := by rw [Nat.pow_two,show 1000=10*100 by decide]; ac_rfl
      _ = _ := by rw [hH]; simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; ac_rfl
  have w := Nat.mul_le_mul_left d he
  rw [show d*(1000*Q^2*e) = 1000*d*Q^2*e by ac_rfl] at w
  rw [Nat.mul_add,Nat.mul_add,u,v,Nat.add_mul]
  simp only [Nat.mul_assoc] at w ⊢
  omega

def Margin (h m z d : Nat) := 100^2*d*(1001*d+10*h*z) ≤ 2000*m^2*z^2

theorem margins (large : 999*d ≤ 1000*z) :
    Margin 0 100 z d ∧ Margin 75 94 z d ∧ Margin 94 99 z d := by
  have a := Nat.mul_le_mul large large
  have b := Nat.mul_le_mul_right z large
  simp only [Margin, Nat.pow_two,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm d 1001,
    Nat.mul_left_comm d 10,Nat.mul_left_comm d 75,Nat.mul_left_comm d 94,Nat.mul_zero,Nat.zero_mul,
    Nat.mul_left_comm d 999,Nat.mul_left_comm z 1000] at a b ⊢
  omega

theorem improve_num {r H e f out : Nat}
    (hl : 0 < L) (hr : Q*r = P*L) (hH : 100*Q*Q*d*H = h*P*P*z*L)
    (he : 1000*Q^2*e ≤ L^3*P^2) (ok : Margin h m z d)
    (estimate : 2*L^3*out ≤ f*(L*r*r + L*L*H + e)) :
    (100*Q*d)^2 * out ≤ (m*P*z)^2 * f := by
  apply Nat.le_of_mul_le_mul_left (c := 2000*L^3) _
    (Nat.mul_pos (by decide) (Nat.pow_pos hl))
  calc
    _ = (100^2*d)*(1000*d*Q^2*(2*L^3*out)) := by
      rw [show 2000 = 1000*2 by decide, Nat.mul_pow, Nat.mul_pow]
      simp only [Nat.pow_two]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ estimate)
    _ = 100^2*d * (1000*d*Q^2 * (L*r*r+L*L*H+e)) * f := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right f (Nat.mul_le_mul_left _ (collected hr hH he))
    _ = (100^2*d*(1001*d+10*h*z))*(L^3*P^2)*f := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right f (Nat.mul_le_mul_right _ ok)
    _ = _ := by rw [Nat.mul_pow,Nat.mul_pow]; ac_rfl

end
end StageZero.Join

end


/-! ## LowSum -/
section

namespace StageZero.Low
noncomputable section
open Path Join
set_option maxHeartbeats 2500000
variable {V : Type} {E : V → V → Prop} {xs : List V}
  {T j i A B z d L M P Q h m : Nat} {w : Nat → Nat}

theorem spill_bound {s r : Nat → Nat}
    (ha : 0 < A) (hb : 0 < B) (hab : A ≤ B) (hm : 0 < M)
    (hs : ∀ i, i < T → M*B^i*s (i+1) = w i*A^i*L)
    (hr : ∀ i, i ≤ j → Q*A^(j-i)*r i = P*B^(j-i)*L)
    (hk : 80*sumN (List.range T) (fun a => (a+1)*w a) ≤ M) :
    1000*Q^2*spill j T s r ≤ 13*(L^3*P^2) := by
  have q : M*Q^2*spill j T s r ≤
      L^3*P^2*sumN (List.range T) (fun a => (a+1)*w a) := by
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ (count j T w))
    unfold spill
    rw [← mul_sn,← mul_sn]
    apply sn_le
    intro u hu
    rw [← mul_sn,← mul_sn]
    apply sn_le
    intro v hv
    split
    · next h =>
      have a := List.mem_range.mp hu
      have b := List.mem_range.mp hv
      have x := hr (j-u) (by omega)
      have y := hr (j-v) (by omega)
      rw [show j-(j-u) = u by omega] at x
      rw [show j-(j-v) = v by omega] at y
      exact one_spill ha hb hab (hs (u+v+1) (by omega)) x y
    · simp
  apply Nat.le_of_mul_le_mul_right _ hm
  calc
    _ = 1000*(M*Q^2*spill j T s r) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left 1000 q
    _ = L^3*P^2 * (1000*sumN (List.range T) (fun a => (a+1)*w a)) := by ac_rfl
    _ ≤ L^3*P^2*(13*M) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ac_rfl

theorem collected {r H e : Nat} (hr : Q*r = P*L) (hH : 100*Q*Q*d*H = h*P*P*z*L)
    (he : 1000*Q^2*e ≤ 13*(L^3*P^2)) :
    1000*d*Q^2 * (L*r*r + L*L*H + e) ≤
      (1013*d + 10*h*z)*(L^3*P^2) := by
  have u : 1000*d*Q^2 * (L*r*r) = 1000*d*(L^3*P^2) := by
    calc
      _ = 1000*d*L*(Q*r)*(Q*r) := by rw [Nat.pow_two]; ac_rfl
      _ = _ := by rw [hr]; simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; ac_rfl
  have v : 1000*d*Q^2 * (L*L*H) = 10*h*z*(L^3*P^2) := by
    calc
      _ = 10*L*L*(100*Q*Q*d*H) := by rw [Nat.pow_two,show 1000=10*100 by decide]; ac_rfl
      _ = _ := by rw [hH]; simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; ac_rfl
  have w := Nat.mul_le_mul_left d he
  rw [show d*(1000*Q^2*e) = 1000*d*Q^2*e by ac_rfl] at w
  rw [Nat.mul_add,Nat.mul_add,u,v,Nat.add_mul]
  simp only [Nat.mul_assoc,Nat.mul_left_comm d 13] at w ⊢
  omega

def Margin (h m z d : Nat) := 1000^2*d*(1013*d+10*h*z) ≤ 2000*m^2*z^2

theorem margins (large : 986*d ≤ 1000*z) :
    Margin 0 1000 z d ∧ Margin 70 940 z d ∧ Margin 94 999 z d := by
  have a := Nat.mul_le_mul large large
  have b := Nat.mul_le_mul_right z large
  simp only [Margin, Nat.pow_two,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm d 1013,
    Nat.mul_left_comm d 10,Nat.mul_left_comm d 70,Nat.mul_left_comm d 94,Nat.mul_zero,Nat.zero_mul,
    Nat.mul_left_comm d 986,Nat.mul_left_comm z 1000] at a b ⊢
  omega

theorem improve_num {r H e f out : Nat}
    (hl : 0 < L) (hr : Q*r = P*L) (hH : 100*Q*Q*d*H = h*P*P*z*L)
    (he : 1000*Q^2*e ≤ 13*(L^3*P^2)) (ok : Margin h m z d)
    (estimate : 2*L^3*out ≤ f*(L*r*r + L*L*H + e)) :
    (1000*Q*d)^2 * out ≤ (m*P*z)^2 * f := by
  apply Nat.le_of_mul_le_mul_left (c := 2000*L^3) _
    (Nat.mul_pos (by decide) (Nat.pow_pos hl))
  calc
    _ = (1000^2*d)*(1000*d*Q^2*(2*L^3*out)) := by
      rw [show 2000 = 1000*2 by decide, Nat.mul_pow, Nat.mul_pow]
      simp only [Nat.pow_two]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ estimate)
    _ = 1000^2*d * (1000*d*Q^2 * (L*r*r+L*L*H+e)) * f := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right f (Nat.mul_le_mul_left _ (collected hr hH he))
    _ = (1000^2*d*(1013*d+10*h*z))*(L^3*P^2)*f := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right f (Nat.mul_le_mul_right _ ok)
    _ = _ := by rw [Nat.mul_pow,Nat.mul_pow]; ac_rfl

end
end StageZero.Low

end


/-! ## LegalRecLower -/
section

/-!
A lower-grid test for Equation (5). It permits the estimates on a product
of two radii to use independent tests of the two factors. The gap between
the upper-grid evaluation and the lower-grid evaluation tends to zero.
-/

namespace StageZero.LegalRec
open NNcut
noncomputable section
variable {T k L R d m : Nat}

private theorem subproduct (a b : Nat) :
    a*b ≤ (a-1)*(b-1)+(a+b) := by
  cases a with
  | zero => simp
  | succ a =>
    cases b with
    | zero => simp
    | succ b =>
      simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ]
      omega

private theorem list_gap {r a : Nat → Nat}
    (h : ∀ j, r j ≤ L*a j) (qs : List Nat) (f : Nat → Nat) (k : Nat) :
    sumN qs (fun q => f q*r (k-q)*r q) ≤
      sumN qs (fun q => f q*(r (k-q)-1)*(r q-1)) +
        L*sumN qs (fun q => f q*(a (k-q)+a q)) := by
  rw [← mul_sn,← sn_add]
  apply sn_le
  intro q _
  calc
    _ = f q*(r (k-q)*r q) := by ac_rfl
    _ ≤ f q*((r (k-q)-1)*(r q-1)+(r (k-q)+r q)) :=
        Nat.mul_le_mul_left _ (subproduct _ _)
    _ ≤ f q*((r (k-q)-1)*(r q-1)+(L*a (k-q)+L*a q)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add (h _) (h _)))
    _ = _ := by rw [← Nat.mul_add L,Nat.mul_add (f q)]; ac_rfl

def error (T k : Nat) (r : Nat → NNcut) :=
  let a := fun j => (r j).grid 1 (by decide)
  1 + 2*sumN (small T) (fun q => (q-1)*(a (k-q)+a q)) +
    2*sumN (lengths T k) (fun q => (q+1)*(a (k-q)+a q))

theorem grid_gap (T k : Nat) (r : Nat → NNcut) (hl : 0 < L) :
    num T k L (fun j => (r j).grid L hl) ≤
      num T k L (fun j => (r j).grid L hl - 1) + L*error T k r := by
  have b := fun j => (r j).grid_upper_linear hl
  have s := list_gap b (small T) (fun q => q-1) k
  have u := list_gap b (lengths T k) (fun q => q+1) k
  have j := Nat.mul_le_mul_left L (show (r (k-2)).grid L hl ≤ (r (k-2)).grid L hl - 1 + 1 by omega)
  rw [Nat.mul_add,Nat.mul_one] at j
  dsimp only [num,error]
  rw [Nat.mul_add L (1+_),Nat.mul_add L 1,Nat.mul_one,
    Nat.mul_left_comm L 2,Nat.mul_left_comm L 2]
  omega

theorem lower_test (T k : Nat) (r : Nat → NNcut) (hd : 0 < d)
    (h : ∀ L (hl : 0 < L), num T k L (fun j => (r j).grid L hl - 1) * d
      ≤ m * (2*L*L)) : (rhs T k r).upper d m := by
  let c := error T k r
  apply closed _ hd
  intro n hn
  let L := n*d*c
  have hc : 0 < c := by unfold c error; dsimp only; omega
  have hl : 0 < L := Nat.mul_pos (Nat.mul_pos hn hd) hc
  have hg := grid_gap T k r hl
  have hu := NNcut.le_gridInf.mp (show (rhs T k r).Le (rhs T k r) from le_refl _) L hl
  apply mono _ (Nat.mul_pos (Nat.mul_pos (by decide) hl) hl) (Nat.mul_pos hn hd) _ hu
  apply Nat.le_trans (Nat.mul_le_mul_right _ hg)
  dsimp only
  rw [Nat.add_mul, Nat.add_mul (n*m) 1,Nat.one_mul]
  apply Nat.add_le_add
  · simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left n (h L hl)
  · change L * c * (n*d) ≤ 2*L*L
    rw [show L*c*(n*d) = L*L by unfold L; ac_rfl]
    exact Nat.mul_le_mul_right L (by omega)

/-- An upper estimate for a weighted sum from estimates of the individual
products. S is the common denominator of the coefficients w(q)/S. -/
theorem aggregate {qs : List Nat} {a w f : Nat → Nat} {S C : Nat}
    (hs : 0 < S) (budget : C * sumN qs (fun q => f q * w q) ≤ S)
    (h : ∀ q, q ∈ qs → a (k-q)*a q*(S*d) ≤ w q*m*(L*L)) :
    C*(sumN qs (fun q => f q*a (k-q)*a q)*d) ≤ m*(L*L) := by
  let r := sumN qs (fun q => f q*a (k-q)*a q)
  have g : r*(S*d) ≤ sumN qs (fun q => f q * w q)*(m*(L*L)) := by
    unfold r
    rw [← sn_mul,← sn_mul]
    apply sn_le
    intro q hq
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (f q) (h q hq)
  apply Nat.le_of_mul_le_mul_right _ hs
  calc
    _ = C*(r*(S*d)) := by unfold r; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ g
    _ = m*(L*L) * (C * sumN qs (fun q => f q * w q)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ budget

theorem arithmetic (a : Nat → Nat)
    (sh : a (k-2) * (10*d) ≤ 11*m*L)
    (sm : 16*(sumN (small T) (fun q => (q-1)*a (k-q)*a q)*d) ≤ m*(L*L))
    (lo : 16*(sumN (lengths T k) (fun q => (q+1)*a (k-q)*a q)*d) ≤ m*(L*L)) :
    num T k L a * (4*d) ≤ 3*m*(2*L*L) := by
  have g : 10*(L*a (k-2)*d) ≤ 11*(m*(L*L)) := by
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left L sh
  unfold num
  rw [Nat.mul_comm 4 d,← Nat.mul_assoc,Nat.add_mul _ _ d,Nat.add_mul _ _ d,Nat.mul_assoc 2 _ d,
    Nat.mul_assoc 2 _ d,show 3*m*(2*L*L)=6*(m*(L*L)) by rw [show 6=3*2 by decide]; ac_rfl]
  omega

end
end StageZero.LegalRec

end


/-! ## LegalRecConflict -/
section

/-!
The missing-length inequality cannot saturate a small exponential envelope.
Here z=A/B is any rational above .999, including values larger than one.
The envelope is X*z^(p-1) with X=x/y. The induction may supply the
small-cycle certificate at any rate ≤ z.
-/
namespace StageZero.LegalRec
open NNcut
noncomputable section
set_option maxHeartbeats 1500000
variable {V : Type} {E : V → V → Prop} {xs : List V}
    {T k p q A B x y m n W : Nat}

def SmallBudget (r : Nat → NNcut) (T A B : Nat) : Prop :=
  ∃ (W : Nat) (w : Nat → Nat), 0 < W ∧
    32*sumN (small T) (fun q => (q-1)*w (q-1)) ≤ W ∧
    ∀ q, q ∈ small T → (r q).upper (W*B^(q-1)) (w (q-1)*A^(q-1))

theorem SmallBudget.mono {r : Nat → NNcut} {a b : Nat}
    (h : SmallBudget r T a b) (hb : 0 < b) (hB : 0 < B) (hcomp : a*B ≤ A*b) :
    SmallBudget r T A B := by
  obtain ⟨W,w,hw,cost,s⟩ := h
  refine ⟨W,w,hw,cost,?_⟩
  intro q hq
  have g := Nat.pow_le_pow_left hcomp (q-1)
  rw [Nat.mul_pow,Nat.mul_pow] at g
  apply NNcut.mono _ (Nat.mul_pos hw (Nat.pow_pos hb)) (Nat.mul_pos hw (Nat.pow_pos hB)) _ (s q hq)
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
    Nat.mul_le_mul_left (w (q-1)*W) g

def Envelope (r : Nat → NNcut) (T k x y A B : Nat) : Prop :=
  ∀ j, T < j → j < k → (r j).upper (y*B^(j-1)) (x*A^(j-1))

private theorem penultimate {X : NNcut} (hk : 4 < k)
    (hy : 0 < y) (hB : 0 < B) (large : 999*B ≤ 1000*A)
    (h : X.upper (y*B^(k-2-1)) (x*A^(k-2-1))) :
    X.upper (10*(y*B^(k-1))) (11*(x*A^(k-1))) := by
  have sq := Nat.pow_le_pow_left large 2
  rw [Nat.mul_pow,Nat.mul_pow] at sq
  have g : 10*B^2 ≤ 11*A^2 := by omega
  apply NNcut.mono _ (Nat.mul_pos hy (Nat.pow_pos hB))
    (Nat.mul_pos (by decide) (Nat.mul_pos hy (Nat.pow_pos hB))) _ h
  rw [show k-1=k-2-1+2 by omega,Nat.pow_add,Nat.pow_add]
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
    Nat.mul_le_mul_left (x*y*A^(k-2-1)*B^(k-2-1)) g

private theorem pair {X Y : NNcut} (hp : 0 < p) (hq : 0 < q) (len : p+q=k)
    (hy : 0 < y) (hn : 0 < n) (hB : 0 < B) (large : 999*B ≤ 1000*A)
    (hx : X.upper (y*B^(p-1)) (x*A^(p-1)))
    (hz : Y.upper (n*B^(q-1)) (m*A^(q-1))) :
    (mul X Y).upper (n*(y*B^(k-1))) (2*m*(x*A^(k-1))) := by
  have lx := Nat.mul_pos hy (Nat.pow_pos (n := p-1) hB)
  have ly := Nat.mul_pos hn (Nat.pow_pos (n := q-1) hB)
  apply NNcut.mono _ (Nat.mul_pos lx ly) (Nat.mul_pos hn (Nat.mul_pos hy (Nat.pow_pos hB)))
    _ (mul_upper lx ly hx hz)
  rw [show k-1=p-1+(q-1)+1 by omega,Nat.pow_succ,Nat.pow_succ,Nat.pow_add,Nat.pow_add]
  have g : B ≤ 2*A := by omega
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
    Nat.mul_le_mul_left (x*y*m*n*A^(p-1)*A^(q-1)*B^(p-1)*B^(q-1)) g

theorem envelope_upper (r : Nat → NNcut)
    (ht : 2 ≤ T) (hk : 2*T < k)
    (hy : 0 < y) (hB : 0 < B) (large : 999*B ≤ 1000*A)
    (budget : 16*k*k*x ≤ y) (sm : SmallBudget r T A B)
    (h : Envelope r T k x y A B) :
    (rhs T k r).upper (4*(y*B^(k-1))) (3*(x*A^(k-1))) := by
  obtain ⟨W,w,hw,cost,s⟩ := sm
  have hD := Nat.mul_pos hy (Nat.pow_pos (n := k-1) hB)
  apply lower_test _ _ _ (Nat.mul_pos (by decide) hD)
  intro l hl
  apply arithmetic
  · exact (r (k-2)).grid_lower hl (Nat.mul_pos (by decide) hD)
      (penultimate (by omega) hy hB large (h _ (by omega) (by omega)))
  · have wgt : 16*sumN (small T) (fun q => (q-1)*(2*w (q-1))) ≤ W := by
      have e : sumN (small T) (fun q => (q-1)*(2*w (q-1))) =
          2*sumN (small T) (fun q => (q-1)*w (q-1)) := by
        rw [← mul_sn]
        exact sn_congr fun _ _ => by ac_rfl
      rw [e]; omega
    apply aggregate (a := fun j => (r j).grid l hl-1) (k := k) (w := fun q => 2*w (q-1)) hw wgt
    intro q hq
    have := mem_small.mp hq
    exact low_product _ _ hl (Nat.mul_pos hw hD)
      (pair (p := k-q) (q := q) (by omega) (by omega) (by omega)
        hy hw hB large (h _ (by omega) (by omega)) (s q hq))
  · have wgt : 16*sumN (lengths T k) (fun q => (q+1)*(2*x)) ≤ y := by
      have cmp := count_with_error k T ht hk
      rw [sn_mul,lengths_sum]
      calc
        _ = 16*(2*slots T (k-(T+1)))*x := by ac_rfl
        _ ≤ 16*(k*k)*x :=
          Nat.mul_le_mul_right x (Nat.mul_le_mul_left 16 (by omega))
        _ ≤ y := by rwa [← Nat.mul_assoc]
    apply aggregate (a := fun j => (r j).grid l hl-1) (k := k) (w := fun _ => 2*x) hy wgt
    intro q hq
    have := len_mem.mp hq
    exact low_product _ _ hl (Nat.mul_pos hy hD)
      (pair (p := k-q) (q := q) (by omega) (by omega) (by omega)
        hy hy hB large (h _ (by omega) (by omega)) (h _ (by omega) (by omega)))

theorem window_upper (F : Frame E) (P : Path.Catalog E)
    (all : ∀ v, v ∈ xs) (ht : 2 ≤ T) (hk : 2*T < k)
    (hy : 0 < y) (hB : 0 < B) (large : 999*B ≤ 1000*A)
    (budget : 16*k*k*x ≤ y)
    (sm : SmallBudget (Path.simpleRadius F xs all) T A B)
    (h : Envelope (legalRadius P F xs all T) T k x y A B)
    (absent : ¬ Cycle E k) :
    (legalRadius P F xs all T k).upper (4*(y*B^(k-1))) (3*(x*A^(k-1))) := by
  apply equation_five F P all ht hk absent (Nat.mul_pos (by decide) (Nat.mul_pos hy (Nat.pow_pos hB)))
  apply envelope_upper _ ht hk hy hB large budget
  · obtain ⟨W,w,hw,cost,s⟩ := sm
    refine ⟨W,w,hw,cost,?_⟩
    intro q hq
    rw [mixed,if_pos (mem_small.mp hq).2]
    exact s q hq
  · intro j hj hu
    rw [mixed,if_neg (Nat.not_le_of_lt hj)]
    exact h j hj hu

/-- Conditional on the two budgets and the envelope for the earlier
lengths, reaching 4/5 of the envelope at k forces a cycle. -/
theorem cycle_of_large (F : Frame E) (P : Path.Catalog E)
    (all : ∀ v, v ∈ xs) (ht : 2 ≤ T) (hk : 2*T < k)
    (hx : 0 < x) (hy : 0 < y) (hB : 0 < B) (large : 999*B ≤ 1000*A)
    (budget : 16*k*k*x ≤ y)
    (sm : SmallBudget (Path.simpleRadius F xs all) T A B)
    (h : Envelope (legalRadius P F xs all T) T k x y A B)
    (lower : (rat (4*(x*A^(k-1))) (5*(y*B^(k-1)))
      (Nat.mul_pos (by decide) (Nat.mul_pos hy (Nat.pow_pos hB)))).Le
      (legalRadius P F xs all T k)) : Cycle E k := by
  apply Classical.byContradiction
  intro absent
  let M := x*A^(k-1)
  let D := y*B^(k-1)
  have hm : 0 < M := Nat.mul_pos hx (Nat.pow_pos (by omega))
  have hd : 0 < D := Nat.mul_pos hy (Nat.pow_pos hB)
  have g : 4*M*(4*D) ≤ 3*M*(5*D) := lower (Nat.mul_pos (by decide) hd)
    (window_upper F P all ht hk hy hB large budget sm h absent)
  rw [show 4*M*(4*D)=16*(M*D) by rw [show 16=4*4 by decide]; ac_rfl,
    show 3*M*(5*D)=15*(M*D) by rw [show 15=3*5 by decide]; ac_rfl] at g
  exact (by decide : ¬16 ≤ 15) (Nat.le_of_mul_le_mul_right g (Nat.mul_pos hm hd))

end
end StageZero.LegalRec

end


/-! ## InvConvCut -/
section

/-!
Exact shared-edge product for arbitrary integer statistics on two paths.
Inputs to each statistic are canonical (constant extension at the end).
Both pieces keep the common directed edge, even at zero transitions.
No irreducibility, simplicity, or girth assumption is needed.
-/

namespace StageZero.InvConv
open Classical Block Path
noncomputable section

variable {A B D V : Type} {E : V → V → Prop} {xs : List V}

theorem zero_total {as : List A} {f : A → Int} (h : ∀ a, a ∈ as → f a = 0) :
    total as f = 0 := by
  rw [total_congr (y := fun _ => 0) h, total_const, Int.mul_zero]

theorem one_total {as : List A} {a : A} {f : A → Int}
    (nd : as.Nodup) (ha : a ∈ as) (h : ∀ b, b ∈ as → b ≠ a → f b = 0) :
    total as f = f a := by
  induction as with
  | nil => simp at ha
  | cons b bs ih =>
    obtain ⟨hb,ht⟩ := List.nodup_cons.mp nd
    rw [total_cons]
    rcases List.mem_cons.mp ha with eq|mem
    · subst b
      rw [zero_total (as := bs) (f := f) (fun c hc => h c (List.mem_cons_of_mem _ hc)
        (fun eq => hb (eq ▸ hc))), Int.add_zero]
    · rw [h b List.mem_cons_self (fun eq => hb (eq.symm ▸ mem)), Int.zero_add]
      exact ih ht mem (fun c hc => h c (List.mem_cons_of_mem _ hc))

theorem product_total {as : List A} {bs : List B} {ds : List D}
    (na : as.Nodup) (nb : bs.Nodup) (nd : ds.Nodup)
    (l : A → B) (r : A → D) (P : A → Prop) (Q : B → Prop) (R : D → Prop)
    (toPair : ∀ a, a ∈ as → P a → l a ∈ bs ∧ r a ∈ ds ∧ Q (l a) ∧ R (r a))
    (joinPair : ∀ b, b ∈ bs → Q b → ∀ d, d ∈ ds → R d →
      ∃ a, a ∈ as ∧ P a ∧ l a = b ∧ r a = d)
    (inj : ∀ a, a ∈ as → ∀ c, c ∈ as → l a = l c → r a = r c → a = c)
    (g : B → Int) (h : D → Int) :
    total as (fun a => if P a then g (l a) * h (r a) else 0) =
    total bs (fun b => if Q b then g b else 0) *
    total ds (fun d => if R d then h d else 0) := by
  let t := fun a b d => if P a ∧ l a = b ∧ r a = d then g b * h d else 0
  have scatter : total as (fun a => if P a then g (l a) * h (r a) else 0) =
      total as (fun a => total bs (fun b => total ds (t a b))) := by
    apply total_congr
    intro a ha
    by_cases p : P a
    · obtain ⟨ml,mr,_⟩ := toPair a ha p
      rw [if_pos p, one_total nb ml (fun b _ ne => zero_total (fun d _ =>
        if_neg (fun y => ne y.2.1.symm))), one_total nd mr (fun d _ ne =>
        if_neg (fun y => ne y.2.2.symm))]
      exact (if_pos ⟨p,rfl,rfl⟩).symm
    · rw [if_neg p]
      exact (zero_total (fun b _ => zero_total (fun d _ =>
        if_neg (fun y => p y.1)))).symm
  rw [scatter, total_swap, ← total_mul]
  apply total_congr
  intro b hb
  rw [total_swap, ← mul_total]
  apply total_congr
  intro d hd
  by_cases both : Q b ∧ R d
  · obtain ⟨a,ha,p,e,f⟩ := joinPair b hb both.1 d hd both.2
    rw [if_pos both.1,if_pos both.2,one_total na ha (fun c hc ne =>
      if_neg (fun y => ne (inj c hc a ha (y.2.1.trans e.symm) (y.2.2.trans f.symm))))]
    exact if_pos ⟨p,e,f⟩
  · have z : total as (fun a => t a b d) = 0 := by
      apply zero_total
      intro a ha
      apply if_neg
      rintro ⟨p,rfl,rfl⟩
      exact both (toPair a ha p).2.2
    rw [z]
    by_cases qb : Q b
    · rw [if_neg (fun rd => both ⟨qb,rd⟩),Int.mul_zero]
    · rw [if_neg qb,Int.zero_mul]

def shared (x : Nat → V) (p : Nat) := (x p,x (p+1))
def firstPart (p : Nat) (x : Nat → V) := canon (p+1) x
def lastPart (p q : Nat) (x : Nat → V) := canon (q+1) (fun i => x (p+i))

theorem first_eq (p : Nat) (x : Nat → V) {i : Nat} (h : i ≤ p+1) :
    firstPart p x i = x i := canon_eval _ h

theorem last_eq (p q : Nat) (x : Nat → V) {i : Nat} (h : i ≤ q+1) :
    lastPart p q x i = x (p+i) := canon_eval _ h

theorem split_inj (C : Path.Catalog E) (p q : Nat) {v : V}
    {x y : Nat → V} (hx : x ∈ C.words v (p+q+1)) (hy : y ∈ C.words v (p+q+1))
    (l : firstPart p x = firstPart p y) (r : lastPart p q x = lastPart p q y) : x = y := by
  apply Path.word_ext C hx hy
  intro i hi
  by_cases lt : i ≤ p+1
  · rw [← first_eq p x lt,l,first_eq p y lt]
  · have h : i-p ≤ q+1 := by omega
    have eq := congrFun r (i-p)
    rw [last_eq p q x h,last_eq p q y h, Nat.add_sub_of_le (by omega : p ≤ i)] at eq
    exact eq

theorem split_mem (C : Path.Catalog E) (p q : Nat) (i m j : V × V)
    (x : Nat → V) (hx : x ∈ C.words i.1 (p+q+1))
    (h : StageZero.Path.ends (p+q+1) i.2 j x ∧ shared x p = m) :
    firstPart p x ∈ C.words i.1 (p+1) ∧ lastPart p q x ∈ C.words m.1 (q+1) ∧
    StageZero.Path.ends (p+1) i.2 m (firstPart p x) ∧ StageZero.Path.ends (q+1) m.2 j (lastPart p q x) := by
  obtain ⟨⟨w,nb,root⟩,_⟩ := (C.mem _ _ _).mp hx
  obtain ⟨⟨ha,hj⟩,rfl⟩ := h
  refine ⟨Path.canon_mem C ⟨fun r hr => w r (by omega),fun r hr => nb r (by omega),root⟩,
    Path.canon_mem C ⟨sliceWalk w (by omega),sliceNB nb (by omega),rfl⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [first_eq p x (by omega : 1 ≤ p+1),ha]
  · simp only [Nat.add_sub_cancel,first_eq p x (Nat.le_succ _),first_eq p x (Nat.le_refl _)]
    rfl
  · rw [last_eq p q x (by omega : 1 ≤ q+1)]
    rfl
  · simp only [Nat.add_sub_cancel,last_eq p q x (Nat.le_succ _),last_eq p q x (Nat.le_refl _)]
    exact hj

private def spliceAt (p : Nat) (y z : Nat → V) (r : Nat) :=
  if r < p then y r else z (r-p)

theorem join_mem (C : Path.Catalog E) (p q : Nat) (i m j : V × V)
    (y : Nat → V) (hy : y ∈ C.words i.1 (p+1)) (ey : StageZero.Path.ends (p+1) i.2 m y)
    (z : Nat → V) (hz : z ∈ C.words m.1 (q+1)) (ez : StageZero.Path.ends (q+1) m.2 j z) :
    ∃ x, x ∈ C.words i.1 (p+q+1) ∧ (StageZero.Path.ends (p+q+1) i.2 j x ∧ shared x p = m) ∧
      firstPart p x = y ∧ lastPart p q x = z := by
  obtain ⟨⟨wy,ny,ry⟩,cy⟩ := (C.mem _ _ _).mp hy
  obtain ⟨⟨wz,nz,rz⟩,cz⟩ := (C.mem _ _ _).mp hz
  obtain ⟨ay,by'⟩ := ey
  obtain ⟨az,bz⟩ := ez
  simp only [Nat.add_sub_cancel] at by' bz
  let u := spliceAt p y z
  have l (r : Nat) (hr : r ≤ p+1) : u r = y r := by
    by_cases lt : r < p
    · exact if_pos lt
    have m0 : y p = m.1 := congrArg Prod.fst by'
    have m1 : y (p+1) = m.2 := congrArg Prod.snd by'
    rcases (show r = p ∨ r = p+1 by omega) with e|e <;> subst r <;>
      simp [u,spliceAt,rz,az,m0,m1,Nat.add_sub_cancel_left]
  have r (t : Nat) : u (p+t) = z t := by simp [u,spliceAt,Nat.add_sub_cancel_left,Nat.not_lt.mpr (Nat.le_add_right p t)]
  have val : Path.Valid E i.1 (p+q+1) u := by
    refine ⟨?_,?_, (l 0 (by omega)).trans ry⟩
    · intro a ha
      by_cases lt : a < p
      · rw [l a (by omega),l (a+1) (by omega)]
        exact wy a (by omega)
      · rw [← Nat.add_sub_of_le (by omega : p ≤ a),Nat.add_assoc,r,r (a-p+1)]
        exact wz _ (by omega)
    · intro a ha
      by_cases lt : a < p
      · rw [l a (by omega),l (a+2) (by omega)]
        exact ny a (by omega)
      · rw [← Nat.add_sub_of_le (by omega : p ≤ a),Nat.add_assoc,r,r (a-p+2)]
        exact nz _ (by omega)
  let x := canon (p+q+1) u
  have left (a : Nat) (ha : a ≤ p+1) : x a = y a :=
    (canon_eval u (by omega : a ≤ p+q+1)).trans (l a ha)
  have right (a : Nat) (ha : a ≤ q+1) : x (p+a) = z a :=
    (canon_eval u (by omega : p+a ≤ p+q+1)).trans (r a)
  refine ⟨x,Path.canon_mem C val,⟨⟨(left 1 (by omega)).trans ay,?_⟩,?_⟩,?_,?_⟩
  · simp only [Nat.add_sub_cancel]
    exact (Prod.ext (right q (by omega)) (right (q+1) (by omega))).trans bz
  · exact (Prod.ext (left p (by omega)) (left (p+1) (by omega))).trans by'
  · apply Eq.trans _ cy
    funext a
    exact left _ (Nat.min_le_right a _)
  · apply Eq.trans _ cz
    funext a
    exact right _ (Nat.min_le_right a _)

def kernel (C : Path.Catalog E) (p : Nat) (f : (Nat → V) → Int) (i j : V × V) :=
  total (C.words i.1 (p+1)) (fun x => if StageZero.Path.ends (p+1) i.2 j x then f x else 0)

def prod (xs : List V) (A B : V × V → V × V → Int) (i j : V × V) :=
  total xs (fun u => total xs (fun v => A i (u,v) * B (u,v) j))

theorem kernel_prod (C : Path.Catalog E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (p q : Nat) (g h : (Nat → V) → Int) (i j : V × V) :
    kernel C (p+q) (fun x => g (firstPart p x) * h (lastPart p q x)) i j =
    prod xs (kernel C p g) (kernel C q h) i j := by
  have middle (u v : V) := product_total (C.nd i.1 (p+q+1)) (C.nd i.1 (p+1))
    (C.nd u (q+1)) (firstPart p) (lastPart p q)
    (fun x => StageZero.Path.ends (p+q+1) i.2 j x ∧ shared x p = (u,v))
    (StageZero.Path.ends (p+1) i.2 (u,v)) (StageZero.Path.ends (q+1) v j)
    (split_mem C p q i (u,v) j) (join_mem C p q i (u,v) j)
    (fun _ hx _ hy => split_inj C p q hx hy) g h
  unfold prod kernel
  simp only [← middle, total_swap xs (C.words i.1 (p+q+1))]
  apply total_congr
  intro x _
  rw [one_total nd (all (x p)) ?_, one_total nd (all (x (p+1))) ?_]
  · simp [shared]
  · intro v _ nv
    exact if_neg (fun e => nv (congrArg Prod.snd e.2.symm))
  · intro u _ nu
    apply zero_total
    intro v _
    exact if_neg (fun e => nu (congrArg Prod.fst e.2.symm))

end
end StageZero.InvConv

end


/-! ## WordInverse -/
section

/-!
# The signed inverse on a single word

A prefix ending at edge j contains vertices 0 through j+1. A factor [i,j]
shares edge i with the preceding prefix and has j-i transitions. An ordered
list records the starts of the factors in reverse order, including zero when
there is a factor. Its length is exactly the number of factors.

No matrix or analytic interpretation is assumed. All signs below are for
the formal inverse, before negating it or restoring transition weights.
-/

namespace StageZero.WordInverse

variable {V : Type} {E : V → V → Prop} {x : Nat → V} {ℓ T t a i j k m : Nat}

/-- Linear legality, with no test joining the last edge to the first. -/
def Legal (x : Nat → V) (T i j : Nat) : Prop :=
  ∀ a b, i ≤ a → a < b → b ≤ j+1 → x a = x b → T < b-a

theorem Legal.sub (h : Legal x T i j) (ha : i ≤ a) (hb : k ≤ j) : Legal x T a k :=
  fun u v hu huv hv e => h u v (Nat.le_trans ha hu) huv (by omega) e

/-- Every factor must use at least one transition. Edge zero alone
represents the empty product. -/
inductive Factors (x : Nat → V) (T : Nat) : Nat → List Nat → Prop
  | nil : Factors x T 0 []
  | more {i j : Nat} {s : List Nat} (lt : i < j) (legal : Legal x T i j)
      (earlier : Factors x T i s) : Factors x T j (i::s)

open scoped Classical
noncomputable section

def cuts (x : Nat → V) (T : Nat) (j : Nat) : List (List Nat) :=
  if j = 0 then [[]] else
    (List.range j).attach.flatMap fun i =>
      if Legal x T i.val j then (cuts x T i.val).map (i.val :: ·) else []
termination_by j
decreasing_by exact List.mem_range.mp i.property

theorem cuts_zero : cuts x T 0 = [[]] := by rw [cuts,if_pos rfl]

theorem cuts_pos (hj : 0 < j) : cuts x T j =
    (List.range j).flatMap (fun i =>
      if Legal x T i j then (cuts x T i).map (i :: ·) else []) := by
  rw [cuts,if_neg (Nat.ne_of_gt hj),List.flatMap_def,List.flatMap_def]
  exact congrArg List.flatten (List.attach_map_val (l := List.range j)
    (f := fun i => if Legal x T i j then (cuts x T i).map (i :: ·) else []))

theorem mem_cuts {s : List Nat} : s ∈ cuts x T j ↔ Factors x T j s := by
  constructor
  · induction j using Nat.strongRecOn generalizing s with
    | ind j ih =>
      intro h
      by_cases hj : j = 0
      · subst j
        rw [cuts_zero,List.mem_singleton] at h
        subst s
        exact .nil
      rw [cuts_pos (Nat.pos_of_ne_zero hj), List.mem_flatMap] at h
      obtain ⟨i,hi,mem⟩ := h
      have lt := List.mem_range.mp hi
      split at mem
      · next ok =>
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
        exact .more lt ok (ih i lt hu)
      · simp at mem
  · intro h
    induction h with
    | nil => simp [cuts_zero]
    | @more i j u lt ok _ ih =>
      rw [cuts_pos (by omega : 0 < j),List.mem_flatMap]
      exact ⟨i,List.mem_range.mpr lt,by rw [if_pos ok]; exact List.mem_map.mpr ⟨u,ih,rfl⟩⟩

theorem cuts_nodup (x : Nat → V) (T j : Nat) : (cuts x T j).Nodup := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases hj : j = 0
    · simp [hj,cuts_zero]
    rw [cuts_pos (Nat.pos_of_ne_zero hj),List.Nodup,List.pairwise_flatMap]
    constructor
    · intro i hi
      split
      · rw [List.pairwise_map]
        exact List.Pairwise.imp (fun ne e => ne (List.cons.inj e).2)
          (ih i (List.mem_range.mp hi))
      · exact .nil
    · apply List.Pairwise.imp _ List.nodup_range
      intro i k ne s hs u hu eq
      split at hs
      · split at hu
        · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hs
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
          exact ne (List.cons.inj eq).1
        · simp at hu
      · simp at hs



def coefficient (x : Nat → V) (T j : Nat) : Int :=
  ((cuts x T j).map (fun s => (-1 : Int)^s.length)).sum

def partialSum (f : Nat → Int) (j : Nat) := ((List.range j).map f).sum

private theorem append_sum (l r : List Int) : (l ++ r).sum = l.sum + r.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append,List.sum_cons,ih,Int.add_assoc]

theorem partialSum_next (f : Nat → Int) (j : Nat) :
    partialSum f (j+1) = partialSum f j + f j := by
  simp [partialSum,List.range_succ,append_sum]

private theorem negate (i : Nat) (l : List (List Nat)) :
    ((l.map (i :: ·)).map (fun s => (-1 : Int)^s.length)).sum =
    -(l.map (fun s => (-1 : Int)^s.length)).sum := by
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.length_cons,ih,List.map_cons,
      List.sum_cons,Int.neg_add,Int.pow_succ,Int.mul_neg,Int.mul_one]

theorem coefficient_zero : coefficient x T 0 = 1 := by simp [coefficient,cuts_zero]

theorem recurrence (hj : 0 < j) :
    coefficient x T j = -partialSum (fun i => if Legal x T i j then coefficient x T i else 0) j := by
  unfold coefficient partialSum
  rw [cuts_pos hj]
  induction List.range j with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.map_append,append_sum,ih,List.map_cons,List.sum_cons,Int.neg_add]
    split
    · rw [negate]
    · simp



/-- Nonempty suffix of starts of legal last factors. -/
theorem suffix (ir : ∀ v, ¬ E v v) (w : Walk E x (ℓ+1)) (nb : NB x (ℓ+1))
    (hp : 0 < j) (hl : j ≤ ℓ) (T : Nat) :
    ∃ m, m < j ∧ ∀ i, i < j → (Legal x T i j ↔ m ≤ i) := by
  have last : Legal x T (j-1) j := by
    intro a b ha ab hb e
    exfalso
    by_cases eq : b = a+1
    · subst b
      have edge := w a (by omega)
      rw [← e] at edge
      exact ir _ edge
    rw [show b=a+2 by omega] at e
    exact nb a (by omega) e
  suffices search : ∀ r, r < j → Legal x T r j →
      ∃ m, m < j ∧ ∀ i, i < j → (Legal x T i j ↔ m ≤ i) from
    search (j-1) (by omega) last
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr ok
    by_cases ex : ∃ a, a < r ∧ Legal x T a j
    · obtain ⟨a,ha,la⟩ := ex
      exact ih a ha (by omega) la
    exact ⟨r,hr,fun i _ => ⟨fun h => Nat.le_of_not_lt (fun lt => ex ⟨i,lt,h⟩),
      fun hi => ok.sub hi (Nat.le_refl _)⟩⟩

private theorem partial_congr {f g : Nat → Int} (h : ∀ i, i < j → f i = g i) :
    partialSum f j = partialSum g j := by
  unfold partialSum
  rw [List.map_congr_left (fun i hi => h i (List.mem_range.mp hi))]

private theorem partial_zero {f : Nat → Int} (h : ∀ i, i < j → f i = 0) :
    partialSum f j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [partialSum_next, h j (Nat.lt_succ_self _), Int.add_zero]
    exact ih (fun i hi => h i (by omega))

private theorem tail_sum {f g : Nat → Int} (hm : m ≤ j)
    (first : ∀ i, i < m → g i = 0) (last : ∀ i, m ≤ i → i < j → g i = f i) :
    partialSum g j + partialSum f m = partialSum f j := by
  induction j with
  | zero =>
    rw [Nat.le_zero.mp hm,partial_zero (f := g) (j := 0) (by omega),Int.zero_add]
  | succ j ih =>
    by_cases he : m = j+1
    · subst m
      rw [partial_zero first,Int.zero_add]
    have prev := ih (by omega) (fun i hi ht => last i hi (by omega))
    rw [partialSum_next,partialSum_next f j,last j (by omega) (by omega)]
    omega

/-- With partialSum f j counting 0 through j-1 this is B'_j = B'_(m-1). -/
theorem reset (hp : 0 < j) (hm : m < j)
    (valid : ∀ i, i < j → (Legal x T i j ↔ m ≤ i)) :
    partialSum (coefficient x T) (j+1) = partialSum (coefficient x T) m := by
  have s := tail_sum (g := fun i => if Legal x T i j then coefficient x T i else 0)
    (f := coefficient x T) (Nat.le_of_lt hm)
    (fun i hi => if_neg (fun h => Nat.not_le_of_lt hi ((valid i (by omega)).mp h)))
    (fun i hi ht => if_pos ((valid i ht).mpr hi))
  rw [partialSum_next,recurrence hp]
  omega

theorem binary (ir : ∀ v, ¬ E v v) (w : Walk E x (ℓ+1)) (nb : NB x (ℓ+1))
    (hj : j ≤ ℓ+1) (T : Nat) :
    partialSum (coefficient x T) j = 0 ∨ partialSum (coefficient x T) j = 1 := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    cases j with
    | zero => exact .inl rfl
    | succ j =>
      by_cases z : j = 0
      · subst j
        right
        rw [partialSum_next,coefficient_zero]
        rfl
      obtain ⟨m,hm,valid⟩ := suffix ir w nb (Nat.pos_of_ne_zero z) (by omega) T
      rw [reset (by omega) hm valid]
      exact ih m (by omega) (by omega)

theorem magnitude (ir : ∀ v, ¬ E v v) (w : Walk E x (ℓ+1)) (nb : NB x (ℓ+1))
    (hj : j ≤ ℓ) (T : Nat) : (coefficient x T j).natAbs ≤ 1 := by
  have h := binary ir w nb (j := j) (by omega) T
  have h' := binary ir w nb (j := j+1) (by omega) T
  rw [partialSum_next] at h'
  omega


/-- A pair of equal vertices forbidden by the cutoff, using inclusive
edge endpoints u,v. Its vertex endpoints are u,v+1. -/
def Forbidden (x : Nat → V) (T u v : Nat) : Prop :=
  u ≤ v ∧ v+1-u ≤ T ∧ x u = x (v+1)

def Minimal (x : Nat → V) (T u v : Nat) : Prop :=
  Forbidden x T u v ∧ ∀ a b, u ≤ a → b ≤ v → Forbidden x T a b → u = a ∧ v = b

theorem Legal.excludes {u v : Nat} (ok : Legal x T i j) (iu : i ≤ u) (vj : v ≤ j)
    (bad : Forbidden x T u v) : False := by
  have h := ok u (v+1) iu (by have := bad.1; omega) (by omega) bad.2.2
  exact Nat.not_le_of_lt h bad.2.1

theorem minimal_inside (bad : ¬ Legal x T i j) :
    ∃ u v, i ≤ u ∧ v ≤ j ∧ Minimal x T u v := by
  have ex : ∃ u v, i ≤ u ∧ v ≤ j ∧ Forbidden x T u v := by
    apply Classical.byContradiction
    intro no
    apply bad
    intro a b ha hab hb eq
    exact Nat.lt_of_not_ge (fun h => no ⟨a,b-1,ha,by omega,by omega,
      by omega,by rwa [show b-1+1=b by omega]⟩)
  obtain ⟨u,v,iu,vj,q⟩ := ex
  suffices go : ∀ d a b, b-a = d → i ≤ a → b ≤ j → Forbidden x T a b →
      ∃ p r, i ≤ p ∧ r ≤ j ∧ Minimal x T p r from go _ u v rfl iu vj q
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro a b len ia bj f
    by_cases shorter : ∃ p r, a ≤ p ∧ r ≤ b ∧ Forbidden x T p r ∧ r-p < d
    · obtain ⟨p,r,ap,rb,fr,lt⟩ := shorter
      exact ih _ lt p r rfl (by omega) (by omega) fr
    refine ⟨a,b,ia,bj,f,?_⟩
    intro p r ap rb fr
    have ge := Nat.le_of_not_lt (fun h => shorter ⟨p,r,ap,rb,fr,h⟩)
    have := fr.1
    omega

theorem Minimal.simple {u v : Nat} (h : Minimal x T u v) :
    ∀ a b, u ≤ a → a < b → b ≤ v → x a ≠ x b := by
  intro a b ua ab bv eq
  have := h.1.2.1
  have e := h.2 a (b-1) ua (by omega) ⟨by omega,by omega,
    by rwa [show b-1+1=b by omega]⟩
  omega

theorem minimal_iff {u v : Nat} :
    Minimal x T u v ↔ Forbidden x T u v ∧
      ∀ a b, u ≤ a → a < b → b ≤ v → x a ≠ x b := by
  constructor
  · exact fun h => ⟨h.1,h.simple⟩
  rintro ⟨h,s⟩
  refine ⟨h,?_⟩
  intro a b ua bv eq
  have ab := eq.1
  have e := eq.2.2
  by_cases lt : b < v
  · exact False.elim (s a (b+1) ua (by omega) lt e)
  have same : b = v := by omega
  subst b
  exact ⟨Nat.le_antisymm ua (Nat.le_of_not_lt (fun lt =>
    s u a (Nat.le_refl _) lt ab (h.2.2.trans e.symm))),rfl⟩

/-- If a cut is not in the open interior of a minimal forbidden interval,
two legal factors can be joined there without introducing any violation. -/
theorem splice (free : ¬ ∃ u v, u < i ∧ i < v ∧ v ≤ ℓ ∧ Minimal x T u v)
    (jl : j ≤ ℓ) (left : Legal x T a i) (right : Legal x T i j) :
    Legal x T a j := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨u,v,au,vj,mn⟩ := minimal_inside bad
  have ui := Nat.lt_of_not_ge (fun iu => right.excludes iu vj mn.1)
  have iv := Nat.lt_of_not_ge (fun vi => left.excludes au vi mn.1)
  exact free ⟨u,v,ui,iv,Nat.le_trans vj jl,mn⟩


private theorem partial_drop {f : Nat → Int} (hm : m ≤ j)
    (zero : ∀ k, m ≤ k → k < j → f k = 0) : partialSum f j = partialSum f m := by
  induction j with
  | zero => rw [Nat.le_zero.mp hm]
  | succ j ih =>
    by_cases he : m = j+1
    · rw [he]
    rw [partialSum_next,zero j (by omega) (by omega),Int.add_zero]
    exact ih (by omega) (fun k hk kl => zero k hk (by omega))

/-- An uncovered internal position kills every later prefix coefficient.
This realizes the cut-toggle cancellation algebraically. At starts strictly
after i, the preceding prefix already cancels. At i the term cancels the
sum over all earlier starts, by the recurrence at i itself. -/
theorem cancel (hi : 0 < i)
    (free : ¬ ∃ u v, u < i ∧ i < v ∧ v ≤ ℓ ∧ Minimal x T u v)
    (ij : i < j) (jl : j ≤ ℓ) : coefficient x T j = 0 := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    let f := fun k => if Legal x T k j then coefficient x T k else 0
    have tail : partialSum f j = partialSum f (i+1) := by
      apply partial_drop ij
      intro k hk kj
      simp only [f,ih k kj hk (by omega),ite_self]
    rw [recurrence (Nat.lt_trans hi ij),tail]
    by_cases right : Legal x T i j
    · have head : partialSum f i =
          partialSum (fun k => if Legal x T k i then coefficient x T k else 0) i := by
        apply partial_congr
        intro k ki
        have iff : Legal x T k j ↔ Legal x T k i :=
          ⟨fun h => h.sub (Nat.le_refl _) (Nat.le_of_lt ij), fun h => splice free jl h right⟩
        simp only [f,iff]
      have atCut : f i = coefficient x T i := if_pos right
      rw [partialSum_next,head,atCut,recurrence hi]
      omega
    · have zero : partialSum f (i+1) = 0 := by
        apply partial_zero
        intro k hk
        exact if_neg (fun h => right (h.sub (by omega) (Nat.le_refl _)))
      rw [zero,Int.neg_zero]

theorem covered (h : coefficient x T ℓ ≠ 0) (hi : 0 < i) (il : i < ℓ) :
    ∃ u v, u < i ∧ i < v ∧ v ≤ ℓ ∧ Minimal x T u v :=
  Classical.byContradiction (fun free => h (cancel hi free il (Nat.le_refl _)))

/-- The support statement for the greedy cover of a contributing word. -/
theorem cover (ir : ∀ v, ¬ E v v) (g : High E t) (w : Walk E x (ℓ+1))
    (nb : NB x (ℓ+1)) (_hl : 2 ≤ ℓ) (h : coefficient x T ℓ ≠ 0)
    (i : Nat) (hi : 0 < i) (hi' : i < ℓ) :
    ∃ u v, u < i ∧ i < v ∧ v ≤ ℓ ∧ t < v+1-u ∧ v+1-u ≤ T ∧ x u = x (v+1) ∧
      (∀ a b, u ≤ a → a < b → b ≤ v → x a ≠ x b) := by
  obtain ⟨u,v,ui,iv,vl,mn⟩ := covered h hi hi'
  have gap := gap_of_girth ir g w nb u (v+1) (by omega) (by omega) mn.1.2.2
  exact ⟨u,v,ui,iv,vl,gap,mn.1.2.1,mn.1.2.2,mn.simple⟩



/-- All decompositions of j transitions, before testing legality. -/
inductive Starts : Nat → List Nat → Prop
  | nil : Starts 0 []
  | more {i j : Nat} {s : List Nat} (lt : i < j)
      (earlier : Starts i s) : Starts j (i::s)

def Hits (x : Nat → V) (T j : Nat) (s : List Nat) : Prop :=
  ∀ u v, v ≤ j → Minimal x T u v → ∃ i, i ∈ s ∧ u < i ∧ i < v

variable {s : List Nat}

theorem Starts.lt (d : Starts j s) (mem : i ∈ s) : i < j := by
  induction d with
  | nil => simp at mem
  | more lt _ ih =>
    rcases List.mem_cons.mp mem with e|h
    · omega
    · exact Nat.lt_trans (ih h) lt

theorem Factors.starts (d : Factors x T j s) : Starts j s := by
  induction d with
  | nil => exact .nil
  | more lt _ _ ih => exact .more lt ih

theorem Factors.hits (d : Factors x T j s) (first : x 0 ≠ x 1) : Hits x T j s := by
  induction d with
  | nil =>
    intro u v hv mn
    have uv := mn.1.1
    have e := mn.1.2.2
    rw [show u=0 by omega,show v=0 by omega] at e
    exact False.elim (first e)
  | @more i j s _ ok _ ih =>
    intro u v vj mn
    by_cases vi : v ≤ i
    · obtain ⟨k,hk,uk,kv⟩ := ih u v vi mn
      exact ⟨k,List.mem_cons_of_mem _ hk,uk,kv⟩
    have ui := Nat.lt_of_not_ge (fun iu => ok.excludes iu vj mn.1)
    exact ⟨i,List.mem_cons_self,ui,by omega⟩

theorem Starts.factors (d : Starts j s) (hits : Hits x T j s) : Factors x T j s := by
  induction d with
  | nil => exact .nil
  | @more i j s lt earlier ih =>
    have ok : Legal x T i j := by
      apply Classical.byContradiction
      intro no
      obtain ⟨u,v,iu,vj,mn⟩ := minimal_inside no
      obtain ⟨k,hk,uk,_⟩ := hits u v vj mn
      rcases List.mem_cons.mp hk with e|e
      · omega
      · have := earlier.lt e
        omega
    apply Factors.more lt ok (ih ?_)
    intro u v vi mn
    obtain ⟨k,hk,uk,kv⟩ := hits u v (by omega) mn
    exact ⟨k,(List.mem_cons.mp hk).resolve_left (by omega),uk,kv⟩

/-- The cuts are exactly the decompositions hitting every open interval.
The word need only have a non-loop first edge. -/
theorem cuts_iff_hits (first : x 0 ≠ x 1) :
    s ∈ cuts x T j ↔ Starts j s ∧ Hits x T j s := by
  rw [mem_cuts]
  exact ⟨fun h => ⟨h.starts,h.hits first⟩, fun h => h.1.factors h.2⟩

theorem Minimal.cycle {u v : Nat} (h : Minimal x T u v)
    (ir : ∀ z, ¬ E z z) (w : Walk E x (ℓ+1)) (nb : NB x (ℓ+1)) (vl : v ≤ ℓ) :
    Cycle E (v+1-u) := by
  have uv := h.1.1
  have two : High E 2 := fun d hd cy => (by have := cy.1; omega)
  have gap := gap_of_girth ir two w nb u (v+1) (by omega) (by omega) h.1.2.2
  refine ⟨gap,fun r => x (u+r),sliceWalk w (by omega),?_,?_⟩
  · change x (u+0) = x (u+(v+1-u))
    rw [Nat.add_zero,Nat.add_sub_of_le (by omega : u ≤ v+1)]
    exact h.1.2.2
  · intro a b ab bl
    exact h.simple (u+a) (u+b) (by omega) (by omega) (by omega)

theorem endpoints (ir : ∀ v, ¬ E v v) (g : High E t) (w : Walk E x (ℓ+1))
    (nb : NB x (ℓ+1)) (hl : 2 ≤ ℓ) (h : coefficient x T ℓ ≠ 0) :
    t ≤ ℓ ∧ ∃ u v, v ≤ ℓ ∧ Minimal x T 0 v ∧ Minimal x T u ℓ ∧
      Cycle E (v+1) ∧ Cycle E (ℓ+1-u) := by
  obtain ⟨a,v,ha,_,vl,mn⟩ := covered h (i := 1) (by decide) hl
  have eq : a = 0 := by omega
  subst a
  obtain ⟨u,b,_,hb,bl,mn'⟩ := covered h (i := ℓ-1) (by omega) (by omega)
  have eq : b = ℓ := by omega
  subst b
  have cy : Cycle E (v+1) := mn.cycle ir w nb vl
  have big := Nat.lt_of_not_ge (fun hv => g (v+1) hv cy)
  exact ⟨by omega,u,v,vl,mn,mn',cy,mn'.cycle ir w nb (Nat.le_refl _)⟩

theorem initial_zero (ir : ∀ v, ¬ E v v) (g : High E t) (w : Walk E x (ℓ+1))
    (nb : NB x (ℓ+1)) (hl : 2 ≤ ℓ) (small : T ≤ t) : coefficient x T ℓ = 0 := by
  apply Classical.byContradiction
  intro h
  obtain ⟨_,_,_,_,_,lo,up,_⟩ := cover ir g w nb hl h 1 (by decide) hl
  omega



theorem coefficient_one (ir : ∀ v, ¬ E v v) (w : Walk E x (ℓ+1)) (nb : NB x (ℓ+1))
    (hl : 1 ≤ ℓ) (T : Nat) : coefficient x T 1 = -1 := by
  obtain ⟨m,hm,valid⟩ := suffix ir w nb (by decide : 0 < 1) hl T
  have ok := (valid 0 (by decide)).mpr (by omega)
  rw [recurrence (by decide : 0 < 1),partialSum_next,if_pos ok,coefficient_zero]
  rfl

end
end StageZero.WordInverse

end


/-! ## WordInverseWeight -/
section

/-!
# Restoring transition weights in a word

All identities are for scaled integer weights. The exponent of the common
transition denominator D is the total number of transitions.
-/

namespace StageZero.WordInverse
variable {V : Type} {E : V → V → Prop} {x : Nat → V} {ℓ T i j : Nat} {s : List Nat}

/-- The cut edge is shared, so the second block begins at vertex i
and the first ends at vertex i+1. There is no intervening turn factor. -/
theorem shared_edge (w : V → Nat) (x : Nat → V) (ij : i ≤ j) :
    wt w x (i+1) * wt w (fun r => x (i+r)) (j-i+1) = wt w x (j+1) := by
  induction j with
  | zero =>
    have hz : i = 0 := by omega
    subst i
    rw [wt_one,wt_one,Nat.one_mul]
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i
      rw [Nat.sub_self,wt_one,Nat.mul_one]
    have h : i ≤ j := by omega
    rw [show j+1-i = j-i+1 by omega, wt_succ w (fun r => x (i+r))
      (Nat.succ_pos (j-i)), ← Nat.mul_assoc,ih h,
      wt_succ w x (Nat.succ_pos j)]
    rw [show i+(j-i+1) = j+1 by omega]

def factorWeight (w : V → Nat) (x : Nat → V) : Nat → List Nat → Nat
  | _,[] => 1
  | j,i::s => factorWeight w x i s * wt w (fun r => x (i+r)) (j-i+1)

def transitions : Nat → List Nat → Nat
  | _,[] => 0
  | j,i::s => transitions i s + (j-i)

theorem Starts.weight (d : Starts j s) (w : V → Nat) (x : Nat → V) :
    factorWeight w x j s = wt w x (j+1) := by
  induction d with
  | nil => rw [factorWeight,wt_one]
  | more lt _ ih =>
    rw [factorWeight, ih]
    exact shared_edge w x (Nat.le_of_lt lt)

theorem Starts.transitions_eq (d : Starts j s) : transitions j s = j := by
  induction d with
  | nil => rfl
  | more lt _ ih => rw [transitions,ih]; omega

noncomputable section

/-- Signed sum of products, calculated separately on each legal cut list. -/
def weighted (w : V → Nat) (x : Nat → V) (T j : Nat) : Int :=
  ((cuts x T j).map (fun s => (-1 : Int)^s.length * factorWeight w x j s)).sum

theorem weighted_eq (w : V → Nat) (x : Nat → V) (T j : Nat) :
    weighted w x T j = coefficient x T j * wt w x (j+1) := by
  unfold weighted coefficient
  rw [List.map_congr_left (g := fun s => (-1 : Int)^s.length * wt w x (j+1))
    (fun s hs => by rw [((mem_cuts.mp hs).starts.weight w x)])]
  induction cuts x T j with
  | nil => simp
  | cons s ss ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,Int.add_mul]

theorem weighted_abs (ir : ∀ v, ¬ E v v) (walk : Walk E x (ℓ+1))
    (nb : NB x (ℓ+1)) (hj : j ≤ ℓ) (T : Nat) (w : V → Nat) :
    (weighted w x T j).natAbs ≤ wt w x (j+1) := by
  rw [weighted_eq,Int.natAbs_mul,Int.natAbs_ofNat]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (magnitude ir walk nb hj T)) (Nat.le_of_eq (Nat.one_mul _))

theorem weighted_support (w : V → Nat) (h : weighted w x T j ≠ 0) :
    coefficient x T j ≠ 0 := by
  intro hz
  apply h
  rw [weighted_eq,hz,Int.zero_mul]

open scoped Classical

/-- Right multiplication by the positive-transition legal series cancels the
weighted inverse coefficient at every nonzero index, word by word. -/
theorem weighted_identity (w : V → Nat) (x : Nat → V) (T : Nat) (hj : 0 < j) :
    weighted w x T j +
      partialSum (fun i =>
        if Legal x T i j then weighted w x T i * wt w (fun r => x (i+r)) (j-i+1)
        else 0) j = 0 := by
  let f := fun i => if Legal x T i j then coefficient x T i else 0
  have eq : partialSum (fun i =>
        if Legal x T i j then weighted w x T i * wt w (fun r => x (i+r)) (j-i+1)
        else 0) j =
      partialSum f j * wt w x (j+1) := by
    unfold partialSum
    rw [List.map_congr_left (g := fun i => f i * wt w x (j+1)) (fun i hi => by
      simp only [f]
      split
      · rw [weighted_eq,Int.mul_assoc,← Int.ofNat_mul,shared_edge _ _ (Nat.le_of_lt (List.mem_range.mp hi))]
      · rw [Int.zero_mul])]
    induction List.range j with
    | nil => simp
    | cons i l ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,Int.add_mul]
  rw [eq,weighted_eq,recurrence hj,Int.neg_mul]
  unfold f
  omega

end
end StageZero.WordInverse

end


/-! ## WordInverseReverse -/
section

/-!
# Reversal invariance of a signed word

Join a prefix and a reversed suffix by a legal middle interval. Summing
the prefix first leaves only the all-suffix term. Summing the suffix first
leaves only the all-prefix term. The middle interval has zero transitions
on the diagonal, where its multiplier is one.
-/

namespace StageZero.WordInverse
open scoped Classical
noncomputable section
variable {V : Type} {x : Nat → V} {ℓ T i j m : Nat}

def reverseVertices (x : Nat → V) (ℓ r : Nat) : V := x (ℓ+1-r)

theorem reverse_legal (x : Nat → V) (T : Nat) (h : i+j ≤ ℓ) :
    Legal x T i (ℓ-j) ↔ Legal (reverseVertices x ℓ) T j (ℓ-i) := by
  unfold Legal reverseVertices
  constructor
  · intro ok a b ja ab bl eq
    have := ok (ℓ+1-b) (ℓ+1-a) (by omega) (by omega) (by omega) eq.symm
    omega
  · intro ok a b ia ab bl eq
    have e : x (ℓ+1-(ℓ+1-b)) = x (ℓ+1-(ℓ+1-a)) := by
      rw [show ℓ+1-(ℓ+1-b)=b by omega,show ℓ+1-(ℓ+1-a)=a by omega]
      exact eq.symm
    have := ok (ℓ+1-b) (ℓ+1-a) (by omega) (by omega) (by omega) e
    omega

private def middle (x : Nat → V) (T ℓ i j : Nat) : Int :=
  if i+j < ℓ then if Legal x T i (ℓ-j) then 1 else 0
  else if i+j = ℓ then 1 else 0

private theorem reverse_middle (x : Nat → V) (T ℓ i j : Nat) :
    middle x T ℓ i j = middle (reverseVertices x ℓ) T ℓ j i := by
  unfold middle
  rw [Nat.add_comm j i]
  by_cases h : i+j < ℓ
  · rw [if_pos h,if_pos h,reverse_legal x T (Nat.le_of_lt h)]
  · rw [if_neg h,if_neg h]

private theorem ps_congr {f g : Nat → Int} (h : ∀ i, i < m → f i = g i) :
    partialSum f m = partialSum g m := by
  unfold partialSum
  rw [List.map_congr_left (fun i hi => h i (List.mem_range.mp hi))]

private theorem ps_drop (f : Nat → Int) (hm : m ≤ j) (h : ∀ k, m ≤ k → f k = 0) :
    partialSum f j = partialSum f m := by
  induction j with
  | zero => rw [Nat.le_zero.mp hm]
  | succ j ih =>
    by_cases he : m = j+1
    · rw [he]
    rw [partialSum_next,h j (by omega),Int.add_zero]
    exact ih (by omega)

private theorem ps_add (f g : Nat → Int) (n : Nat) :
    partialSum (fun k => f k + g k) n = partialSum f n + partialSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [partialSum_next,partialSum_next f,partialSum_next g,ih]
    omega

private theorem ps_mul (f : Nat → Int) (a : Int) (n : Nat) :
    partialSum (fun k => f k * a) n = partialSum f n * a := by
  induction n with
  | zero => exact (Int.zero_mul _).symm
  | succ n ih => rw [partialSum_next,ih,partialSum_next f n,Int.add_mul]

private theorem ps_zero (f : Nat → Int) (n : Nat) (z : ∀ i, i < n → f i = 0) :
    partialSum f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [partialSum_next,z n (by omega),Int.add_zero]
    exact ih (fun i h => z i (by omega))

private theorem ps_swap (f : Nat → Nat → Int) (n m : Nat) :
    partialSum (fun i => partialSum (f i) m) n =
    partialSum (fun j => partialSum (fun i => f i j) n) m := by
  induction n with
  | zero => exact (ps_zero _ _ (fun _ _ => rfl)).symm
  | succ n ih =>
    simp only [partialSum_next,ih]
    exact (ps_add _ (f n) m).symm

private theorem collapse (x : Nat → V) (T : Nat) (jl : j ≤ ℓ) :
    partialSum (fun i => coefficient x T i * middle x T ℓ i j) (ℓ+1) =
      if j = ℓ then 1 else 0 := by
  rw [ps_drop _ (show ℓ-j+1 ≤ ℓ+1 by omega) (fun i hi => by
    simp [middle,show ¬ i+j<ℓ by omega,show ¬ i+j=ℓ by omega]),partialSum_next]
  have one : middle x T ℓ (ℓ-j) j = 1 := by
    simp [middle,Nat.sub_add_cancel jl]
  rw [one,Int.mul_one]
  by_cases h : j = ℓ
  · rw [if_pos h,h,Nat.sub_self,coefficient_zero]
    rfl
  rw [if_neg h,recurrence (by omega : 0 < ℓ-j)]
  have eq : partialSum (fun i => coefficient x T i * middle x T ℓ i j) (ℓ-j) =
      partialSum (fun i => if Legal x T i (ℓ-j) then coefficient x T i else 0) (ℓ-j) := by
    apply ps_congr
    intro i hi
    by_cases ok : Legal x T i (ℓ-j) <;> simp [middle,show i+j<ℓ by omega,ok]
  rw [eq]
  omega


private theorem collapse_all (x : Nat → V) (T ℓ : Nat) (f : Nat → Int) :
    partialSum (fun j => partialSum
      (fun i => coefficient x T i * middle x T ℓ i j * f j) (ℓ+1)) (ℓ+1) = f ℓ := by
  simp only [ps_mul]
  rw [partialSum_next,collapse x T (Nat.le_refl ℓ),if_pos rfl,Int.one_mul]
  rw [ps_zero _ ℓ (by
    intro i hi
    rw [collapse x T (Nat.le_of_lt hi),if_neg (Nat.ne_of_lt hi),Int.zero_mul]),Int.zero_add]

theorem reverse_coefficient (x : Nat → V) (T ℓ : Nat) :
    coefficient (reverseVertices x ℓ) T ℓ = coefficient x T ℓ := by
  let f := coefficient (reverseVertices x ℓ) T
  have s := collapse_all x T ℓ f
  rw [ps_swap (fun j i => coefficient x T i * middle x T ℓ i j * f j)] at s
  apply Eq.trans s.symm
  apply Eq.trans _ (collapse_all (reverseVertices x ℓ) T ℓ (coefficient x T))
  apply ps_congr
  intro i _
  apply ps_congr
  intro j _
  rw [reverse_middle]
  unfold f
  ac_rfl

theorem reverse_weight (w : V → Nat) (x : Nat → V) (ℓ : Nat) :
    wt w (reverseVertices x ℓ) (ℓ+1) = wt w x (ℓ+1) := by
  induction ℓ generalizing x with
  | zero => rw [wt_one,wt_one]
  | succ ℓ ih =>
    have e : wt w (reverseVertices x (ℓ+1)) (ℓ+1) =
        wt w (reverseVertices (fun r => x (1+r)) ℓ) (ℓ+1) := by
      apply wt_congr
      intro r hr
      unfold reverseVertices
      exact congrArg x (by omega)
    have h := shared_edge w x (by omega : 1 ≤ ℓ+1)
    rw [wt_two,show ℓ+1-1=ℓ by omega] at h
    rw [wt_succ w _ (Nat.succ_pos ℓ),e,ih,← h]
    rw [show reverseVertices x (ℓ+1) (ℓ+1) = x 1 by
      unfold reverseVertices
      exact congrArg x (by omega)]
    exact Nat.mul_comm _ _

theorem reverse_weighted (w : V → Nat) (x : Nat → V) (T ℓ : Nat) :
    weighted w (reverseVertices x ℓ) T ℓ = weighted w x T ℓ := by
  rw [weighted_eq,weighted_eq,reverse_coefficient,reverse_weight]

end
end StageZero.WordInverse

end


/-! ## Greedy -/
section

/-!
Greedy decomposition of a covered inverse word (Part B, section 2).
The edge at i is (x i, x (i+1)). The initial boundary is edge zero.
An increment d at boundary p appends edges p+1 through p+d inclusive.
Its old target is the tail x u of the covering interval's first edge.
The new target is a tail x (p+a), where 0 ≤ a < d. On the last
increment no new target is needed, and we store offset zero.
-/

namespace StageZero.Greedy
variable {V : Type} {E : V → V → Prop} {x : Nat → V}
    {t T ℓ p u v w a d h : Nat} {ds os : List Nat}

/-- A simple cycle on edges u,...,v, subject to the length window.
The pivot inequalities below imply u < v. -/
def Closed (x : Nat → V) (t T ℓ u v : Nat) : Prop :=
  v ≤ ℓ ∧ t < v+1-u ∧ v+1-u ≤ T ∧ x u = x (v+1) ∧
    (∀ a b, u ≤ a → a < b → b ≤ v → x a ≠ x b)

/-- Open coverage of every possible internal cut. -/
def Covered (x : Nat → V) (t T ℓ : Nat) : Prop :=
  ∀ i, 0 < i → i < ℓ → ∃ u v, u < i ∧ i < v ∧ Closed x t T ℓ u v

/-- At the initial boundary the pivot is cut 1. Later the last
chosen endpoint p is itself the next uncovered cut. -/
structure Pick (x : Nat → V) (t T ℓ p u v : Nat) : Prop where
  left : u < max 1 p
  right : max 1 p < v
  cycle : Closed x t T ℓ u v
  far : ∀ a b, a < max 1 p → max 1 p < b → Closed x t T ℓ a b → b ≤ v

theorem farthest (cover : Covered x t T ℓ) (len : 2 ≤ ℓ) (hp : p < ℓ) :
    ∃ u v, Pick x t T ℓ p u v := by
  obtain ⟨u,v,hu,hv,hc⟩ := cover (max 1 p) (by omega) (by omega)
  suffices ∀ n a b, ℓ-b = n → a < max 1 p → max 1 p < b →
      Closed x t T ℓ a b → ∃ u v, Pick x t T ℓ p u v from
    this _ _ _ rfl hu hv hc
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b eq ha hb cl
    by_cases endOf : ∀ c d, c < max 1 p → max 1 p < d → Closed x t T ℓ c d → d ≤ b
    · exact ⟨a,b,ha,hb,cl,endOf⟩
    apply Classical.byContradiction
    intro no
    apply endOf
    intro c d hc hd next
    apply Nat.le_of_not_lt
    intro later
    have dl := next.1
    exact no (ih (ℓ-d) (by omega) c d rfl hc hd next)

theorem Pick.range (s : Pick x t T ℓ p u v) :
    u ≤ p ∧ p < v ∧ v ≤ ℓ ∧ t ≤ v-u ∧ v-p < T := by
  obtain ⟨left,right,⟨hend,lo,hi,_⟩,_⟩ := s
  omega

/-- A selected chain with actual intervals. At boundary p an interval
[u,v] is selected. In the nonterminal case the next start w satisfies
p ≤ w < v, the required two-step overlap restriction. -/
inductive Chain (x : Nat → V) (t T ℓ : Nat) : Nat → Nat → List Nat → List Nat → Prop
  | last {p u : Nat} (s : Pick x t T ℓ p u ℓ) :
      Chain x t T ℓ p u [ℓ-p] [0]
  | cons {p u v w : Nat} {ds os : List Nat}
      (s : Pick x t T ℓ p u v) (lo : p ≤ w) (hi : w < v)
      (tail : Chain x t T ℓ v w ds os) :
      Chain x t T ℓ p u ((v-p)::ds) ((w-p)::os)

/-- Farthest reach at the preceding pivot excludes every earlier
start that could extend farther. -/
theorem build (cover : Covered x t T ℓ) (len : 2 ≤ ℓ)
    (hp : p < ℓ) {r : Nat}
    (barrier : ∀ a b, a < r → p < b → Closed x t T ℓ a b → False) :
    ∃ u ds os, r ≤ u ∧ u < max 1 p ∧ Chain x t T ℓ p u ds os := by
  suffices ∀ n p r, ℓ-p = n → p < ℓ →
      (∀ a b, a < r → p < b → Closed x t T ℓ a b → False) →
      ∃ u ds os, r ≤ u ∧ u < max 1 p ∧ Chain x t T ℓ p u ds os from
    this _ _ _ rfl hp barrier
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p r eq hp bar
    obtain ⟨u,v,s⟩ := farthest cover len hp
    obtain ⟨_,pv,vl,_⟩ := s.range
    have ru : r ≤ u := Nat.le_of_not_lt (fun e => bar u v e pv s.cycle)
    by_cases endOf : v = ℓ
    · subst v
      exact ⟨u,_,_,ru,s.left,.last s⟩
    have block : ∀ a b, a < p → v < b → Closed x t T ℓ a b → False := by
      intro a b ap vb h
      have right := s.right
      exact Nat.not_le_of_gt vb (s.far _ _ (by omega) (by omega) h)
    obtain ⟨w,ds,os,lo,hi,tail⟩ := ih (ℓ-v) (by omega) v p rfl (by omega) block
    exact ⟨u,_,_,ru,s.left,.cons s lo (by omega) tail⟩

theorem greedy (cover : Covered x t T ℓ) (len : 2 ≤ ℓ) :
    ∃ ds os, Chain x t T ℓ 0 0 ds os := by
  obtain ⟨u,ds,os,_,hu,chain⟩ := build cover len (p := 0) (r := 0) (by omega) (by
    intro a b ha
    omega)
  have eq : u = 0 := by omega
  subst u
  exact ⟨ds,os,chain⟩


/-- The previous length starts at zero. Therefore the very first
length is ≥ t, and each consecutive pair has sum ≥ t. -/
inductive Lengths (t T : Nat) : Nat → List Nat → Prop
  | nil (old : Nat) : Lengths t T old []
  | cons {old d : Nat} {ds : List Nat} (pos : 1 ≤ d) (cap : d < T)
      (pair : t ≤ old+d) (tail : Lengths t T d ds) : Lengths t T old (d::ds)

theorem Chain.lengths (chain : Chain x t T ℓ p u ds os) {old : Nat} (hr : p ≤ old+u) :
    Lengths t T old ds := by
  induction chain generalizing old with
  | last s =>
    obtain ⟨_,_,_,_,cap⟩ := s.range
    exact .cons (by omega) cap (by omega) (.nil _)
  | cons s lo _ _ ih =>
    obtain ⟨_,_,_,_,cap⟩ := s.range
    exact .cons (by omega) cap (by omega) (ih (by omega))

/-- Decomposition into large increments with at most one following
small increment. -/
inductive Blocks (h : Nat) : List Nat → Prop
  | nil : Blocks h []
  | large {d : Nat} {ds : List Nat} (big : h ≤ d) (tail : Blocks h ds) :
      Blocks h (d::ds)
  | pair {d e : Nat} {ds : List Nat} (big : h ≤ d) (small : e < h)
      (tail : Blocks h ds) : Blocks h (d::e::ds)

theorem Lengths.blocks_or_initial_small {old : Nat}
    (ls : Lengths t T old ds) (hh : 2*h ≤ t) :
    Blocks h ds ∨ ∃ e tail, ds = e::tail ∧ h ≤ old ∧ e < h ∧ Blocks h tail := by
  induction ls with
  | nil => exact Or.inl .nil
  | @cons old d ds _ _ sum _ ih =>
    rcases ih with ok | ⟨e,tail,eq,big,small,ok⟩
    · by_cases big : h ≤ d
      · exact Or.inl (.large big ok)
      exact Or.inr ⟨d,ds,rfl,by omega,by omega,ok⟩
    · subst ds
      exact Or.inl (.pair big small ok)

theorem Lengths.blocks (ls : Lengths t T 0 ds) (hh : 2*h ≤ t) : Blocks h ds := by
  rcases ls.blocks_or_initial_small hh with ok | ⟨_,_,_,lo,hi,_⟩
  · exact ok
  omega

theorem Chain.duration (chain : Chain x t T ℓ p u ds os) : p + ds.sum = ℓ := by
  induction chain with
  | last s =>
    have r := s.range
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
    omega
  | cons s _ _ _ ih =>
    have r := s.range
    rw [List.sum_cons]
    omega

theorem Chain.nonempty (chain : Chain x t T ℓ p u ds os) : ds ≠ [] := by
  cases chain <;> simp

/-- Pairs of choices for the triangle inequality. At each step the
offset has d possible values (0 ≤ a < d). -/
inductive Offsets : List Nat → List Nat → Prop
  | nil : Offsets [] []
  | cons {a d : Nat} {ds os : List Nat} (ha : a < d) (tail : Offsets ds os) :
      Offsets (d::ds) (a::os)

theorem Chain.offsets (chain : Chain x t T ℓ p u ds os) : Offsets ds os := by
  induction chain with
  | last s =>
    have r := s.range
    exact .cons (by omega) .nil
  | cons _ lo hi _ ih => exact .cons (by omega) ih

/-- A simple extension, including the turn from the previous edge.
The target is the head of the last appended edge. -/
structure Segment (E : V → V → Prop) (x : Nat → V) (p d : Nat) (target : V) : Prop where
  positive : 0 < d
  old : E (x p) (x (p+1))
  turn : x p ≠ x (p+2)
  path : Walk E (fun i => x (p+1+i)) d
  simple : ∀ a b, a < b → b ≤ d → x (p+1+a) ≠ x (p+1+b)
  endAt : x (p+d+1) = target

theorem Pick.segment (s : Pick x t T ℓ p u v) (walk : Walk E x (ℓ+1))
    (nb : NB x (ℓ+1)) : Segment E x p (v-p) (x u) := by
  obtain ⟨up,pv,vl,_⟩ := s.range
  obtain ⟨_,_,_,close,uniq⟩ := s.cycle
  refine ⟨by omega,walk p (by omega),nb p (by omega),sliceWalk walk (by omega),?_,?_⟩
  · intro a b ab bd
    by_cases e : p+1+b = v+1
    · rw [e,← close]
      exact Ne.symm (uniq u (p+1+a) (by omega) (by omega) (by omega))
    exact uniq _ _ (by omega) (by omega) (by omega)
  · rw [show p+(v-p)=v by omega]
    exact close.symm

/-- Relaxed concatenation with labels. It forgets the greedy choices,
retaining exactly the simple extensions, targets and offsets. -/
inductive Replay (E : V → V → Prop) (x : Nat → V) (ℓ : Nat) :
    Nat → V → List Nat → List Nat → Prop
  | last {p d : Nat} {target : V} (seg : Segment E x p d target)
      (endOf : p+d = ℓ) : Replay E x ℓ p target [d] [0]
  | cons {p d a : Nat} {ds os : List Nat} {target : V} (seg : Segment E x p d target)
      (offset : a < d) (tail : Replay E x ℓ (p+d) (x (p+a)) ds os) :
      Replay E x ℓ p target (d::ds) (a::os)

theorem Chain.replay (chain : Chain x t T ℓ p u ds os)
    (walk : Walk E x (ℓ+1)) (nb : NB x (ℓ+1)) :
    Replay E x ℓ p (x u) ds os := by
  induction chain with
  | last s =>
    have r := s.range
    exact .last (s.segment walk nb) (by omega)
  | @cons p u v w ds os s lo hi _ ih =>
    have r := s.range
    apply Replay.cons (s.segment walk nb) (by omega)
    rwa [show p+(v-p)=v by omega,show p+(w-p)=w by omega]


/-- Enumerate all d possible offsets at every increment. At the last
increment this deliberately allows unused choices to simplify the cost. -/
def choices : List Nat → List (List Nat)
  | [] => [[]]
  | d::ds => (List.range d).flatMap (fun a => (choices ds).map (a::·))

theorem Offsets.mem (h : Offsets ds os) : os ∈ choices ds := by
  induction h with
  | nil => simp [choices]
  | @cons a d ds os ha _ ih =>
    rw [choices,List.mem_flatMap]
    exact ⟨a,List.mem_range.mpr ha,List.mem_map.mpr ⟨os,ih,rfl⟩⟩

def product : List Nat → Nat
  | [] => 1
  | d::ds => d * product ds

theorem choices_count (ds : List Nat) : (choices ds).length = product ds := by
  induction ds with
  | nil => simp [choices,product]
  | cons d ds ih =>
    have aux : ∀ is : List Nat, (is.flatMap (fun a => (choices ds).map (a::·))).length =
        is.length * product ds := by
      intro is
      induction is with
      | nil => simp
      | cons a is hi =>
        rw [List.flatMap_cons,List.length_append,List.length_map,ih,hi,List.length_cons,
          Nat.add_mul,Nat.one_mul,Nat.add_comm]
    rw [choices,aux,List.length_range,product]

theorem Segment.gap {target : V} (seg : Segment E x p d target) :
    Gap (fun i => x (p+1+i)) d d := by
  intro a b ab bd eq
  exact False.elim (seg.simple _ _ ab bd eq)

theorem Segment.nb {target : V} (seg : Segment E x p d target) :
    NB (fun i => x (p+1+i)) d := by
  intro i hi
  exact seg.simple _ _ (by omega) hi

/-- The next target is read using the old edge and the current
extension alone. Offset zero reads the old tail. -/
def label (oldTail : V) (path : Nat → V) (a : Nat) :=
  if a = 0 then oldTail else path (a-1)

theorem label_eq (x : Nat → V) (p a : Nat) :
    label (x p) (fun i => x (p+1+i)) a = x (p+a) := by
  unfold label
  split
  · subst a; rfl
  · exact congrArg x (show p+1+(a-1)=p+a by omega)

/-- All data retained by the comparison argument for a covered word. -/
structure Decomposition (E : V → V → Prop) (x : Nat → V) (t T ℓ : Nat)
    (ds os : List Nat) : Prop where
  chosen : Chain x t T ℓ 0 0 ds os
  positive : ds ≠ []
  duration : ds.sum = ℓ
  lengths : Lengths t T 0 ds
  blocks : Blocks (t/2) ds
  offsets : os ∈ choices ds
  replay : Replay E x ℓ 0 (x 0) ds os

theorem decompose (walk : Walk E x (ℓ+1)) (nb : NB x (ℓ+1))
    (len : 2 ≤ ℓ) (cover : Covered x t T ℓ) :
    ∃ ds os, Decomposition E x t T ℓ ds os := by
  obtain ⟨ds,os,c⟩ := greedy cover len
  have ls := c.lengths (old := 0) (by decide)
  exact ⟨ds,os,c,c.nonempty,by simpa using c.duration,ls,ls.blocks (by omega),
    c.offsets.mem,c.replay walk nb⟩

/-- The first increment alone already excludes short coefficients. -/
theorem Chain.first (c : Chain x t T ℓ 0 0 ds os) : t ≤ ℓ ∧ t < T := by
  cases c with
  | last s => have := s.range; omega
  | cons s _ _ _ => have := s.range; omega

end StageZero.Greedy

end


/-! ## GreedyWord -/
section

namespace StageZero.Greedy
open WordInverse
variable {V : Type} {E : V → V → Prop} {x : Nat → V}
    {t T ℓ : Nat}

/-- A nonzero signed coefficient forces an actual chain, with a simple
extension and target offset recorded at each increment. -/
theorem extract (ir : ∀ v, ¬ E v v) (g : High E t) (w : Walk E x (ℓ+1))
    (nb : NB x (ℓ+1)) (hl : 2 ≤ ℓ) (h : coefficient x T ℓ ≠ 0) :
    ∃ ds os, Decomposition E x t T ℓ ds os :=
  decompose w nb hl (cover ir g w nb hl h)

/-- Either the coefficient vanishes or it contributes with absolute
multiplicity one and has a representation in the relaxed family. -/
theorem dichotomy (ir : ∀ v, ¬ E v v) (g : High E t) (w : Walk E x (ℓ+1))
    (nb : NB x (ℓ+1)) (hl : 2 ≤ ℓ) (T : Nat) :
    coefficient x T ℓ = 0 ∨ ((coefficient x T ℓ).natAbs = 1 ∧ t ≤ ℓ ∧ t < T ∧
      ∃ ds os, Decomposition E x t T ℓ ds os) := by
  by_cases hz : coefficient x T ℓ = 0
  · exact Or.inl hz
  obtain ⟨ds,os,s⟩ := extract ir g w nb hl hz
  have m := magnitude ir w nb (Nat.le_refl _) T
  exact Or.inr ⟨by omega,s.chosen.first.1,s.chosen.first.2,ds,os,s⟩

theorem vanishes (ir : ∀ v, ¬ E v v) (g : High E t) (w : Walk E x (ℓ+1))
    (nb : NB x (ℓ+1)) (hl : 2 ≤ ℓ) (short : ℓ < t ∨ T ≤ t) :
    coefficient x T ℓ = 0 := by
  rcases dichotomy ir g w nb hl T with h | ⟨_,a,b,_⟩
  · exact h
  omega

end StageZero.Greedy

end


/-! ## GreedyPath -/
section

/-!
Represent the extensions in the open-word catalogue and recover the
word from the initial edge and its list of simple pieces. This is a
pointwise weight identity, before summation or operator norm bounds.
-/
namespace StageZero.Greedy
variable {V : Type} {E : V → V → Prop} {x y : Nat → V} {target : V}
  {v : V} {p d ℓ t T a : Nat} {ds os : List Nat}

def piece (x : Nat → V) (p d : Nat) : Nat → V :=
  canon d (fun i => x (p+1+i))

theorem piece_eval (x : Nat → V) (p : Nat) (h : a ≤ d) :
    piece x p d a = x (p+1+a) := canon_eval _ h

theorem Segment.catalog (s : Segment E x p d target) (C : Path.Catalog E) :
    piece x p d ∈ C.words (x (p+1)) d ∧ Gap (piece x p d) d d ∧
      Path.ends d (x (p+2)) (x (p+d),target) (piece x p d) := by
  have hd := s.positive
  refine ⟨Path.canon_mem C ⟨s.path,s.nb,rfl⟩,?_,?_⟩
  · intro a b ab bd e
    rw [piece_eval _ _ (by omega : a ≤ d),piece_eval _ _ bd] at e
    exact False.elim (s.simple a b ab bd e)
  · unfold Path.ends
    rw [piece_eval _ _ (by omega : 1 ≤ d),piece_eval _ _ (by omega : d-1 ≤ d),
      piece_eval _ _ (Nat.le_refl d),show p+1+(d-1)=p+d by omega,
      show p+1+d=p+d+1 by omega,s.endAt]
    exact ⟨rfl,rfl⟩

theorem Segment.step (s : Segment E x p d target) (w : V → Nat) :
    stepP E w (x p,x (p+1)) (x (p+1),x (p+2)) = w (x (p+1)) := by
  unfold stepP
  exact if_pos ⟨rfl,s.old,s.path 0 s.positive,s.turn⟩

theorem piece_label (x : Nat → V) (p : Nat) (h : a < d) :
    label (x p) (piece x p d) a = x (p+a) := by
  unfold label
  split
  · subst a; rfl
  · rw [piece_eval _ _ (by omega : a-1 ≤ d),show p+1+(a-1)=p+a by omega]

def pieces (x : Nat → V) : Nat → List Nat → List (Nat → V)
  | _, [] => []
  | p, d::ds => piece x p d :: pieces x (p+d) ds

/-- A list of open paths carries one incoming transition per path in
addition to the internal transitions of that path. -/
def cost (w : V → Nat) : List Nat → List (Nat → V) → Nat
  | [], [] => 1
  | d::ds, y::ys => (w (y 0) * wt w y d) * cost w ds ys
  | _, _ => 0

theorem prefix_weight (w : V → Nat) (x : Nat → V) (p : Nat) (hd : 0 < d) :
    wt w x (p+d+1) =
      wt w x (p+1) * (w (piece x p d 0) * wt w (piece x p d) d) := by
  have h : wt w (piece x p d) d = wt w (fun i => x (p+1+i)) d :=
    wt_congr w (fun _ hr => piece_eval _ _ hr)
  rw [h,piece_eval _ _ (Nat.zero_le d),show p+d+1 = p+1+d by omega,
    wt_concat w x (by omega : 0 < p+1) hd]
  ac_rfl

theorem Replay.weight (r : Replay E x ℓ p target ds os) (w : V → Nat) :
    wt w x (ℓ+1) = wt w x (p+1) * cost w ds (pieces x p ds) := by
  induction r with
  | @last p d _ s hd =>
    rw [← hd,prefix_weight _ _ _ s.positive,pieces,pieces,cost,cost,Nat.mul_one]
  | cons s _ _ ih =>
    rw [ih,prefix_weight _ _ _ s.positive,pieces,cost,Nat.mul_assoc]

theorem Decomposition.weight (h : Decomposition E x t T ℓ ds os) (w : V → Nat) :
    wt w x (ℓ+1) = cost w ds (pieces x 0 ds) := by
  simpa only [Nat.zero_add,wt_one,Nat.one_mul] using h.replay.weight w

/-- Reconstruction on the full used interval, including both vertices
of the initial edge. No condition is placed on the unobserved tail. -/
theorem reconstruct (ds : List Nat) {p : Nat}
    (old : x p = y p) (head : x (p+1) = y (p+1))
    (h : pieces x p ds = pieces y p ds) :
    ∀ i, p ≤ i → i ≤ p+ds.sum+1 → x i = y i := by
  induction ds generalizing p with
  | nil =>
    intro i pi hi
    rw [List.sum_nil] at hi
    rcases (show i = p ∨ i = p+1 by omega) with rfl | eq
    · exact old
    · exact eq.symm ▸ head
  | cons d ds ih =>
    rw [pieces,pieces,List.cons.injEq] at h
    have first : ∀ i, p ≤ i → i ≤ p+d+1 → x i = y i := by
      intro i pi hi
      by_cases e : i=p
      · subst i; exact old
      have u := congrFun h.1 (i-(p+1))
      rw [piece_eval _ _ (by omega : i-(p+1) ≤ d),piece_eval _ _ (by omega : i-(p+1) ≤ d),
        show p+1+(i-(p+1))=i by omega] at u
      exact u
    intro i pi hi
    rw [List.sum_cons] at hi
    by_cases e : i ≤ p+d+1
    · exact first _ pi e
    exact ih (first (p+d) (by omega) (by omega)) (first _ (by omega) (by omega))
      h.2 i (by omega) (by omega)

theorem injective (C : Path.Catalog E)
    (hx : x ∈ C.words v (ℓ+1)) (hy : y ∈ C.words v (ℓ+1)) (edge : x 1 = y 1)
    (duration : ds.sum = ℓ) (eq : pieces x 0 ds = pieces y 0 ds) : x = y := by
  have old := (((C.mem _ _ _).mp hx).1.2.2).trans (((C.mem _ _ _).mp hy).1.2.2).symm
  exact Path.word_ext C hx hy (fun i hi =>
    reconstruct ds old edge eq i (Nat.zero_le _) (by omega))

/-- A single admissible piece. Old and new directed edges here are
the boundary edges before and after the increment. -/
structure Link (C : Path.Catalog E) (old : V × V) (target : V) (d : Nat)
    (y : Nat → V) (out : V × V) : Prop where
  positive : 0 < d
  member : y ∈ C.words old.2 d
  simple : Gap y d d
  incoming : E old.1 old.2 ∧ old.1 ≠ y 1
  endpoint : (y (d-1),y d) = out
  atTarget : out.2 = target

/-- The relaxed family used for summation is independent of the long
word and of the greedy searches. The old label is read from the output
edge head. The new label is a function of this piece and the old tail. -/
inductive Trace (C : Path.Catalog E) (final : V × V) :
    (V × V) → V → List Nat → List Nat → List (Nat → V) → Prop
  | last {old : V × V} {target : V} {d : Nat} {y : Nat → V}
      (link : Link C old target d y final) :
      Trace C final old target [d] [0] [y]
  | cons {old out : V × V} {target : V} {d a : Nat} {y : Nat → V}
      {ds os : List Nat} {ys : List (Nat → V)}
      (link : Link C old target d y out) (ha : a < d)
      (tail : Trace C final out (label old.1 y a) ds os ys) :
      Trace C final old target (d::ds) (a::os) (y::ys)

theorem Segment.link (s : Segment E x p d target) (C : Path.Catalog E) :
    Link C (x p,x (p+1)) target d (piece x p d) (x (p+d),x (p+d+1)) := by
  obtain ⟨mem,gg,first,last⟩ := s.catalog C
  refine ⟨s.positive,mem,gg,⟨s.old,?_⟩,?_,s.endAt⟩
  · rw [first]
    exact s.turn
  · rw [s.endAt]
    exact last

theorem Replay.trace (r : Replay E x ℓ p target ds os) (C : Path.Catalog E) :
    Trace C (x ℓ,x (ℓ+1)) (x p,x (p+1)) target ds os (pieces x p ds) := by
  induction r with
  | last s eq =>
    rw [pieces,pieces,← eq]
    exact .last (s.link C)
  | cons s ha _ ih =>
    rw [pieces]
    apply Trace.cons (s.link C) ha
    exact (piece_label x _ ha).symm ▸ ih

/-- Pointwise absolute coefficient domination by a single relaxed trace.
The trace uses the actual initial edge, initial target and final edge.
Injectivity at fixed initial edge and lengths follows from injective. -/
theorem contribution (C : Path.Catalog E) (w : V → Nat)
    (ir : ∀ v, ¬ E v v) (g : High E t) (walk : Walk E x (ℓ+1))
    (nb : NB x (ℓ+1)) (hl : 2 ≤ ℓ) (T : Nat) :
    WordInverse.coefficient x T ℓ = 0 ∨
    ∃ ds os, ds.sum = ℓ ∧ Lengths t T 0 ds ∧ Blocks (t/2) ds ∧ os ∈ choices ds ∧
      Trace C (x ℓ,x (ℓ+1)) (x 0,x 1) (x 0) ds os (pieces x 0 ds) ∧
      (WordInverse.coefficient x T ℓ).natAbs * wt w x (ℓ+1) = cost w ds (pieces x 0 ds) := by
  rcases dichotomy ir g walk nb hl T with hz | ⟨m,_,_,ds,os,h⟩
  · exact Or.inl hz
  exact Or.inr ⟨ds,os,h.duration,h.lengths,h.blocks,h.offsets,h.replay.trace C,
    by rw [m,Nat.one_mul,h.weight]⟩

end StageZero.Greedy

end


/-! ## GreedyMass -/
section

/-! Entrywise charging to any exhaustive finite catalogue of relaxed
traces. The catalogue need not be duplicate-free. -/
namespace StageZero.Greedy
open Classical WordInverse
variable {V : Type} {E : V → V → Prop} {ℓ t T : Nat}

abbrev Code (V : Type) := List Nat × List Nat × List (Nat → V)

def Full (C : Path.Catalog E) (t T ℓ : Nat) (i j : V × V) (codes : List (Code V)) :=
  ∀ (ds os : List Nat) (ys : List (Nat → V)), ds.sum = ℓ → Lengths t T 0 ds →
    Blocks (t/2) ds → os ∈ choices ds → Trace C j i i.1 ds os ys → (ds,os,ys) ∈ codes

/-- The unsigned word mass including absolute inverse coefficients
is dominated entrywise by the sum of costs of traces. -/
theorem charge_traces (C : Path.Catalog E) (w : V → Nat) (ir : ∀ v, ¬ E v v)
    (g : High E t) (hl : 2 ≤ ℓ) (i j : V × V) {codes : List (Code V)}
    (full : Full C t T ℓ i j codes) :
    sumN (C.words i.1 (ℓ+1)) (fun x => if Path.ends (ℓ+1) i.2 j x then
      (coefficient x T ℓ).natAbs * wt w x (ℓ+1) else 0) ≤
    sumN codes (fun z => cost w z.1 z.2.2) := by
  let f := fun (x : Nat → V) => if Path.ends (ℓ+1) i.2 j x then
      (coefficient x T ℓ).natAbs * wt w x (ℓ+1) else 0
  let aligned := fun (x : Nat → V) (z : Code V) =>
    x 1 = i.2 ∧ z.1.sum = ℓ ∧ pieces x 0 z.1 = z.2.2 ∧ f x = cost w z.1 z.2.2
  let H := fun (x : Nat → V) (z : Code V) => if aligned x z then f x else 0
  calc
    _ ≤ sumN (C.words i.1 (ℓ+1)) (fun x => sumN codes (H x)) := by
      apply sn_le
      intro x hx
      change f x ≤ _
      by_cases hz : f x = 0
      · rw [hz]; exact Nat.zero_le _
      have ends : Path.ends (ℓ+1) i.2 j x := Classical.byContradiction (fun e => hz (if_neg e))
      obtain ⟨walk,nb,root⟩ := ((C.mem _ _ _).mp hx).1
      rcases contribution C w ir g walk nb hl T with zero | ⟨ds,os,sum,ls,bs,mem,tr,eq⟩
      · exact False.elim (hz (by simp [f,ends,zero]))
      have last : (x ℓ,x (ℓ+1)) = j := ends.2
      rw [last,root,ends.1] at tr
      have ok := full ds os _ sum ls bs mem tr
      apply Nat.le_trans _ (sn_one ok (H x))
      have m : aligned x (ds,os,pieces x 0 ds) :=
        ⟨ends.1,sum,rfl,by simpa only [f,if_pos ends] using eq⟩
      exact Nat.le_of_eq (if_pos m).symm
    _ ≤ _ := by
      rw [sn_swap]
      apply sn_le
      intro z _
      apply sn_single (C.nd _ _)
      · intro x _
        unfold H
        split
        · next m => exact Nat.le_of_eq m.2.2.2
        · exact Nat.zero_le _
      · intro x hx h y hy k
        have a : aligned x z := Classical.byContradiction fun e => h (if_neg e)
        have b : aligned y z := Classical.byContradiction fun e => k (if_neg e)
        exact injective C hx hy (a.1.trans b.1.symm) a.2.1 (a.2.2.1.trans b.2.2.1.symm)


/-- Enumerate all length lists with at most n entries bounded by cap. -/
def schedules (cap : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => [] :: (List.range (cap+1)).flatMap fun d =>
      (schedules cap n).map (d::·)

theorem schedules_mem {ds : List Nat} {old cap n : Nat} (h : Lengths t T old ds)
    (hn : ds.sum ≤ n) (hc : n ≤ cap) : ds ∈ schedules cap n := by
  induction h generalizing n with
  | nil => cases n <;> simp [schedules]
  | @cons old d ds pos _ _ _ ih =>
    rw [List.sum_cons] at hn
    cases n with
    | zero => omega
    | succ n =>
      rw [schedules]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨d,List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨ds,ih (n := n) (by omega) (by omega),rfl⟩⟩)

def candidates (C : Path.Catalog E) : V × V → List Nat → List (List (Nat → V))
  | _, [] => [[]]
  | i, d::ds => (C.words i.2 d).flatMap fun y =>
      (candidates C (y (d-1),y d) ds).map (y::·)

theorem Trace.mem {C : Path.Catalog E} {i j : V × V} {v : V}
    {ds os : List Nat} {ys : List (Nat → V)} (r : Trace C j i v ds os ys) :
    ys ∈ candidates C i ds := by
  induction r with
  | last link =>
    rw [candidates]
    exact List.mem_flatMap.mpr ⟨_,link.member,List.mem_map.mpr ⟨[],by simp [candidates],rfl⟩⟩
  | cons link _ _ ih =>
    rw [candidates]
    exact List.mem_flatMap.mpr ⟨_,link.member,List.mem_map.mpr ⟨_,by rw [link.endpoint]; exact ih,rfl⟩⟩

/-- Finite catalogue constructed independently of the inverse words,
using only simple extensions linked by their target labels. -/
noncomputable def catalogue (C : Path.Catalog E) (t T ℓ : Nat) (i j : V × V) : List (Code V) :=
  (schedules ℓ ℓ).flatMap fun ds =>
    if ds.sum = ℓ ∧ Lengths t T 0 ds ∧ Blocks (t/2) ds then
      (choices ds).flatMap fun os =>
        ((candidates C i ds).filter (fun ys => decide (Trace C j i i.1 ds os ys))).map
          (fun ys => (ds,os,ys))
    else []

theorem catalogue_full (C : Path.Catalog E) (t T ℓ : Nat) (i j : V × V) :
    Full C t T ℓ i j (catalogue C t T ℓ i j) := by
  intro ds os ys dur ls bs ofs r
  refine List.mem_flatMap.mpr ⟨ds,schedules_mem ls (Nat.le_of_eq dur) (Nat.le_refl _),?_⟩
  rw [if_pos ⟨dur,ls,bs⟩]
  exact List.mem_flatMap.mpr ⟨os,ofs,List.mem_map.mpr ⟨ys,
    List.mem_filter.mpr ⟨r.mem,decide_eq_true r⟩,rfl⟩⟩

theorem mass (C : Path.Catalog E) (w : V → Nat) (ir : ∀ v, ¬ E v v)
    (g : High E t) (hl : 2 ≤ ℓ) (i j : V × V) (T : Nat) :
    sumN (C.words i.1 (ℓ+1)) (fun x => if Path.ends (ℓ+1) i.2 j x then
      (coefficient x T ℓ).natAbs * wt w x (ℓ+1) else 0) ≤
    sumN (catalogue C t T ℓ i j) (fun z => cost w z.1 z.2.2) :=
  charge_traces C w ir g hl i j (catalogue_full C _ _ _ _ _)

end StageZero.Greedy

end


/-! ## PathReverse -/
section

/-!
Termwise reversal of open words. The same argument proves transpose
symmetry for all cutoff series and every simple-path matrix.
-/
namespace StageZero.Path
open Classical
variable {V : Type} {E : V → V → Prop} {x : Nat → V} {d T : Nat} {v : V}

noncomputable section

def back (d : Nat) (x : Nat → V) (r : Nat) := x (d-r)

theorem back_canon (d : Nat) (x : Nat → V) : canon d (back d x) = back d x := by
  funext r
  simp only [back, canon, show d - min r d = d-r by omega]

theorem back_invol (h : canon d x = x) : back d (back d x) = x := by
  refine Eq.trans ?_ h
  funext r
  rw [back, back, canon, show d-(d-r) = min r d by omega]

theorem back_weight (w : V → Nat) (d : Nat) (x : Nat → V) :
    wt w (back d x) d = wt w x d := by
  induction d with
  | zero => simp only [wt]
  | succ d ih =>
    by_cases hd : 0 < d
    · have shift : (fun r => back (d+1) x (1+r)) = back d x := by
        funext r
        simp only [back,show d+1-(1+r) = d-r by omega]
      have e := wt_concat w (back (d+1) x) (by decide : 0 < 1) hd
      rw [Nat.add_comm 1 d, wt_one, Nat.one_mul, shift, ih, back, Nat.add_sub_cancel] at e
      rw [e, wt_succ w x hd]
    · rw [show d = 0 by omega, wt_one, wt_one]

theorem back_valid (F : Frame E) (h : Valid E v d x) :
    Valid E (x d) d (back d x) := by
  refine ⟨?_, ?_, rfl⟩
  · intro i hi
    have w := h.1 (d-(i+1)) (by omega)
    rw [show d-(i+1)+1=d-i by omega] at w
    exact F.symm w
  · intro i hi
    have n := h.2.1 (d-(i+2)) (by omega)
    rw [show d-(i+2)+2=d-i by omega] at n
    exact Ne.symm n

theorem back_gap (h : Gap x d T) : Gap (back d x) d T := by
  intro a b hab hb eq
  have l := h (d-b) (d-a) (by omega) (by omega) eq.symm
  omega

private theorem inject {Y Z : Type} {ys : List Y} (nd : ys.Nodup)
    (zs : List Z) (f : Y → Nat) (g : Z → Nat) (a : Y → Z)
    (ok : ∀ y, y ∈ ys → f y ≠ 0 → a y ∈ zs ∧ f y ≤ g (a y))
    (inj : ∀ y, y ∈ ys → ∀ z, z ∈ ys → a y = a z → y = z) :
    sumN ys f ≤ sumN zs g := by
  have h := charge nd zs (fun _ => [()]) f (fun z _ => g z) a (fun _ => ())
    (fun y hy ny => ⟨(ok y hy ny).1, by simp, (ok y hy ny).2⟩)
    (fun y hy z hz he _ => inj y hy z hz he)
  simpa only [sn_cons, sn_nil, Nat.add_zero] using h

theorem legal_reverse_le (C : Catalog E) (F : Frame E) (T : Nat)
    (hd : 0 < d) (i j : V × V) :
    legal C F T d i j ≤ legal C F T d j.swap i.swap := by
  obtain ⟨v,a⟩ := i
  obtain ⟨b,w⟩ := j
  unfold legal
  simp only [Prod.swap]
  apply inject (C.nd v d) _ _ _ (back d)
  · intro x hx nz
    obtain ⟨val, _⟩ := (C.mem _ _ _).mp hx
    have h : ends d a (b,w) x ∧ Gap x d T :=
      Classical.byContradiction (fun h => nz (if_neg h))
    obtain ⟨hb,hw⟩ := Prod.mk.inj h.1.2
    have rev : ends d b (a,v) (back d x) := by
      refine ⟨hb,?_⟩
      rw [back,back, show d-(d-1)=1 by omega, Nat.sub_self, val.2.2, h.1.1]
    constructor
    · have good := back_valid F val
      rw [hw] at good
      exact (C.mem _ _ _).mpr ⟨good, back_canon _ _⟩
    · rw [if_pos h, if_pos ⟨rev, back_gap h.2⟩, back_weight]
      exact Nat.le_refl _
  · intro x hx y hy eq
    have g := congrArg (back d) eq
    rwa [back_invol ((C.mem _ _ _).mp hx).2, back_invol ((C.mem _ _ _).mp hy).2] at g

theorem legal_reverse (C : Catalog E) (F : Frame E) (T : Nat)
    (hd : 0 < d) (i j : V × V) :
    legal C F T d i j = legal C F T d j.swap i.swap :=
  Nat.le_antisymm (legal_reverse_le C F T hd i j)
    (legal_reverse_le C F T hd j.swap i.swap)

theorem J_reverse (C : Catalog E) (F : Frame E)
    (hd : 0 < d) (i j : V × V) :
    J C F d i j = J C F d j.swap i.swap := legal_reverse C F d hd i j

end
end StageZero.Path

end


/-! ## WordInverseEntry -/
section

/-!
# Endpoint sums of signed word coefficients

This is the scaled integer sum over all legal factorizations, by directed
edge endpoints. It has the sign of the formal inverse itself. Identification
with a matrix-series convolution is a separate task.
-/

namespace StageZero.WordInverse
open Classical Block
noncomputable section

variable {V : Type} {E : V → V → Prop} {ℓ T t : Nat}

def signedEntry (C : Path.Catalog E) (w : V → Nat) (T ℓ : Nat) (i j : V × V) : Int :=
  total (C.words i.1 (ℓ+1)) (fun x =>
    if Path.ends (ℓ+1) i.2 j x then weighted w x T ℓ else 0)

def entryMass (C : Path.Catalog E) (w : V → Nat) (T ℓ : Nat)
    (f : Int → Nat) (i j : V × V) : Nat :=
  sumN (C.words i.1 (ℓ+1)) (fun x =>
    if Path.ends (ℓ+1) i.2 j x then f (weighted w x T ℓ) else 0)

theorem signed_parts (C : Path.Catalog E) (w : V → Nat) (T ℓ : Nat) (i j : V × V) :
    signedEntry C w T ℓ i j =
      (entryMass C w T ℓ Int.toNat i j : Int) -
      (entryMass C w T ℓ (fun z => (-z).toNat) i j : Int) := by
  unfold signedEntry entryMass
  induction C.words i.1 (ℓ+1) with
  | nil => simp
  | cons x xs ih =>
    rw [total_cons,sn_cons,sn_cons,ih]
    split <;> simp only [Int.ofNat_add] <;> omega

private theorem abs_entry (C : Path.Catalog E) (w : V → Nat) (T ℓ : Nat) (i j : V × V) :
    (signedEntry C w T ℓ i j).natAbs ≤
    sumN (C.words i.1 (ℓ+1)) (fun x => if Path.ends (ℓ+1) i.2 j x then
      (coefficient x T ℓ).natAbs * wt w x (ℓ+1) else 0) := by
  unfold signedEntry
  induction C.words i.1 (ℓ+1) with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [total_cons,sn_cons]
    apply Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add _ ih)
    split
    · rw [weighted_eq,Int.natAbs_mul,Int.natAbs_ofNat]
      exact Nat.le_refl _
    · exact Nat.le_refl _

theorem signed_charge (C : Path.Catalog E) (w : V → Nat) (ir : ∀ v, ¬ E v v)
    (g : High E t) (hl : 2 ≤ ℓ) (i j : V × V) (T : Nat) :
    (signedEntry C w T ℓ i j).natAbs ≤
    sumN (Greedy.catalogue C t T ℓ i j) (fun z => Greedy.cost w z.1 z.2.2) :=
  Nat.le_trans (abs_entry C w T ℓ i j) (Greedy.mass C w ir g hl i j T)

theorem signed_initial (C : Path.Catalog E) (w : V → Nat) (ir : ∀ v, ¬ E v v)
    (g : High E t) (hl : 2 ≤ ℓ) (small : T ≤ t) (i j : V × V) :
    signedEntry C w T ℓ i j = 0 := by
  unfold signedEntry
  apply Eq.trans _ (show total (C.words i.1 (ℓ+1)) (fun _ => 0) = 0 by
    rw [total_const,Int.mul_zero])
  apply total_congr
  intro x hx
  obtain ⟨walk,nb,_⟩ := ((C.mem _ _ _).mp hx).1
  simp [weighted_eq,initial_zero ir g walk nb hl small]



private theorem transfer {Y Z : Type} {ys : List Y} (nd : ys.Nodup)
    (zs : List Z) (f : Y → Nat) (g : Z → Nat) (a : Y → Z)
    (ok : ∀ y, y ∈ ys → f y ≠ 0 → a y ∈ zs ∧ f y ≤ g (a y))
    (inj : ∀ y, y ∈ ys → ∀ z, z ∈ ys → a y = a z → y = z) :
    sumN ys f ≤ sumN zs g := by
  have h := charge nd zs (fun _ => [()]) f (fun z _ => g z) a (fun _ => ())
    (fun y hy ny => ⟨(ok y hy ny).1, by simp, (ok y hy ny).2⟩)
    (fun y hy z hz he _ => inj y hy z hz he)
  simpa only [sn_cons, sn_nil, Nat.add_zero] using h

private theorem reverse_le (C : Path.Catalog E) (F : Frame E) (w : V → Nat)
    (T ℓ : Nat) (f : Int → Nat) (i j : V × V) :
    entryMass C w T ℓ f i j ≤ entryMass C w T ℓ f j.swap i.swap := by
  obtain ⟨v,a⟩ := i
  obtain ⟨b,z⟩ := j
  unfold entryMass
  simp only [Prod.swap]
  apply transfer (C.nd v (ℓ+1)) _ _ _ (Path.back (ℓ+1))
  · intro x hx nz
    have val := ((C.mem _ _ _).mp hx).1
    have h : Path.ends (ℓ+1) a (b,z) x :=
      Classical.byContradiction (fun e => nz (if_neg e))
    obtain ⟨hb,hz⟩ := Prod.mk.inj h.2
    have rev : Path.ends (ℓ+1) b (a,v) (Path.back (ℓ+1) x) := by
      refine ⟨hb,?_⟩
      rw [Path.back,Path.back,show ℓ+1-(ℓ+1-1)=1 by omega,Nat.sub_self,val.2.2,h.1]
    constructor
    · have good := Path.back_valid F val
      rw [hz] at good
      exact (C.mem _ _ _).mpr ⟨good,Path.back_canon _ _⟩
    · rw [if_pos h,if_pos rev]
      exact Nat.le_of_eq (congrArg f (reverse_weighted w x T ℓ).symm)
  · intro x hx y hy eq
    have q := congrArg (Path.back (ℓ+1)) eq
    rwa [Path.back_invol ((C.mem _ _ _).mp hx).2,Path.back_invol ((C.mem _ _ _).mp hy).2] at q

theorem signed_reverse (C : Path.Catalog E) (F : Frame E) (w : V → Nat)
    (T ℓ : Nat) (i j : V × V) :
    signedEntry C w T ℓ i j = signedEntry C w T ℓ j.swap i.swap := by
  have r (f : Int → Nat) :
      entryMass C w T ℓ f i j = entryMass C w T ℓ f j.swap i.swap :=
    Nat.le_antisymm (reverse_le C F w T ℓ f i j) (reverse_le C F w T ℓ f j.swap i.swap)
  rw [signed_parts,signed_parts,r Int.toNat,r (fun z => (-z).toNat)]

end
end StageZero.WordInverse

end


/-! ## InvConv -/
section

/-!
Actual graph-series coefficients. The signed coefficient belongs to F⁻¹,
so the coefficients of I − F⁻¹ at positive order are its negatives.
The unit is projection onto the directed edges, not the identity on pairs.
-/

namespace StageZero.InvConv
open Classical Block WordInverse
noncomputable section

variable {V : Type} {E : V → V → Prop} {xs : List V}
    {T n p q : Nat}

def L (C : Path.Catalog E) (F : Frame E) (T n : Nat) (i j : V × V) : Int :=
  Path.legal C F T (n+1) i j

def proj (E : V → V → Prop) (i j : V × V) : Int :=
  if E i.1 i.2 ∧ i = j then 1 else 0

def A (C : Path.Catalog E) (F : Frame E) (T n : Nat) :=
  signedEntry C F.w T n

theorem kernel_supported (C : Path.Catalog E) (p : Nat) (g : (Nat → V) → Int)
    (i j : V × V) (non : ¬ (E i.1 i.2 ∧ E j.1 j.2)) : kernel C p g i j = 0 := by
  apply zero_total
  intro x hx
  apply if_neg
  rintro ⟨a,b⟩
  have val := ((C.mem _ _ _).mp hx).1
  have hi := val.1 0 (by omega)
  have hj := val.1 p (by omega)
  rw [val.2.2,a] at hi
  simp only [Nat.add_sub_cancel] at b
  apply non
  exact ⟨hi,by rw [← b]; exact hj⟩

theorem A_supported (C : Path.Catalog E) (F : Frame E) (T n : Nat)
    (i j : V × V) (non : ¬ (E i.1 i.2 ∧ E j.1 j.2)) : A C F T n i j = 0 :=
  kernel_supported C n (fun x => weighted F.w x T n) i j non

def keep (F : Frame E) (T q : Nat) (z : Nat → V) : Int :=
  if Gap z (q+1) T then (wt F.w z (q+1) : Int) else 0

theorem L_kernel (C : Path.Catalog E) (F : Frame E) (T q : Nat) :
    L C F T q = kernel C q (keep F T q) := by
  funext i j
  unfold L Path.legal kernel
  rw [Embed.cast_sumN]
  apply total_congr
  intro z _
  by_cases h : Path.ends (q+1) i.2 j z <;>
    by_cases ok : Gap z (q+1) T <;> simp [h,ok,keep]

theorem L_supported (C : Path.Catalog E) (F : Frame E) (T n : Nat)
    (i j : V × V) (non : ¬ (E i.1 i.2 ∧ E j.1 j.2)) : L C F T n i j = 0 := by
  rw [L_kernel]
  exact kernel_supported C n _ i j non

theorem weighted_first (w : V → Nat) (x : Nat → V) (T p : Nat) :
    weighted w (firstPart p x) T p = weighted w x T p := by
  have rev : reverseVertices (firstPart p x) p = reverseVertices x p := by
    funext i
    exact first_eq p x (Nat.sub_le _ _)
  rw [← reverse_weighted w (firstPart p x),rev,reverse_weighted]

theorem gap_last (x : Nat → V) (T p q : Nat) :
    Gap (lastPart p q x) (q+1) T ↔ Legal x T p (p+q) := by
  constructor
  · intro ok a b ha hab hb e
    have eq : lastPart p q x (a-p) = lastPart p q x (b-p) := by
      rw [last_eq p q x (by omega : a-p ≤ q+1),last_eq p q x (by omega : b-p ≤ q+1),
        Nat.add_sub_of_le ha,Nat.add_sub_of_le (by omega : p ≤ b),e]
    have := ok (a-p) (b-p) (by omega) (by omega) eq
    omega
  · intro ok a b hab hb e
    rw [last_eq p q x (by omega : a ≤ q+1),last_eq p q x hb] at e
    have := ok (p+a) (p+b) (by omega) (by omega) (by omega) e
    omega

def term (F : Frame E) (T n p : Nat) (x : Nat → V) : Int :=
  if Legal x T p n then weighted F.w x T p * wt F.w (fun r => x (p+r)) (n-p+1)
  else 0

theorem product_word (C : Path.Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (T : Nat) (hp : p ≤ n) (i j : V × V) :
    prod xs (A C F T p) (L C F T (n-p)) i j = kernel C n (term F T n p) i j := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_sub_cancel_left,L_kernel]
  change prod xs (kernel C p (fun x => weighted F.w x T p)) _ i j = _
  rw [← kernel_prod C nd all]
  apply congrArg (fun f => kernel C (p+q) f i j)
  funext x
  simp only [keep,term,weighted_first,gap_last,Nat.add_sub_cancel_left]
  rw [wt_congr (x := lastPart p q x) (y := fun r => x (p+r)) F.w
    (fun _ h => last_eq _ _ _ h)]
  split <;> simp

theorem kernel_partial (C : Path.Catalog E) (n m : Nat)
    (g : Nat → (Nat → V) → Int) (i j : V × V) :
    partialSum (fun p => kernel C n (g p) i j) m =
    kernel C n (fun x => partialSum (fun p => g p x) m) i j := by
  induction m with
  | zero =>
    change 0 = _
    symm
    apply zero_total
    intro x _
    split <;> rfl
  | succ m ih =>
    rw [partialSum_next,ih]
    unfold kernel
    rw [← total_add]
    apply total_congr
    intro x _
    simp only [partialSum_next]
    split <;> simp

theorem partial_eq {f g : Nat → Int} (m : Nat) (h : ∀ i, i < m → f i = g i) :
    partialSum f m = partialSum g m := by
  unfold partialSum
  rw [List.map_congr_left (fun _ hi => h _ (List.mem_range.mp hi))]

theorem inv_legal_pos (C : Path.Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (T : Nat) (hn : 0 < n) (i j : V × V) :
    A C F T n i j + partialSum (fun p =>
      prod xs (A C F T p) (L C F T (n-p)) i j) n = 0 := by
  rw [partial_eq (g := fun p => kernel C n (term F T n p) i j) n
    (fun _ h => product_word C F nd all T (Nat.le_of_lt h) i j),
    kernel_partial C n n (term F T n)]
  unfold A signedEntry kernel
  rw [← total_add]
  apply zero_total
  intro x _
  split
  · exact weighted_identity F.w x T hn
  · rfl

theorem A_eq_proj (C : Path.Catalog E) (F : Frame E) (T : Nat)
    (i j : V × V) : A C F T 0 i j = proj E i j := by
  by_cases he : E i.1 i.2
  · let u : Nat → V := fun r => if r = 0 then i.1 else i.2
    have val : Path.Valid E i.1 1 u := by
      refine ⟨?_,fun _ h => by omega,rfl⟩
      intro r hr
      rw [show r=0 by omega]
      exact he
    have mem := Path.canon_mem C val
    unfold A signedEntry
    rw [one_total (C.nd _ _) mem ?_]
    · have ok : Path.ends 1 i.2 j (canon 1 u) ↔ i = j := by
        change (i.2 = i.2 ∧ (i.1,i.2) = j) ↔ i = j
        simp
      simp only [ok,proj,he,true_and,weighted_eq,coefficient_zero,Nat.zero_add,wt_one,Int.one_mul]
      rfl
    · intro y hy ne
      apply if_neg
      intro eq
      apply ne
      apply Path.word_ext C hy mem
      intro r hr
      rcases (show r = 0 ∨ r = 1 by omega) with e|e <;> subst r
      · exact ((C.mem _ _ _).mp hy).1.2.2
      · exact eq.1
  · rw [A_supported C F T 0 i j (fun h => he h.1),proj,if_neg (fun h => he h.1)]

theorem L_eq_proj (C : Path.Catalog E) (F : Frame E) (T : Nat)
    (i j : V × V) : L C F T 0 i j = proj E i j := by
  rw [← A_eq_proj C F T,L_kernel]
  apply total_congr
  intro x hx
  have val := ((C.mem _ _ _).mp hx).1
  have ok := gap_of_girth F.ir (t := 2) (fun _ h cy => by have := cy.1; omega)
    val.1 val.2.1
  have g : Gap x 1 T := by
    intro a b hab hb eq
    have := ok a b hab hb eq
    omega
  simp only [keep,if_pos g,weighted_eq,coefficient_zero,Int.one_mul]

theorem prod_proj (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (M : V × V → V × V → Int)
    (supp : ∀ i j, ¬ E j.1 j.2 → M i j = 0) (i j : V × V) :
    prod xs M (proj E) i j = M i j := by
  unfold prod
  rw [one_total nd (all j.1) ?_,one_total nd (all j.2) ?_]
  · by_cases e : E j.1 j.2 <;> simp [proj,e]
    exact (supp i j e).symm
  · intro v _ ne
    rw [proj,if_neg (fun h => ne (congrArg Prod.snd h.2)),Int.mul_zero]
  · intro u _ ne
    apply zero_total
    intro v _
    rw [proj,if_neg (fun h => ne (congrArg Prod.fst h.2)),Int.mul_zero]

theorem inv_legal (C : Path.Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (T n : Nat) (i j : V × V) :
    partialSum (fun p => prod xs (A C F T p) (L C F T (n-p)) i j) (n+1) =
    if n = 0 then proj E i j else 0 := by
  rw [partialSum_next,Nat.sub_self,show L C F T 0 = proj E from
    funext (fun i => funext (L_eq_proj C F T i)),
    prod_proj nd all _ (fun a b ne => A_supported C F T n a b (fun h => ne h.2))]
  by_cases z : n = 0
  · subst n
    rw [A_eq_proj C F T,if_pos rfl]
    exact Int.zero_add _
  rw [if_neg z,Int.add_comm]
  exact inv_legal_pos C F nd all T (Nat.pos_of_ne_zero z) i j

theorem prod_reverse (C : Path.Catalog E) (F : Frame E) (xs : List V)
    (T p q : Nat) (i j : V × V) :
    prod xs (L C F T q) (A C F T p) i j =
    prod xs (A C F T p) (L C F T q) j.swap i.swap := by
  unfold prod A L
  rw [total_swap]
  apply total_congr
  intro u _
  apply total_congr
  intro v _
  rw [Path.legal_reverse C F T (Nat.succ_pos _) i (v,u),
    signed_reverse C F F.w T p (v,u) j,Int.mul_comm]
  rfl

theorem legal_inv (C : Path.Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (T n : Nat) (i j : V × V) :
    partialSum (fun p => prod xs (L C F T (n-p)) (A C F T p) i j) (n+1) =
    if n = 0 then proj E i j else 0 := by
  simp only [prod_reverse]
  rw [inv_legal C F nd all T n j.swap i.swap,
    ← A_eq_proj C F T,← A_eq_proj C F T i j]
  simp only [A,signed_reverse C F F.w T 0 i j]

end
end StageZero.InvConv

end


/-! ## TinyColumn -/
section

/-!
Every short incoming column contracts exponentially through half the
girth cutoff. For arbitrary later times the accrued gain survives by
contraction. This follows from the zero signed return term in (2)
through the initial window, with no uniqueness argument for paths.
-/
namespace StageZero.Path
open Scalar OrbitGraph
set_option exponentiation.threshold 70000
variable {V : Type} {E : V → V → Prop} {xs : List V} {F : Frame E}
    {d t : Nat} {A : mat (V × V)}

noncomputable section

theorem tiny_energy (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (g : High E t) (s : Test F) (d : Nat) :
    2^min d (t/2) * OrbitGraph.energy F xs (Embed.incoming s) d ≤
      F.D^(2*d) * StageZero.energy (F.nbr s.v) s.u := by
  induction d with
  | zero =>
    rw [Embed.incoming_energy nd all, Nat.zero_min, Nat.pow_zero, Nat.mul_zero,
      Nat.pow_zero]
    exact Nat.le_refl _
  | succ d ih =>
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_right_comm]
    by_cases h : d+1 ≤ t/2
    · have step := equation_two F nd all (Embed.incoming s) d
      dsimp only at step
      rw [Embed.cross_zero nd all s g (by omega : 2*d+2 ≤ t), Int.natAbs_zero,
        Nat.mul_zero, Nat.add_zero] at step
      rw [Nat.min_eq_left h, Nat.pow_succ, Nat.mul_assoc]
      rw [Nat.min_eq_left (by omega : d ≤ t/2)] at ih
      exact Nat.le_trans (Nat.mul_le_mul_left _ step.1)
        (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_right _ ih))
    · rw [Nat.min_eq_right (by omega : t/2 ≤ d+1)]
      rw [Nat.min_eq_right (by omega : t/2 ≤ d)] at ih
      exact Nat.le_trans (Nat.mul_le_mul_left _ (contraction F nd all _ _))
        (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_right _ ih))

/-- A rectangular norm bound with the factor 2^min(d,t/2)
    applied to squared output energy. -/
def Tiny (F : Frame E) (xs : List V) (A : mat (V × V)) (d t : Nat) :=
  ∀ v u, 2^min d (t/2) * output F xs A v u ≤
    F.D^(2*d) * StageZero.energy (F.nbr v) u

theorem tiny_of_le (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (g : High E t) (h : ∀ i j, A i j ≤ matPow xs (stepP E F.w) d i j) :
    Tiny F xs A d t := by
  intro v u
  by_cases hz : StageZero.energy (F.nbr v) u = 0
  · rw [output_zero F xs A v u hz, Nat.mul_zero]
    exact Nat.zero_le _
  let s : Test F := ⟨v,u,Nat.pos_of_ne_zero hz⟩
  have m := output_mono F xs h s.v s.u
  rw [output_power F xs s] at m
  exact Nat.le_trans (Nat.mul_le_mul_left _ m) (tiny_energy F nd all g s d)

theorem tiny_power (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (g : High E t) (d : Nat) : Tiny F xs (matPow xs (stepP E F.w) d) d t :=
  tiny_of_le F nd all g (fun _ _ => Nat.le_refl _)

/-- The relaxed increment matrix P J_d I_v includes the first turn.
    The entrywise domination and the tiny bound hold for every d ≥ 1. -/
theorem tiny_prepend (C : Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (g : High E t) (hd : 0 < d) :
    Tiny F xs (prepend F xs (J C F d)) d t := by
  have h := prepend_le F xs _ (d-1) (J_le_power C F nd all hd)
  rw [show d-1+1=d by omega] at h
  exact tiny_of_le F nd all g h

theorem tiny_J (C : Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (g : High E t) (hd : 0 < d) :
    Tiny F xs (J C F d) (d-1) t :=
  tiny_of_le F nd all g (J_le_power C F nd all hd)

end
end StageZero.Path

end


/-! ## ForwardColumn -/
section

/-!
A natural-number version of transposing a nonnegative rectangular
operator. L and R bound the squared norm, clearing all denominators.
The forward action multiplies a row vector by the increment matrix.
-/
namespace StageZero.Path
open Block
variable {V : Type} {E : V → V → Prop} {xs : List V} {F : Frame E}
    {d t L R : Nat} {A : mat (V × V)}

noncomputable section

def onEdges (F : Frame E) (xs : List V) (f : V × V → Nat) :=
  sumN xs (fun a => sumN (F.nbr a) (fun b => f (a,b)))

def edgeEnergy (F : Frame E) (xs : List V) (f : V × V → Nat) :=
  onEdges F xs (fun i => f i * f i)

def forward (F : Frame E) (xs : List V) (A : mat (V × V))
    (v : V) (x : V × V → Nat) (b : V) :=
  onEdges F xs (fun i => x i * A i (b,v))

def Rect (F : Frame E) (xs : List V) (A : mat (V × V)) (L R : Nat) :=
  ∀ v u, L * output F xs A v u ≤ R * StageZero.energy (F.nbr v) u

theorem rect_of_bound (h : ColumnBound F xs A d L R) :
    Rect F xs A (L*L) ((R*F.D^d)*(R*F.D^d)) := h

theorem rect_of_tiny (h : Tiny F xs A d t) :
    Rect F xs A (2^min d (t/2)) (F.D^(2*d)) := h

theorem onEdges_flip (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (f : V × V → Nat) :
    onEdges F xs (fun i => f i.swap) = onEdges F xs f := by
  have h := swap_iso F nd all (fun i => (f i : Int)) (fun _ => 1)
  simp only [edgeDot, dot, Int.mul_one] at h
  apply Int.ofNat_inj.mp
  simp only [onEdges, Embed.cast_sumN]
  exact h

theorem onEdges_swap (F : Frame E) (xs : List V) {W : Type} (ys : List W)
    (f : V × V → W → Nat) :
    onEdges F xs (fun i => sumN ys (f i)) = sumN ys (fun y => onEdges F xs (fun i => f i y)) := by
  unfold onEdges
  rw [sn_swap ys xs]
  apply sn_congr
  intro v _
  exact sn_swap _ _ _

theorem edge_cauchy (F : Frame E) (xs : List V) (x y : V × V → Nat) :
    onEdges F xs (fun i => x i * y i) * onEdges F xs (fun i => x i * y i) ≤
      edgeEnergy F xs x * edgeEnergy F xs y := by
  apply Int.ofNat_le.mp
  simp only [edgeEnergy, onEdges, Embed.cast_sumN, Int.ofNat_mul]
  exact OrbitGraph.edge_cauchy F xs (fun i => (x i : Int)) (fun i => (y i : Int))

theorem transpose_dot (F : Frame E) (xs : List V) (A : mat (V × V)) (v : V)
    (x : V × V → Nat) (u : V → Nat) :
    sumN (F.nbr v) (fun b => forward F xs A v x b * u b) =
      onEdges F xs (fun i => x i * run F A v u i) := by
  unfold forward run onEdges
  simp only [← sn_mul, ← mul_sn, Nat.mul_assoc]
  rw [sn_swap (F.nbr v) xs]
  apply sn_congr
  intro y _
  exact sn_swap _ _ _

theorem Rect.transpose (h : Rect F xs A L R) (v : V) (x : V × V → Nat) :
    L * StageZero.energy (F.nbr v) (forward F xs A v x) ≤ R * edgeEnergy F xs x := by
  let y := forward F xs A v x
  let e := StageZero.energy (F.nbr v) y
  have g : e*e ≤ edgeEnergy F xs x * output F xs A v y := by
    have k := edge_cauchy F xs x (run F A v y)
    rw [← transpose_dot] at k
    exact k
  by_cases he : e = 0
  · change L * e ≤ _
    rw [he, Nat.mul_zero]
    exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero he)
  calc
    _ = L * (e*e) := Nat.mul_assoc _ _ _
    _ ≤ L * (edgeEnergy F xs x * output F xs A v y) := Nat.mul_le_mul_left _ g
    _ = edgeEnergy F xs x * (L * output F xs A v y) := Nat.mul_left_comm _ _ _
    _ ≤ edgeEnergy F xs x * (R * e) := Nat.mul_le_mul_left _ (h v y)
    _ = _ := by ac_rfl

end
end StageZero.Path

end


/-! ## GlueUpper -/
section

/-!
Upper gluing at an arbitrary shared edge of a legal open word.
All tests imposed on each piece survive restriction. The converse
can fail, since a short loop can straddle the join. The only
overlap is a directed edge, so no weight is lost or repeated.
-/
namespace StageZero.Path
open Classical Block InvConv
noncomputable section
variable {V : Type} {E : V → V → Prop} {xs : List V} {F : Frame E}
  {C : Catalog E} {T p q : Nat}

theorem keep_shared (F : Frame E) (T p q : Nat) (x : Nat → V) :
    keep F T (p+q) x ≤
    keep F T p (firstPart p x) * keep F T q (lastPart p q x) := by
  by_cases g : Gap x (p+q+1) T
  · have a : Gap (firstPart p x) (p+1) T := by
      intro u v uv hi eq
      rw [first_eq p x (by omega : u ≤ p+1),first_eq p x hi] at eq
      exact g u v uv (by omega) eq
    have b : Gap (lastPart p q x) (q+1) T :=
      (gap_last x T p q).mpr (fun u v _ uv hi eq => g u v uv hi eq)
    have wt₁ := wt_congr (x := firstPart p x) (y := x) (k := p+1) F.w
      (fun _ h => first_eq _ _ h)
    have wt₂ := wt_congr (x := lastPart p q x) (y := fun r => x (p+r)) (k := q+1) F.w
      (fun _ h => last_eq _ _ _ h)
    have h := WordInverse.shared_edge F.w x (Nat.le_add_right p q)
    rw [Nat.add_sub_cancel_left] at h
    simp only [keep,if_pos g,if_pos a,if_pos b,wt₁,wt₂,← Int.ofNat_mul,h,Int.le_refl]
  · have pos (y : Nat → V) (j : Nat) : 0 ≤ keep F T j y := by
      unfold keep
      split <;> omega
    rw [keep,if_neg g]
    exact Int.mul_nonneg (pos _ _) (pos _ _)

theorem glue_shared_pairs (C : Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (T p q : Nat) (i j : V × V) :
    legal C F T (p+q+1) i j ≤ sumN xs (fun a => sumN xs (fun b =>
      legal C F T (p+1) i (a,b) * legal C F T (q+1) (a,b) j)) := by
  apply Int.ofNat_le.mp
  simp only [Embed.cast_sumN,Int.ofNat_mul]
  change L C F T (p+q) i j ≤ prod xs (L C F T p) (L C F T q) i j
  rw [L_kernel,L_kernel,L_kernel,← kernel_prod C nd all]
  apply total_le
  intro x _
  split
  · exact keep_shared F T p q x
  · exact Int.le_refl _

theorem onEdges_eq_pairs (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (f : V × V → Nat) (h : ∀ a b, ¬E a b → f (a,b) = 0) :
    onEdges F xs f = sumN xs (fun a => sumN xs (fun b => f (a,b))) := by
  apply sn_congr
  intro a _
  apply Int.ofNat_inj.mp
  rw [Embed.cast_sumN,Embed.cast_sumN,← total_nbr F nd all]
  apply total_congr
  intro b _
  split
  · rfl
  · next ne => simp [h _ _ ne]

theorem glue_shared (C : Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (T p q : Nat) (i j : V × V) :
    legal C F T (p+q+1) i j ≤ onEdges F xs (fun z =>
      legal C F T (p+1) i z * legal C F T (q+1) z j) := by
  rw [onEdges_eq_pairs F nd all _ (by
    intro a b ne
    have hh := L_supported C F T q (a,b) j (fun h => ne h.1)
    rw [show legal C F T (q+1) (a,b) j = 0 from Int.ofNat_inj.mp hh,Nat.mul_zero])]
  exact glue_shared_pairs C F nd all T p q i j

theorem legal_step (C : Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (T : Nat) (i j : V × V) :
    legal C F T 2 i j ≤ stepP E F.w i j := by
  refine Nat.le_trans (legal_le_power C F nd all T (by decide : 0 < 2) i j) ?_
  apply Nat.le_of_eq
  change matPow xs (stepP E F.w) 1 i j = _
  apply Int.ofNat_inj.mp
  simp only [matPow, Embed.cast_sumN, Int.ofNat_mul]
  rw [one_total nd (all j.1) ?_,one_total nd (all j.2) ?_]
  · simp
  · intro v _ ne
    rw [if_neg (fun h => ne (congrArg Prod.snd h))]
    simp
  · intro u _ ne
    apply zero_total
    intro v _
    rw [if_neg (fun h => ne (congrArg Prod.fst h))]
    simp

theorem legal_prepend (C : Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (T q : Nat) (i j : V × V) :
    legal C F T (q+2) i j ≤ prepend F xs (legal C F T (q+1)) i j := by
  rw [show q+2=1+q+1 by omega]
  refine Nat.le_trans (glue_shared_pairs C F nd all T 1 q i j) ?_
  apply sn_le
  intro a _
  apply sn_le
  intro b _
  exact Nat.mul_le_mul_right _ (legal_step C F nd all T _ _)

theorem glue_turn (C : Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (T p q : Nat) (i j : V × V) :
    legal C F T (p+q+2) i j ≤ onEdges F xs (fun z =>
      legal C F T (p+1) i z * prepend F xs (legal C F T (q+1)) z j) := by
  rw [show p+q+2=p+(q+1)+1 by omega]
  refine Nat.le_trans (glue_shared C F nd all T p (q+1) i j) ?_
  apply sn_le
  intro a _
  apply sn_le
  intro b _
  exact Nat.mul_le_mul_left _ (legal_prepend C F nd all T q _ _)

theorem run_prepend (F : Frame E) (xs : List V) (A : mat (V × V))
    (v : V) (u : V → Nat) (i : V × V) :
    (run F (prepend F xs A) v u i : Int) =
      OrbitGraph.step F xs (fun z => (run F A v u z : Int)) i := by
  simp only [run, prepend, OrbitGraph.step,applyPair,Embed.cast_sumN,Int.ofNat_mul,
    ← total_mul,← mul_total,Int.mul_assoc]
  rw [total_swap]
  apply total_congr
  intro a _
  exact total_swap _ _ _

end
end StageZero.Path

end


/-! ## GlueUpperRadius -/
section

/-!
Projecting upper gluing at a fixed vertex, with no closing turn.
The left half transposes by word reversal. An optional middle turn
costs at most the common denominator.
-/
namespace StageZero.Path
open Block LegalRec
noncomputable section
variable {V : Type} {E : V → V → Prop} {xs : List V} {F : Frame E}
  {C : Catalog E} {T p q L R U W : Nat} {A : mat (V × V)}

theorem prepend_contraction (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (A : mat (V × V)) (v : V) (u : V → Nat) :
    output F xs (prepend F xs A) v u ≤ F.D^2 * output F xs A v u := by
  let x := fun i => (run F A v u i : Int)
  apply Int.ofNat_le.mp
  simp only [output,StageZero.energy,Embed.cast_sumN,Nat.pow_two,Int.ofNat_mul,
    run_prepend]
  exact (equation_one F nd all x).2

theorem ColumnBound.prepend_bound (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (h : ColumnBound F xs A q L R) :
    ColumnBound F xs (prepend F xs A) (q+1) L R := by
  intro v u
  refine Nat.le_trans (Nat.mul_le_mul_left _ (prepend_contraction F nd all A v u)) ?_
  rw [Nat.mul_left_comm]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (h v u)) (Nat.le_of_eq ?_)
  rw [Nat.pow_succ F.D q, Nat.pow_two]
  ac_rfl

theorem column_step_down (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (h : ColumnBound F xs (legal C F T (q+1)) q L R) :
    ColumnBound F xs (legal C F T (q+2)) (q+1) L R := by
  intro v u
  exact Nat.le_trans (Nat.mul_le_mul_left _ (output_mono F xs
    (legal_prepend C F nd all T q) v u)) (h.prepend_bound nd all v u)

theorem glue_action (C : Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (T p q : Nat) (v : V) (u : V → Nat) (a : V) :
    act (F.nbr v) (fun a b => legal C F T (p+q+1) (v,a) (b,v)) u a ≤
      forward F xs (legal C F T (p+1)) v
        (fun i => run F (legal C F T (q+1)) v u i.swap) a := by
  unfold forward
  rw [← onEdges_flip F nd all]
  simp only [Prod.swap_swap]
  unfold run act
  simp only [← sn_mul]
  rw [onEdges_swap]
  apply sn_le
  intro b _
  have h := Nat.mul_le_mul_right (u b) (glue_shared C F nd all T p q (v,a) (b,v))
  refine Nat.le_trans h ?_
  simp only [onEdges,← sn_mul]
  apply sn_le
  intro y _
  apply sn_le
  intro z _
  rw [legal_reverse C F T (Nat.succ_pos p) (v,a) (y,z)]
  exact Nat.le_of_eq (by simp only [Prod.swap]; ac_rfl)

theorem glue_squared (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (l : Rect F xs (legal C F T (p+1)) L R)
    (r : Rect F xs (legal C F T (q+1)) U W) (v : V) (u : V → Nat) :
    (L*U)*StageZero.energy (F.nbr v)
      (act (F.nbr v) (fun a b => legal C F T (p+q+1) (v,a) (b,v)) u) ≤
      (R*W)*StageZero.energy (F.nbr v) u := by
  have m := EuclidNat.energy_mono (xs := F.nbr v)
    (fun a _ => glue_action C F nd all T p q v u a)
  have e := l.transpose v (fun i => run F (legal C F T (q+1)) v u i.swap)
  simp only [edgeEnergy,onEdges_flip F nd all] at e
  have flip := onEdges_flip F nd all
    (fun i => run F (legal C F T (q+1)) v u i * run F (legal C F T (q+1)) v u i)
  rw [flip] at e
  rw [Nat.mul_comm L U,Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ m) e)) ?_
  rw [Nat.mul_left_comm,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (r v u)

theorem glue_radius_shared (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (l : ColumnBound F xs (legal C F T (p+1)) p L R)
    (r : ColumnBound F xs (legal C F T (q+1)) q U W) :
    (legalRadius C F xs all T (p+q+1)).upper (L*U) (R*W) := by
  intro v u
  have b := glue_squared nd all (rect_of_bound l) (rect_of_bound r) v u
  change L*U*(L*U)*_ ≤ R*W*F.D^(p+q+1-1)*(R*W*F.D^(p+q+1-1))*_
  rw [Nat.add_sub_cancel,Nat.pow_add]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans b (Nat.le_of_eq (by ac_rfl)))

theorem glue_radius_turn (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (l : ColumnBound F xs (legal C F T (p+1)) p L R)
    (r : ColumnBound F xs (legal C F T (q+1)) q U W) :
    (legalRadius C F xs all T (p+q+2)).upper (L*U) (R*W) := by
  rw [show p+q+2 = p+(q+1)+1 by omega]
  exact glue_radius_shared nd all l (column_step_down nd all r)

end
end StageZero.Path

end


/-! ## LegalRecColumns -/
section

/-!
Gluing two legal columns supplies every earlier term of Equation (5).
A short-cycle budget at a previous rate is sufficient. The bound scales
quadratically in the incoming column estimate.
-/
namespace StageZero.LegalRec
open NNcut
noncomputable section
set_option maxHeartbeats 1500000

variable {V : Type} {E : V → V → Prop} {xs : List V} {F : Frame E}
    {C : Path.Catalog E} {T t N A B z d X Y : Nat}

def Short (r : Nat → NNcut) (T A B : Nat) : Prop :=
  ∃ (M : Nat) (w : Nat → Nat), 0 < M ∧
    1000000 * sumN (List.range T) (fun i => (i+1)*w i) ≤ M ∧
    ∀ i, i < T → (r (i+1)).upper (M*B^i) (w i*A^i)

theorem small_sum (w : Nat → Nat) (T : Nat) :
    sumN (small T) (fun q => (q-1)*w (q-1)) ≤
    sumN (List.range T) (fun i => (i+1)*w i) := by
  unfold small
  rw [sn_filter]
  induction T with
  | zero => simp [show List.range 1 = [0] by decide]
  | succ T ih =>
    rw [List.range_succ,sn_append]
    conv =>
      rhs
      rw [List.range_succ,sn_append]
    apply Nat.add_le_add ih
    simp only [sn_cons,sn_nil,Nat.add_zero,decide_eq_true_eq,Nat.add_sub_cancel]
    split
    · exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    · exact Nat.zero_le _

theorem Short.budget {r : Nat → NNcut} (h : Short r T A B) :
    SmallBudget r T A B := by
  obtain ⟨M,w,hm,cost,s⟩ := h
  refine ⟨M,w,hm,?_,?_⟩
  · have := small_sum w T
    omega
  · intro q hq
    have := mem_small.mp hq
    have b := s (q-1) (by omega)
    rwa [show q-1+1=q by omega] at b

theorem Short.advance {r : Nat → NNcut} (h : Short r T A B)
    (hB : 0 < B) (hd : 0 < d) (comp : A*d ≤ z*B) :
    SmallBudget r T z d := h.budget.mono hB hd comp

theorem column_envelope (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (h : ∀ j, t ≤ j → j ≤ N →
      Path.ColumnBound F xs (Path.legal C F (2*t) (j+1)) j (Y*d^j) (X*z^j)) :
    Envelope (legalRadius C F xs all (2*t)) (2*t) (2*N) (X*X) (Y*Y) z d := by
  intro j hj hu
  let p := (j-1)/2
  let q := j-1-p
  have eq : p+q+1=j := by unfold q p; omega
  have g := Path.glue_radius_shared nd all
    (h p (by unfold p; omega) (by unfold p; omega))
    (h q (by unfold q p; omega) (by unfold q p; omega))
  rw [eq] at g
  rw [show j-1=p+q by omega,Nat.pow_add,Nat.pow_add]
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using g

theorem column_terminal (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (ht : 1 ≤ t) (hn : 2*t < N)
    (hy : 0 < Y) (hd : 0 < d) (large : 999*d ≤ 1000*z)
    (budget : 16*(2*N)*(2*N)*(X*X) ≤ Y*Y)
    (sm : SmallBudget (Path.simpleRadius F xs all) (2*t) z d)
    (h : ∀ j, t ≤ j → j ≤ N →
      Path.ColumnBound F xs (Path.legal C F (2*t) (j+1)) j (Y*d^j) (X*z^j))
    (absent : ¬ Cycle E (2*N)) :
    (legalRadius C F xs all (2*t) (2*N)).upper
      (4*(Y*Y*d^(2*N-1))) (3*(X*X*z^(2*N-1))) :=
  window_upper F C all (by omega) (by omega) (Nat.mul_pos hy hy) hd large budget sm
    (column_envelope nd all h) absent

end
end StageZero.LegalRec

end


/-! ## LowConflict -/
section

/-!
Sharper final comparison for the lower-girth stages.
The legal-return recurrence is unchanged. A squared placement budget
and the simple-cycle budget each pay at most 1/16. The two-step cost
is at most 11/20 when z/d ≥ .986, so their sum is below 7/10.
-/
namespace StageZero.Low
open LegalRec NNcut
noncomputable section
set_option maxHeartbeats 1500000
variable {V : Type} {E : V → V → Prop} {xs : List V}
    {T k p q A B x y m n L d : Nat}

theorem charge_70 (a : Nat → Nat)
    (sh : a (k-2) * (10*d) ≤ 11*m*L)
    (sm : 16*(sumN (small T) (fun q => (q-1)*a (k-q)*a q)*d) ≤ m*(L*L))
    (lo : 16*(sumN (lengths T k) (fun q => (q+1)*a (k-q)*a q)*d) ≤ m*(L*L)) :
    num T k L a * (10*d) ≤ 7*m*(2*L*L) := by
  have g : 10*(L*a (k-2)*d) ≤ 11*(m*(L*L)) := by
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left L sh
  unfold num
  rw [Nat.mul_comm 10 d,← Nat.mul_assoc,Nat.add_mul _ _ d,Nat.add_mul _ _ d,Nat.mul_assoc 2 _ d,
    Nat.mul_assoc 2 _ d,show 7*m*(2*L*L)=14*(m*(L*L)) by rw [show 14=7*2 by decide]; ac_rfl]
  omega

private theorem penultimate {X : NNcut} (hk : 4 < k)
    (hy : 0 < y) (hB : 0 < B) (large : 986*B ≤ 1000*A)
    (h : X.upper (y*B^(k-2-1)) (x*A^(k-2-1))) :
    X.upper (10*(y*B^(k-1))) (11*(x*A^(k-1))) := by
  have sq := Nat.pow_le_pow_left large 2
  rw [Nat.mul_pow,Nat.mul_pow] at sq
  have g : 10*B^2 ≤ 11*A^2 := by omega
  apply NNcut.mono _ (Nat.mul_pos hy (Nat.pow_pos hB))
    (Nat.mul_pos (by decide) (Nat.mul_pos hy (Nat.pow_pos hB))) _ h
  rw [show k-1=k-2-1+2 by omega,Nat.pow_add,Nat.pow_add]
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
    Nat.mul_le_mul_left (x*y*A^(k-2-1)*B^(k-2-1)) g

private theorem pair {X Y : NNcut} (hp : 0 < p) (hq : 0 < q) (len : p+q=k)
    (hy : 0 < y) (hn : 0 < n) (hB : 0 < B) (large : 986*B ≤ 1000*A)
    (hx : X.upper (y*B^(p-1)) (x*A^(p-1)))
    (hz : Y.upper (n*B^(q-1)) (m*A^(q-1))) :
    (mul X Y).upper (n*(y*B^(k-1))) (2*m*(x*A^(k-1))) := by
  have lx := Nat.mul_pos hy (Nat.pow_pos (n := p-1) hB)
  have ly := Nat.mul_pos hn (Nat.pow_pos (n := q-1) hB)
  apply NNcut.mono _ (Nat.mul_pos lx ly) (Nat.mul_pos hn (Nat.mul_pos hy (Nat.pow_pos hB)))
    _ (mul_upper lx ly hx hz)
  rw [show k-1=p-1+(q-1)+1 by omega,Nat.pow_succ,Nat.pow_succ,Nat.pow_add,Nat.pow_add]
  have g : B ≤ 2*A := by omega
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
    Nat.mul_le_mul_left (x*y*m*n*A^(p-1)*A^(q-1)*B^(p-1)*B^(q-1)) g

theorem envelope_upper (r : Nat → NNcut)
    (ht : 2 ≤ T) (hk : 2*T < k)
    (hy : 0 < y) (hB : 0 < B) (large : 986*B ≤ 1000*A)
    (budget : 16*k*k*x ≤ y) (sm : SmallBudget r T A B)
    (h : Envelope r T k x y A B) :
    (rhs T k r).upper (10*(y*B^(k-1))) (7*(x*A^(k-1))) := by
  obtain ⟨W,w,hw,cost,s⟩ := sm
  have hD := Nat.mul_pos hy (Nat.pow_pos (n := k-1) hB)
  apply lower_test _ _ _ (Nat.mul_pos (by decide) hD)
  intro l hl
  apply charge_70
  · exact (r (k-2)).grid_lower hl (Nat.mul_pos (by decide) hD)
      (penultimate (by omega) hy hB large (h _ (by omega) (by omega)))
  · have wgt : 16*sumN (small T) (fun q => (q-1)*(2*w (q-1))) ≤ W := by
      have e : sumN (small T) (fun q => (q-1)*(2*w (q-1))) =
          2*sumN (small T) (fun q => (q-1)*w (q-1)) := by
        rw [← mul_sn]
        exact sn_congr fun _ _ => by ac_rfl
      rw [e]; omega
    apply aggregate (a := fun j => (r j).grid l hl-1) (k := k) (w := fun q => 2*w (q-1)) hw wgt
    intro q hq
    have := mem_small.mp hq
    exact low_product _ _ hl (Nat.mul_pos hw hD)
      (pair (p := k-q) (q := q) (by omega) (by omega) (by omega)
        hy hw hB large (h _ (by omega) (by omega)) (s q hq))
  · have wgt : 16*sumN (lengths T k) (fun q => (q+1)*(2*x)) ≤ y := by
      have cmp := count_with_error k T ht hk
      rw [sn_mul,lengths_sum]
      calc
        _ = 16*(2*slots T (k-(T+1)))*x := by ac_rfl
        _ ≤ 16*(k*k)*x :=
          Nat.mul_le_mul_right x (Nat.mul_le_mul_left 16 (by omega))
        _ ≤ y := by rwa [← Nat.mul_assoc]
    apply aggregate (a := fun j => (r j).grid l hl-1) (k := k) (w := fun _ => 2*x) hy wgt
    intro q hq
    have := len_mem.mp hq
    exact low_product _ _ hl (Nat.mul_pos hy hD)
      (pair (p := k-q) (q := q) (by omega) (by omega) (by omega)
        hy hy hB large (h _ (by omega) (by omega)) (h _ (by omega) (by omega)))

theorem window_upper (F : Frame E) (P : Path.Catalog E)
    (all : ∀ v, v ∈ xs) (ht : 2 ≤ T) (hk : 2*T < k)
    (hy : 0 < y) (hB : 0 < B) (large : 986*B ≤ 1000*A)
    (budget : 16*k*k*x ≤ y)
    (sm : SmallBudget (Path.simpleRadius F xs all) T A B)
    (h : Envelope (legalRadius P F xs all T) T k x y A B)
    (absent : ¬ Cycle E k) :
    (legalRadius P F xs all T k).upper (10*(y*B^(k-1))) (7*(x*A^(k-1))) := by
  apply equation_five F P all ht hk absent (Nat.mul_pos (by decide) (Nat.mul_pos hy (Nat.pow_pos hB)))
  apply envelope_upper _ ht hk hy hB large budget
  · obtain ⟨W,w,hw,cost,s⟩ := sm
    refine ⟨W,w,hw,cost,?_⟩
    intro q hq
    rw [mixed,if_pos (mem_small.mp hq).2]
    exact s q hq
  · intro j hj hu
    rw [mixed,if_neg (Nat.not_le_of_lt hj)]
    exact h j hj hu

variable {F : Frame E} {C : Path.Catalog E} {t N z X Y : Nat}

def Short (r : Nat → NNcut) (T A B : Nat) : Prop :=
  ∃ (M : Nat) (w : Nat → Nat), 0 < M ∧
    80 * sumN (List.range T) (fun i => (i+1)*w i) ≤ M ∧
    ∀ i, i < T → (r (i+1)).upper (M*B^i) (w i*A^i)

theorem Short.budget {r : Nat → NNcut} (h : Short r T A B) :
    SmallBudget r T A B := by
  obtain ⟨M,w,hm,cost,s⟩ := h
  refine ⟨M,w,hm,?_,?_⟩
  · have := small_sum w T
    omega
  · intro q hq
    have := mem_small.mp hq
    have b := s (q-1) (by omega)
    rwa [show q-1+1=q by omega] at b

theorem Short.advance {r : Nat → NNcut} (h : Short r T A B)
    (hB : 0 < B) (hd : 0 < d) (comp : A*d ≤ z*B) :
    SmallBudget r T z d := h.budget.mono hB hd comp

theorem column_terminal (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (ht : 1 ≤ t) (hn : 2*t < N)
    (hy : 0 < Y) (hd : 0 < d) (large : 986*d ≤ 1000*z)
    (budget : 16*(2*N)*(2*N)*(X*X) ≤ Y*Y)
    (sm : SmallBudget (Path.simpleRadius F xs all) (2*t) z d)
    (h : ∀ j, t ≤ j → j ≤ N →
      Path.ColumnBound F xs (Path.legal C F (2*t) (j+1)) j (Y*d^j) (X*z^j))
    (absent : ¬ Cycle E (2*N)) :
    (legalRadius C F xs all (2*t) (2*N)).upper
      (10*(Y*Y*d^(2*N-1))) (7*(X*X*z^(2*N-1))) :=
  window_upper F C all (by omega) (by omega) (Nat.mul_pos hy hy) hd large budget sm
    (column_envelope nd all h) absent

end
end StageZero.Low

end


/-! ## Seam -/
section

/-!
Finite inverse recurrence. B l encodes a signed matrix coefficient of
positive index l. The bracket is [v,w] = vᵀ R w. The proof uses the
bracket identity only for B l with l positive. It allows a different
initial vector on either side and makes no commutativity assumption
between coefficients. No norm estimates or analytic series enter.
-/
namespace StageZero.Seam
variable {V : Type}

def sum {X : Type} [Zero X] [Add X] : Nat → (Nat → X) → X
  | 0, _ => 0
  | n+1, f => f n + sum n f

theorem congr {X : Type} [Zero X] [Add X] {n : Nat}
    {f g : Nat → X} (h : ∀ i, i < n → f i = g i) : sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum,sum,h n (by omega),ih (fun u hu => h u (by omega))]

theorem plus (n : Nat) (f g : Nat → Int) :
    sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum,sum,sum,ih]; omega

variable [Zero V] [Add V]

structure System (V : Type) [Zero V] [Add V] where
  B : Nat → V → V
  form : V → V → Int
  zeroL : ∀ x, form 0 x = 0
  zeroR : ∀ x, form x 0 = 0
  addL : ∀ x y z, form (x+y) z = form x z + form y z
  addR : ∀ x y z, form x (y+z) = form x y + form x z
  adj : ∀ l, 0 < l → ∀ x y, form (B l x) y = form x (B l y)

namespace System
variable (A : System V) (X Y : Nat → V)

def Evolves (Z : Nat → V) :=
  ∀ n, Z (n+1) = sum (n+1) (fun i => A.B (n+1-i) (Z i))

def atom (i j k : Nat) := A.form (X i) (A.B k (Y j))
def across (p q : Nat) : Int :=
  sum p (fun i => sum q (fun j => A.atom X Y i j (p-i+(q-j))))

def cut (p q : Nat) : Int := A.form (X p) (Y q) + A.across X Y p q

theorem sumL (x : Nat → V) (y : V) (n : Nat) :
    A.form (sum n x) y = sum n (fun i => A.form (x i) y) := by
  induction n with
  | zero => exact A.zeroL y
  | succ n ih => rw [sum,sum,A.addL,ih]

theorem sumR (x : V) (y : Nat → V) (n : Nat) :
    A.form x (sum n y) = sum n (fun i => A.form x (y i)) := by
  induction n with
  | zero => exact A.zeroR x
  | succ n ih => rw [sum,sum,A.addR,ih]

theorem left (hx : A.Evolves X) (p q : Nat) :
    A.form (X (p+1)) (Y q) =
    A.atom X Y p q 1 + sum p (fun i => A.atom X Y i q (p+1-i)) := by
  rw [hx,A.sumL,sum,Nat.add_sub_cancel_left,A.adj 1 (by decide)]
  apply congrArg (fun z => A.atom X Y p q 1 + z)
  apply congr
  intro i hi
  exact A.adj _ (by omega) _ _

theorem right (hy : A.Evolves Y) (p q : Nat) :
    A.form (X p) (Y (q+1)) =
    A.atom X Y p q 1 + sum q (fun j => A.atom X Y p j (q+1-j)) := by
  rw [hy,A.sumR,sum,Nat.add_sub_cancel_left]
  rfl

theorem slide (hx : A.Evolves X) (hy : A.Evolves Y) (p q : Nat) :
    A.cut X Y (p+1) q = A.cut X Y p (q+1) := by
  have h : A.across X Y (p+1) q =
      sum q (fun j => A.atom X Y p j (q+1-j)) +
      sum p (fun i => sum q (fun j => A.atom X Y i j (p+1-i+(q-j)))) := by
    rw [across,sum]
    apply congrArg (fun z => z + _)
    apply congr
    intro j hj
    rw [show p+1-p+(q-j)=q+1-j by omega]
  have k : A.across X Y p (q+1) =
      sum p (fun i => A.atom X Y i q (p+1-i)) +
      sum p (fun i => sum q (fun j => A.atom X Y i j (p+1-i+(q-j)))) := by
    rw [across,← plus]
    apply congr
    intro i hi
    rw [sum,show p-i+(q+1-q)=p+1-i by omega]
    apply congrArg (fun z => _ + z)
    apply congr
    intro j hj
    rw [show p-i+(q+1-j) = p+1-i+(q-j) by omega]
  rw [cut,cut,A.left X Y hx,A.right X Y hy,h,k]
  omega

/-- The correction at the cut involves only coefficients of order ≥ 2. -/
theorem identity (hx : A.Evolves X) (hy : A.Evolves Y) (p q : Nat) :
    A.form (X 0) (Y (p+q)) =
    A.form (X p) (Y q) + A.across X Y p q := by
  change _ = A.cut X Y p q
  induction p generalizing q with
  | zero => rw [Nat.zero_add,cut,across,sum,Int.add_zero]
  | succ p ih =>
    rw [A.slide X Y hx hy,Nat.succ_add,Nat.add_succ]
    exact ih (q+1)

def solution (x : V) : Nat → V
  | 0 => x
  | n+1 => sum (n+1) fun i =>
      if h : i < n+1 then A.B (n+1-i) (solution x i) else 0

theorem solution_rec (x : V) : A.Evolves (A.solution x) := by
  intro n
  rw [solution]
  apply congr
  intro i hi
  rw [dif_pos hi]

theorem solution_unique (hx : A.Evolves X) (n : Nat) :
    X n = A.solution (X 0) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [solution]
    | succ n =>
      rw [hx,A.solution_rec (X 0) n]
      apply congr
      intro i hi
      rw [ih i hi]

theorem inverse_cut (x y : V) (p q : Nat) :
    A.form x (A.solution y (p+q)) =
    A.form (A.solution x p) (A.solution y q) + A.across (A.solution x) (A.solution y) p q := by
  have h := A.identity _ _ (A.solution_rec x) (A.solution_rec y) p q
  rwa [solution] at h

end System

/-- A single nonzero B₂, so the crossing contribution is indispensable. -/
def skip : System Int where
  B l x := if l = 2 then x else 0
  form x y := x*y
  zeroL := Int.zero_mul
  zeroR := Int.mul_zero
  addL := Int.add_mul
  addR := Int.mul_add
  adj := by
    intro l _ x y
    by_cases h : l = 2 <;> simp [h]

theorem crossing_needed :
    skip.form 1 (skip.solution 1 2) = 1 ∧
    skip.form (skip.solution 1 1) (skip.solution 1 1) = 0 ∧
    skip.across (skip.solution 1) (skip.solution 1) 1 1 = 1 := by
  simp [System.across,System.atom,System.solution,sum,skip]

end StageZero.Seam

end


/-! ## InvConvRec -/
section

/-!
Coefficient orientations and signs for the graph recurrence, including
the identity and nonbacktracking terms of the inverse. All entries
are scaled by D to the power of their order.
-/

namespace StageZero.InvConv
open Classical Block WordInverse
noncomputable section

variable {V : Type} {E : V → V → Prop} {xs : List V}

def B (C : Path.Catalog E) (F : Frame E) (T n : Nat) (i j : V × V) : Int :=
  if n = 0 then 0 else -A C F T n i j

theorem B_supported (C : Path.Catalog E) (F : Frame E) (T n : Nat)
    (i j : V × V) (non : ¬ (E i.1 i.2 ∧ E j.1 j.2)) : B C F T n i j = 0 := by
  simp [B,A_supported C F T n i j non]

theorem B_reverse (C : Path.Catalog E) (F : Frame E) (T n : Nat)
    (i j : V × V) : B C F T n i j = B C F T n j.swap i.swap := by
  unfold B A
  rw [signed_reverse C F F.w T n i j]

theorem B_one (C : Path.Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (T : Nat) (i j : V × V) :
    B C F T 1 i j = (stepP E F.w i j : Int) := by
  by_cases he : E i.1 i.2
  · have h : B C F T 1 i j = (Path.full C F.w 2 i j : Int) := by
      unfold B A signedEntry Path.full
      rw [if_neg (by decide : ¬1=0),Embed.cast_sumN]
      have neg (l : List (Nat → V)) (f : (Nat → V) → Int) :
          -total l f = total l (fun x => -f x) := by
        induction l with
        | nil => rfl
        | cons x l ih => rw [total_cons,total_cons,Int.neg_add,ih]
      rw [neg]
      apply total_congr
      intro x hx
      have val := ((C.mem _ _ _).mp hx).1
      have eq := coefficient_one F.ir val.1 val.2.1 (Nat.le_refl 1) T
      rw [weighted_eq,eq]
      change -(if Path.ends 2 i.2 j x then -1 * (wt F.w x 2 : Int) else 0) = _
      split <;> simp
    rw [h,Path.full_eq C F.w xs nd all (by decide : 0 < 2) he]
    change (matPow xs (stepP E F.w) 1 i j : Int) = _
    simp only [matPow, Embed.cast_sumN, Int.ofNat_mul]
    rw [one_total nd (all j.1) ?_,one_total nd (all j.2) ?_]
    · simp
    · intro v _ ne
      rw [if_neg (fun h => ne (congrArg Prod.snd h))]
      simp
    · intro u _ ne
      apply zero_total
      intro v _
      rw [if_neg (fun h => ne (congrArg Prod.fst h))]
      simp
  · rw [B_supported C F T 1 i j (fun h => he h.1)]
    simp [stepP,he]

theorem B_initial (C : Path.Catalog E) (F : Frame E) {t T n : Nat}
    (g : High E t) (ht : T ≤ t) (hn : 2 ≤ n) (i j : V × V) :
    B C F T n i j = 0 := by
  simp [B,A,signed_initial C F.w F.ir g hn ht]

theorem proj_prod (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (M : V × V → V × V → Int)
    (supp : ∀ i j, ¬ E i.1 i.2 → M i j = 0) (i j : V × V) :
    prod xs (proj E) M i j = M i j := by
  unfold prod
  rw [one_total nd (all i.1) ?_,one_total nd (all i.2) ?_]
  · by_cases e : E i.1 i.2 <;> simp [proj,e]
    exact (supp i j e).symm
  · intro v _ ne
    rw [proj,if_neg (fun h => ne (congrArg Prod.snd h.2.symm)),Int.zero_mul]
  · intro u _ ne
    apply zero_total
    intro v _
    rw [proj,if_neg (fun h => ne (congrArg Prod.fst h.2.symm)),Int.zero_mul]

theorem sum_next (n : Nat) (f : Nat → Int) :
    Seam.sum (n+1) f = f n + Seam.sum n f := by rw [Seam.sum]

theorem partial_flip (n : Nat) (f : Nat → Int) :
    partialSum f (n+1) = Seam.sum (n+1) (fun i => f (n-i)) := by
  induction n generalizing f with
  | zero => rw [partialSum_next,Seam.sum]; change 0 + f 0 = f 0 + 0; omega
  | succ n ih =>
    have front : partialSum f (n+1+1) = f 0 + partialSum (fun i => f (i+1)) (n+1) := by
      unfold partialSum
      rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
      rfl
    rw [front,ih,sum_next (n+1),Nat.sub_self]
    apply congrArg (fun z => f 0 + z)
    apply Seam.congr
    intro i hi
    rw [show n-i+1=n+1-i by omega]

theorem total_neg (xs : List V) (f : V → Int) :
    total xs (fun i => -f i) = -total xs f := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [total_cons,ih,total_cons,Int.neg_add]

theorem sum_neg (n : Nat) (f : Nat → Int) :
    Seam.sum n (fun i => -f i) = -Seam.sum n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Seam.sum,ih,Seam.sum,Int.neg_add]

theorem legal_recurrence (C : Path.Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (T n : Nat) (i j : V × V) :
    L C F T (n+1) i j = Seam.sum (n+1) (fun r =>
      prod xs (B C F T (n+1-r)) (L C F T r) i j) := by
  have eq := inv_legal C F nd all T (n+1) i j
  rw [partial_flip,sum_next (n+1),Nat.sub_self,Nat.sub_zero,if_neg (Nat.succ_ne_zero n),
    show A C F T 0 = proj E from funext (fun a => funext (A_eq_proj C F T a)),
    proj_prod nd all _ (fun a b ne => L_supported C F T (n+1) a b (fun h => ne h.1))] at eq
  have aux {a b : Int} (h : a+b=0) : a = -b := by omega
  apply Eq.trans (aux eq)
  rw [← sum_neg]
  apply Seam.congr
  intro r hr
  rw [show n+1-(n+1-r)=r by omega]
  simp only [prod,B,if_neg (show ¬n+1-r=0 by omega),Int.neg_mul,total_neg]

end
end StageZero.InvConv

end


/-! ## GlueEnergyBase -/
section

/-!
Converting a legal matrix product, tested at a root, into the corresponding
edge-vector pairing. The vector at the root is arbitrary and nonnegative.
-/

namespace StageZero.Glue
open Classical Block InvConv
variable {V : Type} {E : V → V → Prop} {xs : List V}
noncomputable section

def test (F : Frame E) (v : V) (u : V → Nat) (M : V × V → V × V → Int) :=
  total (F.nbr v) fun a => (u a : Int) * total (F.nbr v) (fun b => M (v,a) (b,v) * (u b : Int))

theorem test_prod (C : Path.Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (T j : Nat) (v : V) (u : V → Nat)
    (M : V × V → V × V → Int) :
    test F v u (prod xs (L C F T j) M) =
      total xs (fun a => total (F.nbr a) (fun b =>
        (Path.run F (Path.legal C F T (j+1)) v u (a,b) : Int) *
        total (F.nbr v) (fun d => M (b,a) (d,v) * (u d : Int)))) := by
  let R := fun a b => total (F.nbr v) (fun d => M (b,a) (d,v) * (u d : Int))
  have h (w : V) : total (F.nbr v) (fun d => prod xs (L C F T j) M (v,w) (d,v) * (u d : Int)) =
      total xs (fun a => total xs (fun b => L C F T j (v,w) (b,a) * R a b)) := by
    unfold prod R
    simp only [← total_mul,← mul_total, Int.mul_assoc]
    rw [total_swap (F.nbr v) xs]
    conv =>
      rhs
      rw [total_swap]
    apply total_congr
    intro k _
    rw [total_swap]
  unfold test
  conv =>
    lhs
    simp only [h,← mul_total]
  rw [total_swap (F.nbr v) xs]
  apply total_congr
  intro a _
  rw [total_swap (F.nbr v) xs,← total_nbr F nd all]
  apply total_congr
  intro b _
  by_cases e : E a b
  · rw [if_pos e]
    unfold Path.run
    rw [Embed.cast_sumN,← total_mul]
    apply total_congr
    intro w _
    unfold L
    rw [Path.legal_reverse C F T (by omega : 0 < j+1) (v,w) (b,a),Int.ofNat_mul]
    change (u w : Int) * (↑(Path.legal C F T (j+1) (a,b) (w,v)) * R a b) =
      ↑(Path.legal C F T (j+1) (a,b) (w,v)) * (u w : Int) * R a b
    ac_rfl
  · rw [if_neg e]
    apply zero_total
    intro w _
    rw [L_supported C F T j (v,w) (b,a) (fun g => e (F.symm g.2)),Int.zero_mul,Int.mul_zero]

theorem test_mono (F : Frame E) (v : V) (u : V → Nat)
    {M N : V × V → V × V → Int} (h : ∀ i j, M i j ≤ N i j) :
    test F v u M ≤ test F v u N :=
  total_le (fun a _ => Int.mul_le_mul_of_nonneg_left
    (total_le (fun b _ => Int.mul_le_mul_of_nonneg_right (h _ _) (Int.ofNat_nonneg (u b))))
    (Int.ofNat_nonneg (u a)))

theorem test_plus (F : Frame E) (v : V) (u : V → Nat)
    (M N : V × V → V × V → Int) :
    test F v u (fun i j => M i j + N i j) = test F v u M + test F v u N := by
  simp only [test,Int.mul_add,Int.add_mul,total_add]

theorem test_sum {X : Type} (F : Frame E) (v : V) (u : V → Nat)
    (ys : List X) (M : X → V × V → V × V → Int) :
    test F v u (fun i j => total ys (fun a => M a i j)) = total ys (fun a => test F v u (M a)) := by
  induction ys with
  | nil => simp [test,total_const]
  | cons a ys ih => simp only [total_cons,test_plus,ih]

end
end StageZero.Glue

end


/-! ## GlueLowerBase -/
section

/-!
A crossing cycle has directed first and last edges. Unfold its rooted
return block into the ordered-pair space. There is no closing turn at
the cycle root. The adjacent pieces share the two boundary edges.
-/
namespace StageZero.InvConv
open Classical Block WordInverse
noncomputable section

variable {V : Type} {E : V → V → Prop} {xs : List V}

def simple (D : StageZero.Catalog E) (F : Frame E) (p : Nat) (i k : V × V) : Int :=
  if i.1 = k.2 then (Path.simpleRet D F p i.1 i.2 k.1 : Int) else 0

def Loop (x : Nat → V) (p : Nat) : Prop :=
  x 0 = x p ∧ 3 ≤ p ∧ ∀ a b, a < b → b < p → x a ≠ x b

def loopWt (F : Frame E) (q : Nat) (x : Nat → V) : Int :=
  if Loop x (q+1) then (wt F.w x (q+1) : Int) else 0

theorem closed_sum (C : Path.Catalog E) (D : StageZero.Catalog E) (v : V)
    (p : Nat) (f : (Nat → V) → Int) :
    total (D.words v p) f =
      total (C.words v p) (fun x => if x 0 = x p then f x else 0) := by
  have mem (x : Nat → V) : x ∈ D.words v p ↔ x ∈ C.words v p ∧ x 0 = x p := by
    rw [D.mem,C.mem]
    unfold StageZero.Valid Path.Valid
    constructor
    · exact fun ⟨⟨w,n,r,e⟩,c⟩ => ⟨⟨⟨w,n,r⟩,c⟩,r.trans e.symm⟩
    · exact fun ⟨⟨⟨w,n,r⟩,c⟩,e⟩ => ⟨⟨w,n,r,e.symm.trans r⟩,c⟩
  let t := fun x y => if x = y then f y else 0
  have h : total (D.words v p) f =
      total (D.words v p) (fun x => total (C.words v p) (t x)) := by
    apply total_congr
    intro x hx
    rw [one_total (C.nd _ _) ((mem _).mp hx).1 (fun _ _ ne => if_neg (Ne.symm ne))]
    exact (if_pos rfl).symm
  rw [h,total_swap]
  apply total_congr
  intro y hy
  by_cases cy : y 0 = y p
  · rw [if_pos cy,one_total (D.nd _ _) ((mem y).mpr ⟨hy,cy⟩) ?_]
    · exact if_pos rfl
    · intro x _ ne
      exact if_neg ne
  · rw [if_neg cy]
    apply zero_total
    intro x hx
    apply if_neg
    intro e
    subst x
    exact cy ((mem y).mp hx).2

theorem simple_kernel (C : Path.Catalog E) (D : StageZero.Catalog E) (F : Frame E)
    (q : Nat) : simple D F (q+1) = kernel C q (loopWt F q) := by
  funext i k
  unfold simple Path.simpleRet kernel
  rw [Embed.cast_sumN,closed_sum C D]
  by_cases edge : i.1 = k.2
  · rw [if_pos edge]
    apply total_congr
    intro x hx
    have root := ((C.mem _ _ _).mp hx).1.2.2
    simp only [loopWt,Loop,Path.ends,Prod.mk.injEq,entry,root,edge]
    by_cases close : x (q+1) = k.2
    · obtain ⟨a,b⟩ := k
      rw [close]
      simp only [Prod.mk.injEq,and_true,true_and,ite_true]
      split <;> split <;> simp_all
    · simp [close,Ne.symm close]
  · rw [if_neg edge]
    symm
    apply zero_total
    intro x hx
    have root := ((C.mem _ _ _).mp hx).1.2.2
    split
    · next e =>
      apply if_neg
      intro bad
      exact edge (root.symm.trans (bad.1.trans (congrArg Prod.snd e.2)))
    · rfl

theorem B_kernel (C : Path.Catalog E) (F : Frame E) (T : Nat) :
    B C F T 1 = kernel C 1 (fun x => (wt F.w x 2 : Int)) := by
  funext i j
  unfold B A signedEntry kernel
  rw [if_neg (by decide : ¬1=0),← total_neg]
  apply total_congr
  intro x hx
  have v := ((C.mem _ _ _).mp hx).1
  rw [weighted_eq,coefficient_one F.ir v.1 v.2.1 (Nat.le_refl 1) T]
  split <;> simp

theorem triple_kernel (C : Path.Catalog E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (p q r : Nat) (g h f : (Nat → V) → Int) (i k : V × V) :
    prod xs (kernel C p g) (prod xs (kernel C q h) (kernel C r f)) i k =
      kernel C (p+(q+r)) (fun x =>
        g (firstPart p x) * (h (lastPart p q x) * f (lastPart (p+q) r x))) i k := by
  have inner : prod xs (kernel C q h) (kernel C r f) =
      kernel C (q+r) (fun z => h (firstPart q z) * f (lastPart q r z)) :=
    funext (fun a => funext (fun b => (kernel_prod C nd all q r h f a b).symm))
  rw [inner,← kernel_prod C nd all]
  apply congrArg (fun t => kernel C (p+(q+r)) t i k)
  funext x
  have mid : firstPart q (lastPart p (q+r) x) = lastPart p q x := by
    funext a
    exact last_eq p (q+r) x (Nat.le_trans (Nat.min_le_right a (q+1)) (by omega))
  have fin : lastPart q r (lastPart p (q+r) x) = lastPart (p+q) r x := by
    funext a
    have h := Nat.min_le_right a (r+1)
    change lastPart p (q+r) x (q+min a (r+1)) = x (p+q+min a (r+1))
    rw [last_eq p (q+r) x (by omega : q+min a (r+1) ≤ q+r+1),Nat.add_assoc]
  rw [mid,fin]

theorem triple_wt (w : V → Nat) (p q r : Nat) (x : Nat → V) :
    (wt w (firstPart p x) (p+1) : Int) *
    ((wt w (lastPart p q x) (q+1) : Int) * wt w (lastPart (p+q) r x) (r+1)) =
    (wt w x (p+(q+r)+1) : Int) := by
  rw [wt_congr (x := firstPart p x) (y := x) w (fun _ h => first_eq _ _ h),
    wt_congr (x := lastPart p q x) (y := fun a => x (p+a)) w (fun _ h => last_eq _ _ _ h),
    wt_congr (x := lastPart (p+q) r x) (y := fun a => x (p+q+a)) w (fun _ h => last_eq _ _ _ h)]
  have a := shared_edge w x (show p ≤ p+q by omega)
  have b := shared_edge w x (show p+q ≤ p+q+r by omega)
  rw [Nat.add_sub_cancel_left] at a b
  rw [← Int.ofNat_mul,← Int.ofNat_mul,← Nat.mul_assoc,a,b,Nat.add_assoc p q r]

end
end StageZero.InvConv

end


/-! ## GlueLowerWord -/
section

/-!
If two legal halves meet in a turn but the complete word is illegal,
a minimal forbidden interval crosses the turn. Both outside fragments
remain legal when the first and last edges of the interval are kept.
Indices j and k count transitions in the two halves. Excesses r and s
above one edge on either side give cycle length r+s+2.
-/
namespace StageZero.InvConv
open Classical Block WordInverse
noncomputable section

variable {V : Type} {E : V → V → Prop} {x : Nat → V} {j k r s T : Nat}

theorem gap_first (x : Nat → V) (T p : Nat) :
    Gap (firstPart p x) (p+1) T ↔ Legal x T 0 p := by
  constructor
  · intro h a b _ hab hb e
    apply h a b hab hb
    rw [first_eq p x (by omega : a ≤ p+1),first_eq p x hb,e]
  · intro h a b hab hb e
    rw [first_eq p x (by omega : a ≤ p+1),first_eq p x hb] at e
    exact h a b (Nat.zero_le _) hab hb e

theorem local_loop {p q : Nat} (F : Frame E) (w : Walk E x (j+(1+k)+1))
    (nb : NB x (j+(1+k)+1)) (hl : p+q ≤ j+(1+k)) (m : Minimal x T p (p+q)) :
    Loop (lastPart p q x) (q+1) := by
  refine ⟨?_,?_,?_⟩
  · rw [last_eq p q x (by omega : 0 ≤ q+1),last_eq p q x (Nat.le_refl _)]
    exact m.1.2.2
  · have h := (m.cycle F.ir w nb hl).1
    omega
  · intro a b ab bq
    rw [last_eq p q x (by omega : a ≤ q+1),last_eq p q x (by omega : b ≤ q+1)]
    exact m.simple _ _ (by omega) (by omega) (by omega)

theorem crossing (F : Frame E) (w : Walk E x (j+(1+k)+1)) (nb : NB x (j+(1+k)+1))
    (left : Gap (firstPart j x) (j+1) T)
    (right : Gap (lastPart (j+1) k x) (k+1) T)
    (bad : ¬Gap x (j+(1+k)+1) T) :
    ∃ r s, r ≤ j ∧ s ≤ k ∧ r+s+2 ≤ T ∧
      Gap (firstPart (j-r) x) (j-r+1) T ∧
      Loop (lastPart (j-r) (r+s+1) x) (r+s+2) ∧
      Gap (lastPart (j-r+(r+s+1)) (k-s) x) (k-s+1) T := by
  rw [gap_first] at left
  rw [gap_last] at right
  have ng : ¬Legal x T 0 (j+(1+k)) :=
    fun h => bad (fun a b ab hb eq => h a b (Nat.zero_le _) ab hb eq)
  obtain ⟨a,b,_,hb,m⟩ := minimal_inside ng
  have aa : a ≤ j := Nat.le_of_not_lt (fun ge => right.excludes ge (by omega) m.1)
  have bb : j < b := Nat.lt_of_not_ge (fun le => left.excludes (Nat.zero_le _) le m.1)
  have short := m.1.2.1
  let r := j-a
  let s := b-(j+1)
  have ea : j-r = a := by unfold r; omega
  have eb : j-r+(r+s+1) = b := by unfold r s; omega
  have end' : j-r+(r+s+1)+(k-s) = j+1+k := by unfold r s; omega
  have len : r+s+2 ≤ T := by unfold r s; omega
  refine ⟨r,s,by unfold r; omega,by unfold s; omega,len,?_,?_,?_⟩
  · rw [gap_first]
    exact left.sub (Nat.le_refl _) (Nat.sub_le _ _)
  · exact local_loop F w nb (by omega : j-r+(r+s+1) ≤ j+(1+k)) (by rw [eb,ea]; exact m)
  · rw [gap_last,end']
    exact right.sub (by omega) (Nat.le_refl _)

def inputWt (F : Frame E) (T j k : Nat) (x : Nat → V) : Int :=
  keep F T j (firstPart j x) *
    ((wt F.w (lastPart j 1 x) 2 : Int) * keep F T k (lastPart (j+1) k x))

def errWt (F : Frame E) (T j k r s : Nat) (x : Nat → V) : Int :=
  if r+s+2 ≤ T then
    keep F T (j-r) (firstPart (j-r) x) *
    (loopWt F (r+s+1) (lastPart (j-r) (r+s+1) x) *
      keep F T (k-s) (lastPart (j-r+(r+s+1)) (k-s) x))
  else 0

theorem keep_pos (F : Frame E) (T p : Nat) (x : Nat → V) : 0 ≤ keep F T p x := by
  unfold keep
  split <;> omega

theorem errWt_pos (F : Frame E) (T j k r s : Nat) (x : Nat → V) :
    0 ≤ errWt F T j k r s x := by
  unfold errWt
  split
  · apply Int.mul_nonneg (keep_pos _ _ _ _)
    apply Int.mul_nonneg _ (keep_pos _ _ _ _)
    unfold loopWt
    split <;> omega
  · exact Int.le_refl _

theorem pos_total {Y : Type} (ys : List Y) {f : Y → Int} (h : ∀ y, 0 ≤ f y) :
    0 ≤ total ys f := by
  have e := total_le (xs := ys) (x := fun _ => 0) (y := f) (fun y _ => h y)
  rwa [total_const,Int.mul_zero] at e

theorem unit_total {Y : Type} {ys : List Y} {f : Y → Int} (h : ∀ y, 0 ≤ f y)
    {y : Y} (hy : y ∈ ys) : f y ≤ total ys f := by
  induction ys with
  | nil => simp at hy
  | cons a ys ih =>
    rw [total_cons]
    rcases List.mem_cons.mp hy with e|mem
    · subst a
      have := pos_total ys h
      omega
    · have := ih mem
      have := h a
      omega

theorem glue_word (F : Frame E) (w : Walk E x (j+(1+k)+1))
    (nb : NB x (j+(1+k)+1)) (T : Nat) :
    inputWt F T j k x ≤ keep F T (j+(1+k)) x +
    total (List.range (j+1)) (fun r => total (List.range (k+1)) (fun s => errWt F T j k r s x)) := by
  have hn := pos_total (List.range (j+1)) (fun r =>
    pos_total (List.range (k+1)) (fun s => errWt_pos F T j k r s x))
  have hp := keep_pos F T (j+(1+k)) x
  by_cases l : Gap (firstPart j x) (j+1) T
  · by_cases h : Gap (lastPart (j+1) k x) (k+1) T
    · have inp : inputWt F T j k x = (wt F.w x (j+(1+k)+1) : Int) := by
        simp only [inputWt,keep,if_pos l,if_pos h]
        exact triple_wt F.w j 1 k x
      by_cases ok : Gap x (j+(1+k)+1) T
      · rw [inp,keep,if_pos ok]
        omega
      obtain ⟨r,s,hr,hs,len,ga,cy,gb⟩ := crossing F w nb l h ok
      have err : errWt F T j k r s x = (wt F.w x (j+(1+k)+1) : Int) := by
        unfold errWt
        rw [if_pos len,keep,if_pos ga,loopWt,if_pos cy,keep,if_pos gb]
        rw [triple_wt F.w (j-r) (r+s+1) (k-s) x,
          show j-r+(r+s+1+(k-s)) = j+(1+k) by omega]
      have a := unit_total (fun u =>
        pos_total (List.range (k+1)) (fun v => errWt_pos F T j k u v x))
        (List.mem_range.mpr (show r < j+1 by omega))
      have b := unit_total (fun v => errWt_pos F T j k r v x)
        (List.mem_range.mpr (show s < k+1 by omega))
      omega
    · have z : inputWt F T j k x = 0 := by simp [inputWt,keep,h]
      omega
  · have z : inputWt F T j k x = 0 := by simp [inputWt,keep,l]
    omega

end
end StageZero.InvConv

end


/-! ## GlueLower -/
section

/-!
Entrywise positive gluing. Each failed join is charged to at least one
short crossing simple cycle. The two outer fragments include the shared
edges, which pays every turn exactly once and no phantom closing turn.
-/
namespace StageZero.InvConv
open Classical Block
noncomputable section

variable {V Y : Type} {E : V → V → Prop} {xs : List V}

theorem kernel_total (C : Path.Catalog E) (n : Nat) (ys : List Y)
    (f : Y → (Nat → V) → Int) (i k : V × V) :
    kernel C n (fun x => total ys (fun y => f y x)) i k =
      total ys (fun y => kernel C n (f y) i k) := by
  unfold kernel
  rw [total_swap ys (C.words i.1 (n+1))]
  apply total_congr
  intro x _
  by_cases h : Path.ends (n+1) i.2 k x
  · simp only [if_pos h]
  · simp only [if_neg h,total_const,Int.mul_zero]

theorem kernel_add (C : Path.Catalog E) (n : Nat)
    (f g : (Nat → V) → Int) (i k : V × V) :
    kernel C n (fun x => f x + g x) i k = kernel C n f i k + kernel C n g i k := by
  unfold kernel
  rw [← total_add]
  apply total_congr
  intro x _
  split <;> simp

theorem err_kernel (C : Path.Catalog E) (D : StageZero.Catalog E) (F : Frame E)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (T j k r s : Nat) (hr : r ≤ j) (hs : s ≤ k)
    (i z : V × V) :
    kernel C (j+(1+k)) (errWt F T j k r s) i z =
      if r+s+2 ≤ T then
        prod xs (L C F T (j-r)) (prod xs (simple D F (r+s+2)) (L C F T (k-s))) i z
      else 0 := by
  by_cases len : r+s+2 ≤ T
  · rw [if_pos len,L_kernel,L_kernel,simple_kernel C D F (r+s+1),triple_kernel C nd all,
      show j-r+(r+s+1+(k-s)) = j+(1+k) by omega]
    apply congrArg (fun h => kernel C (j+(1+k)) h i z)
    funext x
    exact if_pos len
  · rw [if_neg len]
    apply zero_total
    intro x _
    simp [errWt,len]

theorem glue_lower_unequal (C : Path.Catalog E) (D : StageZero.Catalog E) (F : Frame E)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (T j k : Nat) (i z : V × V) :
    prod xs (L C F T j) (prod xs (B C F T 1) (L C F T k)) i z ≤
      L C F T (j+(1+k)) i z +
        total (List.range (j+1)) (fun r => total (List.range (k+1)) (fun s =>
          if r+s+2 ≤ T then
            prod xs (L C F T (j-r)) (prod xs (simple D F (r+s+2)) (L C F T (k-s))) i z
          else 0)) := by
  have ht : prod xs (L C F T j) (prod xs (B C F T 1) (L C F T k)) i z =
      kernel C (j+(1+k)) (inputWt F T j k) i z := by
    simp only [L_kernel,B_kernel,triple_kernel C nd all]
    rfl
  rw [ht]
  let errs := fun x => total (List.range (j+1)) (fun r =>
    total (List.range (k+1)) (fun s => errWt F T j k r s x))
  apply Int.le_trans (b := kernel C (j+(1+k))
    (fun x => keep F T (j+(1+k)) x + errs x) i z)
  · apply total_le
    intro x hx
    have val := ((C.mem _ _ _).mp hx).1
    split
    · exact glue_word F val.1 val.2.1 T
    · exact Int.le_refl _
  · apply (show ∀ {u v : Int}, u = v → u ≤ v from fun h => Int.le_trans (Int.le_refl _) (h ▸ Int.le_refl _))
    rw [kernel_add,L_kernel]
    apply congrArg (fun a => kernel C (j+(1+k)) (keep F T (j+(1+k))) i z + a)
    unfold errs
    rw [kernel_total]
    apply total_congr
    intro r hr
    rw [kernel_total]
    apply total_congr
    intro s hs
    exact err_kernel C D F nd all T j k r s
      (Nat.le_of_lt_succ (List.mem_range.mp hr)) (Nat.le_of_lt_succ (List.mem_range.mp hs)) i z

theorem glue_lower (C : Path.Catalog E) (D : StageZero.Catalog E) (F : Frame E)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (T j : Nat) (i k : V × V) :
    prod xs (L C F T j) (prod xs (B C F T 1) (L C F T j)) i k ≤
      L C F T (2*j+1) i k +
        total (List.range (j+1)) (fun r => total (List.range (j+1)) (fun s =>
          if r+s+2 ≤ T then
            prod xs (L C F T (j-r)) (prod xs (simple D F (r+s+2)) (L C F T (j-s))) i k
          else 0)) := by
  rw [show 2*j+1=j+(1+j) by omega]
  exact glue_lower_unequal C D F nd all T j j i k

end
end StageZero.InvConv

end


/-! ## GlueEnergy -/
section

/-!
The signed block estimate applied to a nonnegative legal walk at any
cutoff. Pushing the walk one step can only discard paths. The mixed
product on the right keeps both independent legal pieces, including the
turn between them and excluding a closing turn at the root.
-/
namespace StageZero.Glue
open Classical Block InvConv
noncomputable section
variable {V : Type} {E : V → V → Prop} {xs : List V}

theorem test_turn (C : Path.Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (T p q : Nat) (v : V) (u : V → Nat) :
    test F v u (prod xs (L C F T p) (prod xs (B C F T 1) (L C F T q))) =
      edgeDot F xs (fun i => (Path.run F (Path.legal C F T (p+1)) v u i : Int))
        (applyPair xs (outgoing F)
          (fun i => (Path.run F (Path.legal C F T (q+1)) v u i : Int))) := by
  rw [test_prod C F nd all]
  apply total_congr
  intro a _
  apply total_congr
  intro b _
  apply congrArg (fun t => (Path.run F (Path.legal C F T (p+1)) v u (a,b) : Int)*t)
  have h := Path.run_prepend F xs (Path.legal C F T (q+1)) v u (b,a)
  rw [OrbitGraph.step,apply_step] at h
  refine Eq.trans ?_ h
  simp only [Path.run,Path.prepend,prod,L,B_one C F nd all,Embed.cast_sumN,Int.ofNat_mul]

theorem output_dot (F : Frame E) (xs : List V) (A : mat (V × V)) (v : V) (u : V → Nat) :
    (Path.output F xs A v u : Int) =
      edgeDot F xs (fun i => (Path.run F A v u i : Int)) (fun i => (Path.run F A v u i : Int)) := by
  simp only [Path.output,energy,edgeDot,dot,Embed.cast_sumN,Int.ofNat_mul]

theorem energy_step (C : Path.Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (T j : Nat) (v : V) (u : V → Nat) :
    2 * (Path.output F xs (Path.legal C F T (j+2)) v u : Int) ≤
      (F.D : Int)*F.D*(Path.output F xs (Path.legal C F T (j+1)) v u : Int) +
      (F.D : Int)*test F v u (prod xs (L C F T j) (prod xs (B C F T 1) (L C F T j))) := by
  have h := Path.output_mono F xs (Path.legal_prepend C F nd all T j) v u
  refine Int.le_trans (Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h)
    (by decide : (0:Int) ≤ 2)) ?_
  let y := fun i => (Path.run F (Path.legal C F T (j+1)) v u i : Int)
  have e := (equation_one F nd all y).1
  rw [output_dot,output_dot,test_turn C F nd all]
  simp only [Path.run_prepend]
  change 2 * edgeDot F xs (OrbitGraph.step F xs y) (OrbitGraph.step F xs y) ≤ _
  rw [← swap_iso F nd all]
  change 2 * edgeDot F xs (OrbitGraph.rev (OrbitGraph.step F xs y))
    (OrbitGraph.rev (OrbitGraph.step F xs y)) ≤ _
  rw [OrbitGraph.rev_step]
  exact e

theorem test_radius (C : Path.Catalog E) (F : Frame E) (all : ∀ v, v ∈ xs)
    (T j l r : Nat) (v : V) (u : V → Nat)
    (h : (LegalRec.legalRadius C F xs all T (j+1)).upper l r) :
    (l:Int)*test F v u (L C F T j) ≤ (↑(F.D^j * energy (F.nbr v) u * r) : Int) := by
  have g : Bound (F.nbr v) (fun a b => Path.legal C F T (j+1) (v,a) (b,v)) l
      (r * F.D^j) := h v
  have k := g.bilin u u
  rw [Nat.mul_assoc, Nat.mul_add] at k
  have p : l * sumN (F.nbr v) (fun i => u i *
      act (F.nbr v) (fun a b => Path.legal C F T (j+1) (v,a) (b,v)) u i) ≤
      r * F.D^j * energy (F.nbr v) u := by omega
  rw [show r * F.D^j * energy (F.nbr v) u = F.D^j * energy (F.nbr v) u * r by ac_rfl] at p
  have q := Int.ofNat_le.mpr p
  simp only [act, Embed.cast_sumN,Int.ofNat_mul] at q
  simp only [Int.ofNat_mul]
  exact q

end
end StageZero.Glue

end


/-! ## GlueUpperSimple -/
section

/-!
The cost of an isolated crossing cycle in lower gluing. A zero-padded
simple return acts independently on each outgoing block. The two
input columns and the middle return carry their own turn counts.
-/
namespace StageZero.Glue
open Classical Block InvConv Path
noncomputable section
variable {V : Type} {E : V → V → Prop} {xs : List V} {F : Frame E}
  {p L s : Nat}

def mid (D : StageZero.Catalog E) (F : Frame E) (p : Nat) (y : V × V → Nat)
    (i : V × V) :=
  act (F.nbr i.1) (simpleRet D F p i.1) (fun d => y (d,i.1)) i.2

theorem simple_action (P : Path.Catalog E) (D : StageZero.Catalog E)
    (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (T p k : Nat) (v : V) (u : V → Nat) (a b : V) :
    total (F.nbr v) (fun d =>
      prod xs (simple D F p) (InvConv.L P F T k) (b,a) (d,v) * (u d : Int)) =
    (mid D F p (run F (legal P F T (k+1)) v u) (b,a) : Int) := by
  unfold prod
  simp only [← total_mul,Int.mul_assoc]
  rw [total_swap (F.nbr v) xs]
  unfold mid act
  rw [Embed.cast_sumN,← total_nbr F nd all]
  apply total_congr
  intro c _
  rw [total_swap (F.nbr v) xs,one_total nd (all b) (by
    intro h _ ne
    apply zero_total
    intro d _
    simp [simple,Ne.symm ne])]
  by_cases e : E b c
  · simp only [if_pos e,simple,if_true,run,Embed.cast_sumN,Int.ofNat_mul,mul_total,InvConv.L]
  · rw [if_neg e]
    apply zero_total
    intro d _
    rw [L_supported P F T k (c,b) (d,v) (fun g => e (F.symm g.1)),Int.zero_mul,Int.mul_zero]

theorem test_simple_eq (P : Path.Catalog E) (D : StageZero.Catalog E)
    (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (T p j k : Nat) (v : V) (u : V → Nat) :
    test F v u (prod xs (InvConv.L P F T j) (prod xs (simple D F p) (InvConv.L P F T k))) =
    (onEdges F xs (fun i => run F (legal P F T (j+1)) v u i *
      mid D F p (run F (legal P F T (k+1)) v u) i.swap) : Int) := by
  rw [test_prod P F nd all]
  simp only [simple_action P D F nd all,onEdges,Embed.cast_sumN,Int.ofNat_mul,Prod.swap]

theorem mid_bound (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (m : (simpleRadius F xs all p).upper L s) (y : V × V → Nat) :
    L*L * edgeEnergy F xs (fun i => mid (StageZero.catalog E xs all) F p y i.swap) ≤
      (s*F.D^(p-1))*(s*F.D^(p-1)) * edgeEnergy F xs y := by
  let z := mid (StageZero.catalog E xs all) F p y
  have flip := onEdges_flip F nd all (fun i => z i * z i)
  rw [edgeEnergy,flip,edgeEnergy,← onEdges_flip F nd all (fun i => y i * y i),onEdges,onEdges,← mul_sn,← mul_sn]
  apply sn_le
  intro a _
  exact m a (fun d => y (d,a))

private theorem triple_bound {c e x y z l a b d : Nat}
    (hc : c*c ≤ x*z) (hx : l*l*x ≤ a*a*e) (hy : l*l*y ≤ b*b*e) (hz : l*l*z ≤ d*d*y) :
    l^3*c ≤ e*(d*a*b) := by
  apply EuclidNat.root
  have lc := Nat.mul_le_mul_left (l*l*(l*l)*(l*l)) hc
  have h := Nat.mul_le_mul_left (l*l) hz
  rw [Nat.mul_left_comm (l*l) (d*d)] at h
  have g := Nat.le_trans h (Nat.mul_le_mul_left _ hy)
  have u := Nat.mul_le_mul hx g
  rw [show l^3=l*l*l by rw [Nat.pow_succ,Nat.pow_two]]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans lc
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans u (Nat.le_of_eq (by ac_rfl)))))

theorem test_simple (P : Path.Catalog E) (F : Frame E)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (T p j k L r s t : Nat)
    (v : V) (u : V → Nat)
    (h : ColumnBound F xs (legal P F T (j+1)) j L r)
    (g : ColumnBound F xs (legal P F T (k+1)) k L t)
    (m : (simpleRadius F xs all p).upper L s) :
    (L : Int)^3 * test F v u (prod xs (InvConv.L P F T j)
      (prod xs (simple (StageZero.catalog E xs all) F p) (InvConv.L P F T k))) ≤
      (↑(F.D^(j+k+(p-1))*StageZero.energy (F.nbr v) u * (s*r*t)) : Int) := by
  let x := run F (legal P F T (j+1)) v u
  let y := run F (legal P F T (k+1)) v u
  let z := mid (StageZero.catalog E xs all) F p y
  have c := edge_cauchy F xs x (fun i => z i.swap)
  have b := triple_bound c (h v u) (g v u) (mid_bound nd all m y)
  rw [test_simple_eq P _ F nd all,show (L : Int)^3=(↑(L^3) : Int) by simp only [Int.pow_succ,Nat.pow_succ,Int.pow_zero,Nat.pow_zero,Int.ofNat_mul,Int.ofNat_one],← Int.ofNat_mul]
  apply Int.ofNat_le.mpr
  refine Nat.le_trans b (Nat.le_of_eq ?_)
  rw [Nat.pow_add,Nat.pow_add]
  ac_rfl

end
end StageZero.Glue

end


/-! ## GlueEnergyGrid -/
section

/-!
A finite upper estimate for the next legal column. All normalized norm
bounds share denominator L. The cost uses only two endpoint columns
and an isolated simple return, for each position of a crossing.
-/
namespace StageZero.Glue
open Block InvConv
noncomputable section
variable {V : Type} {E : V → V → Prop} {xs : List V}

def cost (T j : Nat) (r s : Nat → Nat) : Nat :=
  sumN (List.range (j+1)) (fun a => sumN (List.range (j+1)) (fun b =>
    if a+b+2 ≤ T then s (a+b+2) * r (j-a) * r (j-b) else 0))

def err (P : Path.Catalog E) (D : StageZero.Catalog E) (F : Frame E) (xs : List V)
    (T j a b : Nat) (i k : V × V) : Int :=
  if a+b+2 ≤ T then
    prod xs (L P F T (j-a)) (prod xs (simple D F (a+b+2)) (L P F T (j-b))) i k
  else 0

theorem test_glue (P : Path.Catalog E) (D : StageZero.Catalog E) (F : Frame E)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (T j : Nat) (v : V) (u : V → Nat) :
    test F v u (prod xs (L P F T j) (prod xs (B P F T 1) (L P F T j))) ≤
      test F v u (L P F T (2*j+1)) +
        total (List.range (j+1)) (fun a => total (List.range (j+1)) (fun b =>
          test F v u (err P D F xs T j a b))) := by
  let ys := List.range (j+1)
  let e := err P D F xs T j
  have h := test_mono F v u (M := prod xs (L P F T j) (prod xs (B P F T 1) (L P F T j)))
    (N := fun i k => L P F T (2*j+1) i k + total ys (fun a => total ys (fun b => e a b i k)))
    (glue_lower P D F nd all T j)
  rw [test_plus F v u (L P F T (2*j+1)),
    test_sum F v u ys (fun a i k => total ys (fun b => e a b i k))] at h
  simp only [test_sum F v u ys] at h
  exact h


private theorem ile {a b : Int} (h : a = b) : a ≤ b := by omega

private theorem finish {d j m l r s h x y : Nat} {a z w : Int}
    (step : 2*(y:Int) ≤ (d:Int)*d*x + d*a)
    (lhs : l*l*x ≤ (r*d^j)*(r*d^j)*m)
    (cut : a ≤ z+w)
    (ret : (l:Int)*z ≤ (↑(d^(2*j+1)*m*h) : Int))
    (sum : (l:Int)^3*w ≤ (↑(d^(2*j+1)*m*s) : Int)) :
    2*l^3*y ≤ d^(2*(j+1))*m*(l*r*r+l*l*h+s) := by
  have hu : 2*(y:Int) ≤ ↑d*d*x + ↑d*(z+w) := Int.le_trans step
    (Int.add_le_add (Int.le_refl _) (Int.mul_le_mul_of_nonneg_left cut (Int.ofNat_nonneg d)))
  have hl := Int.ofNat_le.mpr (Nat.mul_le_mul_left (l*d*d) lhs)
  have hr := Int.mul_le_mul_of_nonneg_left ret (Int.ofNat_nonneg (l*l*d))
  have hs := Int.mul_le_mul_of_nonneg_left sum (Int.ofNat_nonneg d)
  apply Int.ofNat_le.mp
  refine Int.le_trans (ile (show (↑(2*l^3*y : Nat) : Int) = (↑(l^3 : Nat) : Int)*(2*(y:Int)) by
    simp only [Int.ofNat_mul,show ((2:Nat):Int)=2 by decide]; ac_rfl)) ?_
  refine Int.le_trans (Int.mul_le_mul_of_nonneg_left hu (Int.ofNat_nonneg (l^3))) ?_
  rw [Int.mul_add,Int.mul_add (d:Int),Int.mul_add _ (_ * z),← Int.add_assoc]
  rw [show 2*(j+1)=2*j+1+1 by omega,Nat.pow_succ _ (2*j+1),Nat.mul_add,Nat.mul_add]
  simp only [Int.ofNat_add]
  refine Int.add_le_add (Int.add_le_add ?_ ?_) ?_
  · rw [show 2*j=j+j by omega,Nat.pow_succ _ (j+j),Nat.pow_add,Nat.pow_succ _ 2,
      Nat.pow_two]
    simp only [Int.ofNat_mul] at hl ⊢
    exact Int.le_trans (ile (by ac_rfl)) (Int.le_trans hl (ile (by ac_rfl)))
  · rw [Nat.pow_succ _ 2,Nat.pow_two]
    simp only [Int.ofNat_mul] at hr ⊢
    exact Int.le_trans (ile (by ac_rfl)) (Int.le_trans hr (ile (by ac_rfl)))
  · rw [show (↑(l^3 : Nat) : Int) = (l:Int)^3 by simp only [Int.pow_succ,Nat.pow_succ,Int.pow_zero,
        Nat.pow_zero,Int.ofNat_mul,Int.ofNat_one]]
    simp only [Int.ofNat_mul] at hs ⊢
    exact Int.le_trans (ile (by ac_rfl)) (Int.le_trans hs (ile (by ac_rfl)))

theorem err_grid (P : Path.Catalog E) (F : Frame E)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (T j L : Nat) (r s : Nat → Nat)
    (v : V) (u : V → Nat)
    (col : ∀ i, i ≤ j → Path.ColumnBound F xs (Path.legal P F T (i+1)) i L (r i))
    (ret : ∀ p, 2 ≤ p → p ≤ T → (Path.simpleRadius F xs all p).upper L (s p)) :
    (L:Int)^3 * total (List.range (j+1)) (fun a => total (List.range (j+1)) (fun b =>
        test F v u (err P (catalog E xs all) F xs T j a b))) ≤
      (↑(F.D^(2*j+1)*energy (F.nbr v) u * cost T j r s) : Int) := by
  unfold cost
  simp only [← mul_sn,Embed.cast_sumN, ← mul_total]
  apply total_le
  intro a ha
  apply total_le
  intro b hb
  have ma := List.mem_range.mp ha
  have mb := List.mem_range.mp hb
  by_cases e : a+b+2 ≤ T
  · have he : err P (catalog E xs all) F xs T j a b =
        prod xs (InvConv.L P F T (j-a))
          (prod xs (simple (catalog E xs all) F (a+b+2)) (InvConv.L P F T (j-b))) := by
      funext i k; exact if_pos e
    rw [he,if_pos e]
    have h := test_simple P F nd all T (a+b+2) (j-a) (j-b) L (r (j-a)) (s (a+b+2))
      (r (j-b)) v u (col _ (by omega)) (col _ (by omega)) (ret _ (by omega) e)
    rw [show j-a+(j-b)+(a+b+2-1) = 2*j+1 by omega] at h
    exact h
  · simp [err,e,test,total_const]

theorem energy_grid (P : Path.Catalog E) (F : Frame E)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (T j L H : Nat) (r s : Nat → Nat)
    (v : V) (u : V → Nat)
    (col : ∀ i, i ≤ j → Path.ColumnBound F xs (Path.legal P F T (i+1)) i L (r i))
    (ret : ∀ p, 2 ≤ p → p ≤ T → (Path.simpleRadius F xs all p).upper L (s p))
    (rad : (LegalRec.legalRadius P F xs all T (2*j+2)).upper L H) :
    2*L^3*Path.output F xs (Path.legal P F T (j+2)) v u ≤
      F.D^(2*(j+1))*energy (F.nbr v) u*(L*r j*r j + L*L*H + cost T j r s) :=
  finish (energy_step P F nd all T j v u) (col j (Nat.le_refl _) v u)
    (test_glue P (catalog E xs all) F nd all T j v u)
    (test_radius P F all T (2*j+1) L H v u rad)
    (err_grid P F nd all T j L r s v u col ret)

end
end StageZero.Glue

end


/-! ## TouchGrid -/
section

/-!
A finite substitute for a positive root or an attained maximum over
test vectors. A monotone family of rational upper bounds includes all
columns, with no rational approximation of an operator norm required.
Move in integer numerator steps at one fixed denominator. A failed
base comparison therefore supplies a successful nearby comparison
with an almost touching index. The rate need not be at most one.
-/
namespace StageZero.TouchGrid
variable {t N A B C D : Nat} {y n M : Nat}

private theorem loss (M y : Nat) (h : M ≤ y+1) (n : Nat) :
    M*(y+1)^n ≤ M*y^n + n*(y+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := Nat.mul_le_mul_right (y+1) ih
    have step : M*y^n ≤ (y+1)^(n+1) := by
      rw [Nat.pow_succ']
      exact Nat.mul_le_mul h (Nat.pow_le_pow_left (Nat.le_succ _) _)
    rw [Nat.add_mul, Nat.mul_assoc,Nat.mul_assoc, Nat.mul_assoc n, ← Nat.pow_succ,
      Nat.mul_add (y^n),Nat.mul_one, ← Nat.pow_succ, Nat.mul_add M] at prev
    rw [Nat.succ_mul]
    simp only [Nat.succ_eq_add_one] at prev
    omega

theorem adjacent (hn : 0 < N) (hy : 1000*N ≤ y) (e : n ≤ 2*N) :
    99^2 * (y+1)^n ≤ 100^2 * y^n := by
  have l := loss (1000*N) y (by omega) n
  have r := Nat.mul_le_mul_right ((y+1)^n) e
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [Nat.mul_assoc,Nat.mul_assoc] at l
  rw [Nat.mul_assoc] at r
  rw [Nat.mul_left_comm N,Nat.mul_left_comm N]
  omega

private theorem enough (hp : 0 < n) (a : 0 < A) (b : 0 < B) :
    B^(2*t)*D^n ≤ 4*A^(2*t)*(y+D*B^(2*t))^n := by
  have bp : 0 < B^(2*t) := Nat.pow_pos b
  have dh : D ≤ D*B^(2*t) := Nat.le_mul_of_pos_right D bp
  have p := Nat.pow_le_pow_left (Nat.le_trans dh (Nat.le_add_left _ y)) (n-1)
  have q := Nat.mul_le_mul (Nat.le_add_left (D*B^(2*t)) y) p
  rw [Nat.mul_comm D, Nat.mul_assoc,← Nat.pow_succ',← Nat.pow_succ',
    show (n-1).succ=n by omega,Nat.mul_comm (B^(2*t)) D] at q
  exact Nat.le_trans q (Nat.le_mul_of_pos_left _
    (Nat.mul_pos (by decide) (Nat.pow_pos a)))

def Covers (E : Nat → Nat → Nat → Prop) (t N A B z d : Nat) : Prop :=
  ∀ j, t ≤ j → j ≤ N → E j (B^(2*t)*d^(2*(j-t))) (4*A^(2*t)*z^(2*(j-t)))

def Touches (E : Nat → Nat → Nat → Prop) (t N A B z d : Nat) : Prop :=
  ∃ j, t < j ∧ j ≤ N ∧ ¬ E j (100^2*(B^(2*t)*d^(2*(j-t))))
    (99^2*(4*A^(2*t)*z^(2*(j-t))))

private theorem left (E : Nat → Nat → Nat → Prop) (hB : 0 < B)
    (mono : ∀ j L R L' R', 0 < L → 0 < L' → E j L R → L' * R ≤ L * R' → E j L' R')
    (early : E t (B^(2*t)) (A^(2*t))) (z d : Nat) :
    E t (B^(2*t)*d^(2*(t-t))) (4*A^(2*t)*z^(2*(t-t))) := by
  simp only [Nat.sub_self,Nat.mul_zero,Nat.pow_zero,Nat.mul_one]
  apply mono _ _ _ _ _ (Nat.pow_pos hB) (Nat.pow_pos hB) early
  apply Nat.mul_le_mul_left
  omega

private theorem descent (E : Nat → Nat → Nat → Prop) (hB : 0 < B)
    (hD : 0 < D) (ht : t < N) (hy : 1000*N ≤ C)
    (mono : ∀ j L R L' R', 0 < L → 0 < L' → E j L R → L' * R ≤ L * R' → E j L' R')
    (early : E t (B^(2*t)) (A^(2*t))) (m : Nat)
    (start : Covers E t N A B (C+m) D) :
    Covers E t N A B C D ∨ ∃ z, C ≤ z ∧ Covers E t N A B z D ∧ Touches E t N A B z D := by
  induction m with
  | zero => exact Or.inl start
  | succ m ih =>
    by_cases ok : Covers E t N A B (C+m) D
    · exact ih ok
    refine Or.inr ⟨C+m+1, by omega, start, ?_⟩
    apply Classical.byContradiction
    intro no_touch
    apply ok
    intro j hj hu
    rcases Nat.eq_or_lt_of_le hj with e|l
    · subst j
      exact left E hB mono early _ _
    have near : E j (100^2*(B^(2*t)*D^(2*(j-t))))
        (99^2*(4*A^(2*t)*(C+m+1)^(2*(j-t)))) :=
      Classical.byContradiction fun h => no_touch ⟨j,l,hu,h⟩
    have pos : 0 < B^(2*t)*D^(2*(j-t)) := Nat.mul_pos (Nat.pow_pos hB) (Nat.pow_pos hD)
    apply mono _ _ _ _ _ (Nat.mul_pos (by decide) pos) pos near
    have a := adjacent (by omega : 0 < N) (by omega : 1000*N ≤ C+m) (by omega : 2*(j-t) ≤ 2*N)
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
      Nat.mul_le_mul_left ((B^(2*t)*D^(2*(j-t)))*(4*A^(2*t))) a

theorem dichotomy (E : Nat → Nat → Nat → Prop) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hD : 0 < D) (ht : t < N)
    (mono : ∀ j L R L' R', 0 < L → 0 < L' → E j L R → L' * R ≤ L * R' → E j L' R')
    (unit : ∀ j, j ≤ N → E j 1 1) (early : E t (B^(2*t)) (A^(2*t))) :
    (∀ j, t ≤ j → j ≤ N → E j (B^(2*t)*D^(2*(j-t))) (4*A^(2*t)*C^(2*(j-t)))) ∨
    ∃ z d : Nat, 0 < z ∧ 0 < d ∧ C*d ≤ D*z ∧
      (∀ j, t ≤ j → j ≤ N → E j (B^(2*t)*d^(2*(j-t))) (4*A^(2*t)*z^(2*(j-t)))) ∧
      ∃ j, t < j ∧ j ≤ N ∧ ¬ E j (100^2*(B^(2*t)*d^(2*(j-t))))
        (99^2*(4*A^(2*t)*z^(2*(j-t)))) := by
  let h := 1000*N
  have hp : 0 < h := by unfold h; omega
  have dp := Nat.mul_pos hD hp
  have cp := Nat.mul_pos hC hp
  have hy : 1000*N ≤ C*h := Nat.le_mul_of_pos_left h hC
  have start : Covers E t N A B (C*h + D*h*B^(2*t)) (D*h) := by
    intro j hj hu
    rcases Nat.eq_or_lt_of_le hj with e|l
    · subst j
      exact left E hB mono early _ _
    apply mono _ _ _ _ _ (by decide) (Nat.mul_pos (Nat.pow_pos hB) (Nat.pow_pos dp)) (unit j hu)
    rw [Nat.mul_one,Nat.one_mul]
    exact enough (by omega) hA hB
  rcases descent E hB dp ht hy mono early _ start with ok|⟨z,lo,cov,touch⟩
  · left
    intro j hj hu
    apply mono _ _ _ _ _ (Nat.mul_pos (Nat.pow_pos hB) (Nat.pow_pos dp))
      (Nat.mul_pos (Nat.pow_pos hB) (Nat.pow_pos hD)) (ok j hj hu)
    rw [Nat.mul_pow C,Nat.mul_pow D]
    apply Nat.le_of_eq
    ac_rfl
  · refine Or.inr ⟨z,D*h,Nat.lt_of_lt_of_le cp lo,dp,?_,cov,touch⟩
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ lo

end StageZero.TouchGrid

end


/-! ## TouchColumns -/
section

/-!
The discrete comparison for actual legal columns. Use squared energy
first, then put all positive-index bounds on one rational slope z/d
with intercept (2*A^t*d^t)/(B^t*z^t). All columns share the same test
family and slope. The initial scale is only used through the bound at t.
-/
namespace StageZero.TouchGrid
open Path
noncomputable section
variable {V : Type} {E : V → V → Prop} {xs : List V} {t N A B C D j L R z d : Nat}

def squared (P : Path.Catalog E) (F : Frame E) (xs : List V) (t j L R : Nat) : Prop :=
  ∀ v u, L * output F xs (legal P F (2*t) (j+1)) v u ≤
    R * F.D^(2*j) * StageZero.energy (F.nbr v) u

theorem square_iff (P : Path.Catalog E) (F : Frame E) (xs : List V) :
    squared P F xs t j (L^2) (R^2) ↔
    ColumnBound F xs (legal P F (2*t) (j+1)) j L R := by
  simp only [squared, ColumnBound,Nat.mul_comm 2 j,Nat.pow_mul,Nat.pow_two,
    Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem squared_mono (P : Path.Catalog E) (F : Frame E) (xs : List V) (t j L R U W : Nat)
    (hl : 0 < L) (_hu : 0 < U) (h : squared P F xs t j L R) (le : U*R ≤ L*W) :
    squared P F xs t j U W := by
  intro v u
  apply Nat.le_of_mul_le_mul_left _ hl
  rw [Nat.mul_left_comm]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (h v u)) ?_
  rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc L,← Nat.mul_assoc L]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)

theorem unit_bound (P : Path.Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (t j : Nat) :
    squared P F xs t j 1 1 := by
  have g : High E 0 := fun _ le c => by have := c.1; omega
  have h := tiny_of_le F nd all g (legal_le_power P F nd all (2*t) (Nat.succ_pos j))
  simpa only [squared,Tiny,Nat.add_sub_cancel,Nat.zero_div,Nat.min_zero,Nat.pow_zero,Nat.one_mul]
    using h

private theorem normalize (P : Path.Catalog E) (F : Frame E) (xs : List V)
    (hb : 0 < B) (hd : 0 < d) (hz : 0 < z) (hj : t ≤ j) (hl : 0 < L)
    (h : squared P F xs t j (L^2*(B^(2*t)*d^(2*(j-t))))
      (R^2*(4*A^(2*t)*z^(2*(j-t))))) :
    ColumnBound F xs (legal P F (2*t) (j+1)) j
      (L*(B^t*z^t*d^j)) (R*(2*A^t*d^t*z^j)) := by
  apply (square_iff P F xs).mp
  apply squared_mono _ _ _ _ _ _ _ _ _
    (Nat.mul_pos (Nat.pow_pos hl) (Nat.mul_pos (Nat.pow_pos hb) (Nat.pow_pos hd)))
    (Nat.pow_pos (Nat.mul_pos hl (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hb) (Nat.pow_pos hz))
      (Nat.pow_pos hd)))) h
  apply Nat.le_of_eq
  rw [show d^j = d^t*d^(j-t) by rw [← Nat.pow_add,Nat.add_sub_of_le hj],
    show z^j = z^t*z^(j-t) by rw [← Nat.pow_add,Nat.add_sub_of_le hj]]
  simp only [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm 2, show 4=2^2 by decide,
    Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

private theorem linear (P : Path.Catalog E) (F : Frame E) (xs : List V)
    (hb : 0 < B) (hd : 0 < d) (hz : 0 < z)
    (h : Covers (squared P F xs t) t N A B z d) :
    ∀ j, t ≤ j → j ≤ N →
      ColumnBound F xs (legal P F (2*t) (j+1)) j (B^t*z^t*d^j) (2*A^t*d^t*z^j) := by
  intro j hj hu
  have b := normalize (t := t) (A := A) (R := 1) P F xs hb hd hz hj (by decide : 0 < 1)
    (by simpa only [Nat.one_pow,Nat.one_mul] using h j hj hu)
  simpa only [Nat.one_mul] using b

theorem columns (P : Path.Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hD : 0 < D) (ht : t < N)
    (early : ColumnBound F xs (legal P F (2*t) (t+1)) t (B^t) (A^t)) :
    (∀ j, t ≤ j → j ≤ N →
      ColumnBound F xs (legal P F (2*t) (j+1)) j (B^t*C^t*D^j) (2*A^t*D^t*C^j)) ∨
    ∃ z d : Nat, 0 < z ∧ 0 < d ∧ C*d ≤ D*z ∧
      (∀ j, t ≤ j → j ≤ N →
        ColumnBound F xs (legal P F (2*t) (j+1)) j (B^t*z^t*d^j) (2*A^t*d^t*z^j)) ∧
      ∃ j, t < j ∧ j ≤ N ∧
        ¬ ColumnBound F xs (legal P F (2*t) (j+1)) j
          (100*(B^t*z^t*d^j)) (99*(2*A^t*d^t*z^j)) := by
  have h : squared P F xs t t (B^(2*t)) (A^(2*t)) := by
    rw [Nat.mul_comm 2 t,Nat.pow_mul,Nat.pow_mul]
    exact (square_iff P F xs).mpr early
  rcases dichotomy (squared P F xs t) hA hB hC hD ht (squared_mono P F xs t)
      (fun j _ => unit_bound P F nd all t j) h with ok|⟨z,d,hz,hd,le,cov,j,hj,hu,fails⟩
  · exact Or.inl (linear P F xs hB hD hC ok)
  · refine Or.inr ⟨z,d,hz,hd,le,linear P F xs hB hd hz cov,j,hj,hu,?_⟩
    intro near
    apply fails
    have b := (square_iff (t := t) (j := j) P F xs).mpr near
    apply squared_mono _ _ _ _ _ _ _ _ _
      (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hB)
        (Nat.pow_pos hz)) (Nat.pow_pos hd))))
      (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos hB) (Nat.pow_pos hd))) b
    apply Nat.le_of_eq
    rw [show d^j = d^t*d^(j-t) by rw [← Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt hj)],
      show z^j = z^t*z^(j-t) by rw [← Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt hj)]]
    rw [Nat.mul_comm 2 t,Nat.mul_comm 2 (j-t),Nat.pow_mul B, Nat.pow_mul A, Nat.pow_mul d,
      Nat.pow_mul z,show 4=2^2 by decide]
    simp only [Nat.mul_pow]
    ac_rfl

end
end StageZero.TouchGrid

end


/-! ## TouchBack -/
section

/-!
The whole earlier history is dominated by the current envelope after
rescaling at A/B. This includes indices before t and the zero index.
At t itself the reserve gives an extra factor of two.
-/
namespace StageZero.Path
variable {V : Type} {E : V → V → Prop} {xs : List V} {F : Frame E}
    {M : mat (V × V)} {j L R U W : Nat}

theorem ColumnBound.mono (h : ColumnBound F xs M j L R)
    (hl : 0 < L) (le : U * R ≤ L * W) : ColumnBound F xs M j U W := by
  intro v u
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hl hl)
  rw [Nat.mul_left_comm]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (h v u)) ?_
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
    Nat.mul_le_mul_right (F.D^j * F.D^j * StageZero.energy (F.nbr v) u)
      (Nat.mul_le_mul le le)

end StageZero.Path

namespace StageZero.TouchGrid
open Path
noncomputable section
variable {V : Type} {E : V → V → Prop} {xs : List V} {F : Frame E}
    {P : Path.Catalog E} {t N i j A B z d : Nat}

theorem back_early (hB : 0 < B)
    (early : ∀ i, i ≤ j → ColumnBound F xs (legal P F (2*t) (i+1)) i (B^i) (A^i)) :
    ∀ i, i ≤ j → ColumnBound F xs (legal P F (2*t) (i+1)) i
      (B^j*A^(j-i)) (A^j*B^(j-i)) := by
  intro i hi
  apply (early i hi).mono (Nat.pow_pos hB)
  apply Nat.le_of_eq
  rw [Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel hi,
    Nat.mul_left_comm (B^i),← Nat.pow_add,Nat.add_sub_of_le hi,Nat.mul_comm]

theorem half (hB : 0 < B)
    (early : ColumnBound F xs (legal P F (2*t) (t+1)) t (B^t) (A^t)) :
    ColumnBound F xs (legal P F (2*t) (t+1)) t
      (2*(B^t*z^t*d^t)) (2*A^t*d^t*z^t) := by
  apply early.mono (Nat.pow_pos hB)
  exact Nat.le_of_eq (by ac_rfl)

private theorem rate (comp : A*d ≤ z*B) (hi : i ≤ j) :
    d^j * A^(j-i) * z^i ≤ d^i * z^j * B^(j-i) := by
  have a := Nat.pow_le_pow_left comp (j-i)
  rw [Nat.mul_pow,Nat.mul_pow] at a
  rw [show d^j = d^i*d^(j-i) by rw [← Nat.pow_add,Nat.add_sub_of_le hi],
    show z^j = z^i*z^(j-i) by rw [← Nat.pow_add,Nat.add_sub_of_le hi]]
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
    Nat.mul_le_mul_left (d^i*z^i) a

theorem back (hB : 0 < B) (hz : 0 < z) (hd : 0 < d)
    (comp : A*d ≤ z*B) (hj : t ≤ j) (hu : j ≤ N)
    (early : ∀ i, i ≤ t → ColumnBound F xs (legal P F (2*t) (i+1)) i (B^i) (A^i))
    (late : ∀ i, t ≤ i → i ≤ N → ColumnBound F xs (legal P F (2*t) (i+1)) i
      (B^t*z^t*d^i) (2*A^t*d^t*z^i)) :
    ∀ i, i ≤ j → ColumnBound F xs (legal P F (2*t) (i+1)) i
      ((B^t*z^t*d^j)*A^(j-i)) ((2*A^t*d^t*z^j)*B^(j-i)) := by
  intro i hi
  rcases Nat.le_total i t with lo|up
  · apply (early i lo).mono (Nat.pow_pos hB)
    rw [Nat.mul_assoc _ (A^(j-i)), ← Nat.pow_add, Nat.sub_add_cancel hi,
      Nat.mul_left_comm (B^i), ← Nat.pow_add, Nat.add_sub_of_le hi]
    have a := Nat.mul_le_mul_left (B^t*A^t) (rate comp hj)
    have q : B^t*z^t*d^j*A^j ≤ A^t*d^t*z^j*B^j := by
      rw [show A^j=A^t*A^(j-t) by rw [← Nat.pow_add,Nat.add_sub_of_le hj],
        show B^j=B^t*B^(j-t) by rw [← Nat.pow_add,Nat.add_sub_of_le hj]]
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using a
    refine Nat.le_trans q ?_
    rw [Nat.mul_assoc 2, Nat.mul_assoc 2, Nat.mul_assoc 2]
    exact Nat.le_mul_of_pos_left _ (by decide)
  · apply (late i up (Nat.le_trans hi hu)).mono
      (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hB) (Nat.pow_pos hz)) (Nat.pow_pos hd))
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
      Nat.mul_le_mul_left ((B^t*z^t)*(2*A^t*d^t)) (rate comp hi)

end
end StageZero.TouchGrid

end


/-! ## TouchCommon -/
section

/-!
Clear denominators once across every length of a finite seam. There
is no rounding error in the resulting budget or energy comparison.
-/
namespace StageZero.TouchGrid
open Path LegalRec
noncomputable section
variable {V : Type} {E : V → V → Prop} {xs : List V} {F : Frame E}
    {C : Path.Catalog E} {T j A B Q P M d h z : Nat} {w : Nat → Nat}

theorem common {all : ∀ v, v ∈ xs}
    (hA : 0 < A) (hB : 0 < B) (hQ : 0 < Q) (hM : 0 < M) (hd : 0 < d)
    (hc : ∀ i, i ≤ j → ColumnBound F xs (legal C F T (i+1)) i (Q*A^(j-i)) (P*B^(j-i)))
    (hs : ∀ i, i < T → (simpleRadius F xs all (i+1)).upper (M*B^i) (w i*A^i))
    (hh : (legalRadius C F xs all T (2*j+2)).upper (100*Q*Q*d) (h*P*P*z)) :
    ∃ (L H : Nat) (r s : Nat → Nat), 0 < L ∧
      (∀ i, i ≤ j → ColumnBound F xs (legal C F T (i+1)) i L (r i)) ∧
      (∀ p, 2 ≤ p → p ≤ T → (simpleRadius F xs all p).upper L (s p)) ∧
      (legalRadius C F xs all T (2*j+2)).upper L H ∧
      (∀ i, i < T → M*B^i*s (i+1) = w i*A^i*L) ∧
      (∀ i, i ≤ j → Q*A^(j-i)*r i = P*B^(j-i)*L) ∧
      100*Q*Q*d*H=h*P*P*z*L := by
  let base := 100*Q*Q*d
  let L := base*(Q*A^j)*(M*B^T)
  let H := h*P*P*z*((Q*A^j)*(M*B^T))
  let r := fun i => P*B^(j-i)*(base*A^i*(M*B^T))
  let s := fun p => w (p-1)*A^(p-1)*(base*(Q*A^j)*B^(T-(p-1)))
  have hb : 0 < base := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hQ) hQ) hd
  have hl : 0 < L := Nat.mul_pos (Nat.mul_pos hb (Nat.mul_pos hQ (Nat.pow_pos hA)))
    (Nat.mul_pos hM (Nat.pow_pos hB))
  have er (i : Nat) (hi : i ≤ j) : Q*A^(j-i)*r i = P*B^(j-i)*L := by
    unfold r L
    rw [show A^j=A^(j-i)*A^i by rw [← Nat.pow_add,Nat.sub_add_cancel hi]]
    ac_rfl
  have es (i : Nat) (hi : i < T) : M*B^i*s (i+1) = w i*A^i*L := by
    unfold s L
    rw [Nat.add_sub_cancel, show B^T=B^i*B^(T-i) by rw [← Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt hi)]]
    ac_rfl
  have eh : 100*Q*Q*d*H=h*P*P*z*L := by unfold H L base; ac_rfl
  refine ⟨L,H,r,s,hl,?_,?_,?_,es,er,eh⟩
  · intro i hi
    apply (hc i hi).mono (Nat.mul_pos hQ (Nat.pow_pos hA))
    rw [er i hi,Nat.mul_comm]
    exact Nat.le_refl _
  · intro p hp ht
    obtain ⟨i,rfl⟩ : ∃ i, p=i+1 := ⟨p-1,by omega⟩
    apply NNcut.mono _ (Nat.mul_pos hM (Nat.pow_pos hB)) hl _ (hs i (by omega))
    exact Nat.le_of_eq ((es i (by omega)).symm.trans (Nat.mul_comm _ _))
  · exact NNcut.mono _ hb hl (Nat.le_of_eq (eh.symm.trans (Nat.mul_comm _ _))) hh

end
end StageZero.TouchGrid

end


/-! ## LegalRecInterior -/
section

/-!
Every interior even return admits a split at an improved endpoint.
For 2j+1 ≤ t+N take p=t. Otherwise p=N. The other split index
is still covered by the column envelope.
-/
namespace StageZero.LegalRec
noncomputable section
variable {V : Type} {E : V → V → Prop} {xs : List V} {F : Frame E}
    {C : Path.Catalog E} {j t p q N X Y z d : Nat}

private theorem from_split (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (len : p+q=2*j+1)
    (l : Path.ColumnBound F xs (Path.legal C F (2*t) (p+1)) p
      (100*(Y*d^p)) (94*(X*z^p)))
    (r : Path.ColumnBound F xs (Path.legal C F (2*t) (q+1)) q (Y*d^q) (X*z^q)) :
    (legalRadius C F xs all (2*t) (2*j+2)).upper
      (100*(Y*d^j)*(Y*d^j)*d) (94*(X*z^j)*(X*z^j)*z) := by
  have h := Path.glue_radius_shared nd all l r
  rw [len] at h
  have e (a b c : Nat) : a*(b*c^p)*(b*c^q)=a*(b*c^j)*(b*c^j)*c := by
    calc
      _ = a*b*b*(c^p*c^q) := by ac_rfl
      _ = a*b*b*(c^j*c^j*c) := by
        rw [← Nat.pow_add,len,Nat.pow_succ,Nat.two_mul,Nat.pow_add]
      _ = _ := by ac_rfl
  rw [e,e] at h
  exact h

theorem interior (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (h : ∀ i, t ≤ i → i ≤ N →
      Path.ColumnBound F xs (Path.legal C F (2*t) (i+1)) i (Y*d^i) (X*z^i))
    (left : Path.ColumnBound F xs (Path.legal C F (2*t) (t+1)) t
      (2*(Y*d^t)) (X*z^t))
    (right : Path.ColumnBound F xs (Path.legal C F (2*t) (N+1)) N
      (100*(Y*d^N)) (94*(X*z^N)))
    (hj : t ≤ j) (hu : j+1 ≤ N) :
    (legalRadius C F xs all (2*t) (2*j+2)).upper
      (100*(Y*d^j)*(Y*d^j)*d) (94*(X*z^j)*(X*z^j)*z) := by
  by_cases lo : 2*j+1 ≤ t+N
  · apply from_split (p := t) (q := 2*j+1-t) nd all (by omega) _ (h _ (by omega) (by omega))
    intro v u
    have g := Nat.mul_le_mul_left 2500 (left v u)
    rw [show 100*(Y*d^t)*(100*(Y*d^t)) = 2500*(2*(Y*d^t)*(2*(Y*d^t))) by
      rw [show 100=50*2 by decide,show 2500=50*50 by decide]; ac_rfl, Nat.mul_assoc 2500]
    refine Nat.le_trans g ?_
    rw [← Nat.mul_assoc,
      show 94*(X*z^t)*F.D^t*(94*(X*z^t)*F.D^t) =
        (94*94)*(X*z^t*F.D^t*(X*z^t*F.D^t)) by ac_rfl]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  · exact from_split (p := N) (q := 2*j+1-N) nd all (by omega) right (h _ (by omega) (by omega))

theorem left_endpoint {A B : Nat}
    (early : Path.ColumnBound F xs (Path.legal C F (2*t) (t+1)) t (B^t) (A^t)) :
    Path.ColumnBound F xs (Path.legal C F (2*t) (t+1)) t
      (2*(B^t*z^t*d^t)) (2*A^t*d^t*z^t) := by
  intro v u
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
    Nat.mul_le_mul_left (2*d^t*z^t*(2*d^t*z^t)) (early v u)

theorem interior_of_early {A B : Nat} (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (h : ∀ i, t ≤ i → i ≤ N →
      Path.ColumnBound F xs (Path.legal C F (2*t) (i+1)) i
        (B^t*z^t*d^i) (2*A^t*d^t*z^i))
    (early : Path.ColumnBound F xs (Path.legal C F (2*t) (t+1)) t (B^t) (A^t))
    (right : Path.ColumnBound F xs (Path.legal C F (2*t) (N+1)) N
      (100*(B^t*z^t*d^N)) (94*(2*A^t*d^t*z^N)))
    (hj : t ≤ j) (hu : j+1 ≤ N) :
    (legalRadius C F xs all (2*t) (2*j+2)).upper
      (100*(B^t*z^t*d^j)*(B^t*z^t*d^j)*d)
      (94*(2*A^t*d^t*z^j)*(2*A^t*d^t*z^j)*z) :=
  interior nd all h (left_endpoint early) right hj hu

end
end StageZero.LegalRec

end


/-! ## LowAdvance -/
section

/-! Finite positive gluing, without a signed inverse or limiting argument. -/
namespace StageZero.Low
noncomputable section
open Path LegalRec
set_option maxHeartbeats 2500000
variable {V : Type} {E : V → V → Prop} {xs : List V} {F : Frame E}
  {C : Path.Catalog E} {T t N j A B z d P Q h m : Nat}

theorem improve (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (ha : 0 < A) (hb : 0 < B) (hab : A ≤ B) (hd : 0 < d) (hq : 0 < Q)
    (short : Short (simpleRadius F xs all) T A B)
    (col : ∀ i, i ≤ j → ColumnBound F xs (legal C F T (i+1)) i (Q*A^(j-i)) (P*B^(j-i)))
    (rad : (legalRadius C F xs all T (2*j+2)).upper (100*Q*Q*d) (h*P*P*z))
    (ok : Margin h m z d) :
    ColumnBound F xs (legal C F T (j+2)) (j+1) (1000*Q*d) (m*P*z) := by
  obtain ⟨M,w,hm,hk,hs⟩ := short
  obtain ⟨L,H,r,s,hl,cols,rets,rr,es,er,eh⟩ :=
    TouchGrid.common ha hb hq hm hd col hs rad
  have loss := spill_bound ha hb hab hm es er hk
  have latest := er j (Nat.le_refl _)
  simp only [Nat.sub_self,Nat.pow_zero,Nat.mul_one] at latest
  intro v u
  have g := Glue.energy_grid C F nd all T j L H r s v u cols rets rr
  have goal := improve_num hl latest eh loss ok g
  rw [Nat.mul_comm 2 (j+1),Nat.pow_mul] at goal
  simpa only [Nat.pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using goal

theorem early (C : Path.Catalog E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (ha : 0 < A) (hb : 0 < B) (hab : A ≤ B) (large : 986*B ≤ 1000*A)
    (short : Short (simpleRadius F xs all) (2*t) A B) :
    ∀ j, j ≤ t → ColumnBound F xs (legal C F (2*t) (j+1)) j (B^j) (A^j) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    cases j with
    | zero =>
      intro v u
      have h := TouchGrid.unit_bound C F nd all t 0 v u
      simpa only [Nat.mul_zero,Nat.pow_zero,Nat.one_mul,Nat.mul_one] using h
    | succ j =>
      have b := TouchGrid.back_early (j := j) hb
        (fun i hi => ih i (by omega) (by omega))
      have vanish := legal_vanish F C all (show 0 < 2*j+2 by omega) (by omega : 2*j+2 ≤ 2*t)
      have hp := Nat.pow_pos (n := j) hb
      have r : (legalRadius C F xs all (2*t) (2*j+2)).upper
          (100*B^j*B^j*B) (0*A^j*A^j*A) := by
        exact NNcut.mono _ (by decide : 0 < 1)
          (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hp) hp) hb) (by simp) vanish
      have improved := improve nd all ha hb hab hb hp short b r (margins large).1
      apply improved.mono (Nat.mul_pos (Nat.mul_pos (by decide) hp) hb)
      rw [Nat.pow_succ, Nat.pow_succ A]
      exact Nat.le_of_eq (by ac_rfl)

theorem tiny (C : Path.Catalog E) (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (g : High E (2*t)) (rate : B*B ≤ 2*(A*A)) :
    ∀ j, j ≤ t → ColumnBound F xs (legal C F (2*t) (j+1)) j (B^j) (A^j) := by
  intro j hj v u
  have h := tiny_of_le F nd all g
    (legal_le_power C F nd all (2*t) (Nat.succ_pos j)) v u
  rw [show j.succ-1=j by omega,show 2*t/2 = t by omega,Nat.min_eq_left hj] at h
  have r := Nat.pow_le_pow_left rate j
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow] at r
  refine Nat.le_trans (Nat.mul_le_mul_right _ r) ?_
  rw [Nat.mul_comm 2 j,Nat.pow_mul,Nat.pow_two] at h
  rw [Nat.mul_comm (2^j),Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_of_eq (by ac_rfl))

end
end StageZero.Low

end


/-! ## LowTouch -/
section

namespace StageZero.Low
noncomputable section
open Path LegalRec
set_option maxHeartbeats 2500000
variable {V : Type} {E : V → V → Prop} {xs : List V} {F : Frame E}
  {C : Path.Catalog E} {t N j A B z d P Q X Y : Nat}

theorem terminal_scale {r : NNcut} (hy : 0 < Y) (hd : 0 < d)
    (h : r.upper (10*(Y*Y*d^(2*(j+1)-1))) (7*(X*X*z^(2*(j+1)-1)))) :
    r.upper (100*(Y*d^j)*(Y*d^j)*d) (70*(X*z^j)*(X*z^j)*z) := by
  rw [show 2*(j+1)-1=j+j+1 by omega,Nat.pow_succ,Nat.pow_succ z,
    Nat.pow_add,Nat.pow_add] at h
  refine r.mono (Nat.mul_pos (by decide : 0 < 10)
    (Nat.mul_pos (Nat.mul_pos hy hy) (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hd)
      (Nat.pow_pos hd)) hd)))
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos hy (Nat.pow_pos hd)))
      (Nat.mul_pos hy (Nat.pow_pos hd))) hd) ?_ h
  rw [show 100 = 10*10 by decide,show 70=7*10 by decide]
  exact Nat.le_of_eq (by ac_rfl)

theorem right (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (ht : 1 ≤ t) (hn : 2*t < N)
    (ha : 0 < A) (hb : 0 < B) (hab : A ≤ B)
    (hz : 0 < z) (hd : 0 < d) (comp : A*d ≤ z*B) (large : 986*d ≤ 1000*z)
    (budget : 16*(2*N)*(2*N)*((2*A^t*d^t)*(2*A^t*d^t)) ≤ (B^t*z^t)*(B^t*z^t))
    (short : Short (simpleRadius F xs all) (2*t) A B)
    (start : ∀ i, i ≤ t → ColumnBound F xs (legal C F (2*t) (i+1)) i (B^i) (A^i))
    (cols : ∀ i, t ≤ i → i ≤ N → ColumnBound F xs (legal C F (2*t) (i+1)) i
      (B^t*z^t*d^i) (2*A^t*d^t*z^i))
    (absent : ¬ Cycle E (2*N)) :
    ColumnBound F xs (legal C F (2*t) (N+1)) N
      (100*(B^t*z^t*d^N)) (94*(2*A^t*d^t*z^N)) := by
  obtain ⟨j,rfl⟩ : ∃ j, N = j+1 := ⟨N-1,by omega⟩
  have hy := Nat.mul_pos (Nat.pow_pos (n := t) hb) (Nat.pow_pos (n := t) hz)
  have r := terminal_scale (j := j) hy hd
    (column_terminal nd all ht hn hy hd large budget (short.advance hb hd comp) cols absent)
  rw [show 2*(j+1) = 2*j+2 by omega] at r
  have b := TouchGrid.back hb hz hd comp (show t ≤ j by omega) (by omega : j ≤ j+1) start cols
  have g := improve nd all ha hb hab hd (Nat.mul_pos hy (Nat.pow_pos hd)) short b r
    (margins large).2.1
  have p := Nat.mul_pos hy (Nat.pow_pos (n := j) hd)
  apply g.mono (Nat.mul_pos (Nat.mul_pos (by decide) p) hd)
  rw [Nat.pow_succ d j,Nat.pow_succ z j,show 1000=100*10 by decide,show 940=94*10 by decide]
  exact Nat.le_of_eq (by ac_rfl)

theorem strict (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (ht : 1 ≤ t) (hn : 2*t < N)
    (ha : 0 < A) (hb : 0 < B) (hab : A ≤ B)
    (hz : 0 < z) (hd : 0 < d) (comp : A*d ≤ z*B) (large : 986*d ≤ 1000*z)
    (budget : 16*(2*N)*(2*N)*((2*A^t*d^t)*(2*A^t*d^t)) ≤ (B^t*z^t)*(B^t*z^t))
    (short : Short (simpleRadius F xs all) (2*t) A B)
    (start : ∀ i, i ≤ t → ColumnBound F xs (legal C F (2*t) (i+1)) i (B^i) (A^i))
    (cols : ∀ i, t ≤ i → i ≤ N → ColumnBound F xs (legal C F (2*t) (i+1)) i
      (B^t*z^t*d^i) (2*A^t*d^t*z^i))
    (absent : ¬ Cycle E (2*N)) (hj : t < j) (hu : j ≤ N) :
    ColumnBound F xs (legal C F (2*t) (j+1)) j
      (1000*(B^t*z^t*d^j)) (999*(2*A^t*d^t*z^j)) := by
  obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
  have edge := right nd all ht hn ha hb hab hz hd comp large budget short start cols absent
  have hti : t ≤ i := by omega
  have r := interior_of_early nd all cols (start t (Nat.le_refl _)) edge hti hu
  have b := TouchGrid.back hb hz hd comp hti (by omega : i ≤ N) start cols
  have g := improve nd all ha hb hab hd
    (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hb) (Nat.pow_pos hz)) (Nat.pow_pos hd))
    short b r (margins large).2.2
  rw [Nat.pow_succ d i,Nat.pow_succ z i]
  simpa only [Nat.mul_assoc] using g

end
end StageZero.Low

end


/-! ## SurvivalExtend -/
section

/-!
A first-collision argument for stochastic walks. For a path of k edges
we pay for the departure from its initial vertex as well as all ordinary
internal turns. Thus even the first step has denominator D. Its mass may
exceed one at the first step, which only helps the lower bound.
-/
namespace StageZero.Survival
open Classical
noncomputable section
variable {V : Type} {E : V → V → Prop} {x y : Nat → V} {v : V} {k : Nat}

def distinct (x : Nat → V) (k : Nat) : Prop :=
  ∀ i j, i < j → j ≤ k → x i ≠ x j

def paid (F : Frame E) (x : Nat → V) (k : Nat) :=
  if k = 0 then 1 else F.w (x 0) * wt F.w x k

def mass (C : Path.Catalog E) (F : Frame E) (v : V) (k : Nat) :=
  sumN (C.words v k) (fun x => if distinct x k then paid F x k else 0)

def trial (C : Path.Catalog E) (F : Frame E) (v : V) (k : Nat) :=
  sumN (C.words v (k+1)) (fun x => if distinct x k then paid F x (k+1) else 0)

theorem paid_succ (F : Frame E) (x : Nat → V) (k : Nat) :
    paid F x (k+1) = F.w (x k) * paid F x k := by
  cases k with
  | zero => simp [paid,wt_one]
  | succ k =>
    simp only [paid,Nat.succ_ne_zero,if_false,wt_succ F.w x (Nat.succ_pos k)]
    simp only [Nat.succ_eq_add_one]
    ac_rfl

theorem paid_congr (F : Frame E) (h : ∀ i, i ≤ k → x i = y i) :
    paid F x k = paid F y k := by
  simp only [paid,h 0 (Nat.zero_le _),wt_congr F.w h]

private def next (x : Nat → V) (k : Nat) (z : V) (i : Nat) :=
  if i ≤ k then x i else z

private theorem next_mem (C : Path.Catalog E) {z : V} (hx : x ∈ C.words v k)
    (edge : E (x k) z) (nb : 0 < k → x (k-1) ≠ z) :
    next x k z ∈ C.words v (k+1) := by
  obtain ⟨walk,nonback,root⟩ := ((C.mem v k x).mp hx).1
  apply (C.mem _ _ _).mpr
  refine ⟨⟨?_,?_,by simp [next,root]⟩,?_⟩
  · intro i hi
    by_cases e : i = k
    · subst i; simpa [next,show ¬ k+1 ≤ k by omega] using edge
    simp only [next, if_pos (by omega : i ≤ k), if_pos (by omega : i+1 ≤ k)]
    exact walk i (by omega)
  · intro i hi
    by_cases e : i+2 = k+1
    · simp only [next, if_pos (by omega : i ≤ k), if_neg (by omega : ¬ i+2 ≤ k)]
      rw [show i = k-1 by omega]
      exact nb (by omega)
    simp only [next, if_pos (by omega : i ≤ k), if_pos (by omega : i+2 ≤ k)]
    exact nonback i (by omega)
  · funext i
    by_cases he : i ≤ k+1
    · exact canon_eval _ he
    simp only [canon,Nat.min_eq_right (by omega : k+1 ≤ i),next,
      if_neg (by omega : ¬ k+1 ≤ k), if_neg (by omega : ¬ i ≤ k)]

private theorem continuations (F : Frame E)
    (minimum : ∀ a, 3 ≤ (F.nbr a).length) (w : Walk E x k) :
    ∃ zs : List V, zs.Nodup ∧ F.D ≤ zs.length * F.w (x k) ∧
      ∀ z ∈ zs, E (x k) z ∧ (0 < k → x (k-1) ≠ z) := by
  have scale : ((F.nbr (x k)).length-1) * F.w (x k) = F.D := by
    have h := F.scale (x k)
    rw [Nat.max_eq_right (by have := minimum (x k); omega :
      2 ≤ (F.nbr (x k)).length-1)] at h
    exact h
  by_cases hk : 0 < k
  · have e := w (k-1) (by omega)
    rw [show k-1+1 = k by omega] at e
    have hm := (F.mem _ _).mpr (F.symm e)
    refine ⟨(F.nbr (x k)).erase (x (k-1)), (F.nd _).erase _, ?_, ?_⟩
    · rw [List.length_erase_of_mem hm,scale]; exact Nat.le_refl _
    · intro z hz
      refine ⟨(F.mem _ _).mp (List.mem_of_mem_erase hz),fun _ he => ?_⟩
      subst z
      exact (F.nd _).not_mem_erase hz
  · refine ⟨F.nbr (x k),F.nd _,?_,fun z hz => ⟨(F.mem _ _).mp hz,fun h => False.elim (hk h)⟩⟩
    rw [← scale]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem extend (C : Path.Catalog E) (F : Frame E)
    (minimum : ∀ a, 3 ≤ (F.nbr a).length) (v : V) (k : Nat) :
    F.D * mass C F v k ≤ trial C F v k := by
  let g (y : Nat → V) := if distinct y k then paid F y (k+1) else 0
  let H (x y : Nat → V) := if canon k y = x then g y else 0
  unfold mass trial
  rw [← mul_sn]
  calc
    _ ≤ sumN (C.words v k) (fun x => sumN (C.words v (k+1)) (H x)) := by
      apply sn_le
      intro x hx
      by_cases simple : distinct x k
      · rw [if_pos simple]
        obtain ⟨zs,nd,le,safe⟩ := continuations F minimum (((C.mem _ _ _).mp hx).1.1)
        refine Nat.le_trans (Nat.mul_le_mul_right _ le) ?_
        rw [Nat.mul_assoc,← sn_const]
        let a := next x k
        have hh := charge nd (C.words v (k+1)) (fun _ => [()])
          (fun _ => F.w (x k) * paid F x k) (fun y _ => H x y) a (fun _ => ())
        simp only [sn_cons,sn_nil,Nat.add_zero] at hh
        apply hh
        · intro z hz _
          have eq (i) (hi : i ≤ k) : a z i = x i := if_pos hi
          have ca : canon k (a z) = x := by
            refine Eq.trans ?_ (((C.mem _ _ _).mp hx).2)
            funext i
            exact eq _ (Nat.min_le_right i k)
          have ds : distinct (a z) k := by
            intro i j ij hj
            rw [eq i (by omega),eq j hj]
            exact simple i j ij hj
          refine ⟨next_mem C hx (safe z hz).1 (safe z hz).2,by simp,?_⟩
          unfold H g
          rw [if_pos ca,if_pos ds,paid_succ,eq _ (Nat.le_refl k),paid_congr F eq]
          exact Nat.le_refl _
        · intro z _ u _ h _
          simpa [a,next,show ¬ k+1 ≤ k by omega] using congrFun h (k+1)
      · rw [if_neg simple,Nat.mul_zero]
        exact Nat.zero_le _
    _ ≤ _ := by
      rw [sn_swap]
      apply sn_le
      intro y _
      apply sn_single (C.nd v k)
      · intro x _
        unfold H
        split
        · exact Nat.le_refl _
        · exact Nat.zero_le _
      · intro x _ hx u _ hu
        have eq : canon k y = x := Classical.byContradiction fun h => hx (if_neg h)
        have eq' : canon k y = u := Classical.byContradiction fun h => hu (if_neg h)
        exact eq.symm.trans eq'

end
end StageZero.Survival

end


/-! ## SurvivalSplit -/
section

/-!
Every failed extension of a simple path returns to a previously visited
vertex. The corresponding final piece is a simple cycle, even if the
repeated vertex is the initial one. We overcount by forgetting whether
the two pieces intersect elsewhere and whether their join backtracks.
-/
namespace StageZero.Survival
open Classical
noncomputable section
variable {V : Type} {E : V → V → Prop} {x y : Nat → V} {v : V} {k j p : Nat}

def closedWeight (F : Frame E) (p : Nat) (x : Nat → V) :=
  if 3 ≤ p ∧ ∀ i j, i < j → j < p → x i ≠ x j then wt F.w x p else 0

def loss (F : Frame E) (k j : Nat) (x : Nat → V) :=
  if distinct x k ∧ x j = x (k+1) then paid F x (k+1) else 0

theorem trial_le (C : Path.Catalog E) (F : Frame E) (v : V) (k : Nat) :
    trial C F v k ≤ mass C F v (k+1) +
      sumN (List.range (k+1)) (fun i => sumN (C.words v (k+1)) (loss F k (k-i))) := by
  unfold trial mass
  rw [sn_swap,← sn_add]
  apply sn_le
  intro x _
  by_cases h : distinct x k
  · rw [if_pos h]
    by_cases h' : distinct x (k+1)
    · rw [if_pos h']; exact Nat.le_add_right _ _
    · rw [if_neg h', Nat.zero_add]
      obtain ⟨j,hj,eq⟩ : ∃ j, j ≤ k ∧ x j = x (k+1) := by
        apply Classical.byContradiction
        intro none
        apply h'
        intro a b hab hb
        rcases Nat.eq_or_lt_of_le hb with e | l
        · subst b
          exact fun eq => none ⟨a,by omega,eq⟩
        · exact h a b hab (by omega)
      have mem : k-j ∈ List.range (k+1) := List.mem_range.mpr (by omega)
      refine Nat.le_trans ?_ (sn_one mem _)
      change _ ≤ loss F k (k-(k-j)) x
      rw [show k-(k-j) = j by omega, loss, if_pos ⟨h,eq⟩]
      exact Nat.le_refl _
  · rw [if_neg h]
    exact Nat.zero_le _

theorem paid_concat (F : Frame E) (x : Nat → V) (j : Nat) (hp : 0 < p) :
    paid F x (j+p) = paid F x j * (F.w (x j) * wt F.w (fun i => x (j+i)) p) := by
  by_cases h : j = 0
  · subst j
    simp [paid,Nat.ne_of_gt hp]
  simp only [paid,if_neg h,if_neg (by omega : j+p ≠ 0),wt_concat F.w x (by omega : 0 < j) hp]
  ac_rfl

private theorem loss_cut (C : Path.Catalog E) (K : Catalog E)
    (F : Frame E) (hx : x ∈ C.words v (k+1)) (len : j+p = k+1)
    (hp : 0 < p) (live : loss F k j x ≠ 0) :
    canon j x ∈ C.words v j ∧
    canon p (fun i => x (j+i)) ∈ K.words (canon j x j) p ∧
    loss F k j x ≤
      (if distinct (canon j x) j then paid F (canon j x) j else 0) *
      (F.w (canon j x j) * closedWeight F p (canon p (fun i => x (j+i)))) := by
  obtain ⟨w,nb,root⟩ := ((C.mem _ _ _).mp hx).1
  have ok : distinct x k ∧ x j = x (k+1) := Classical.byContradiction fun h => live (if_neg h)
  have hp3 : 3 ≤ p := by
    have gh : High E 2 := fun d h h' => by have := h'.1; omega
    have := gap_of_girth F.ir gh w nb j (k+1) (by omega) (by omega) ok.2
    omega
  have ds : distinct (canon j x) j := by
    intro a b ab hb
    rw [canon_eval _ (by omega : a ≤ j),canon_eval _ hb]
    exact ok.1 a b ab (by omega)
  have ds' : ∀ a b, a < b → b < p →
      canon p (fun i => x (j+i)) a ≠ canon p (fun i => x (j+i)) b := by
    intro a b ab hb
    rw [canon_eval _ (by omega : a ≤ p),canon_eval _ (by omega : b ≤ p)]
    exact ok.1 _ _ (by omega) (by omega)
  rw [canon_eval _ (Nat.le_refl j)]
  constructor
  · apply Path.canon_mem
    exact ⟨fun i h => w i (by omega),fun i h => nb i (by omega), root⟩
  constructor
  · apply canon_mem
    refine ⟨sliceWalk w (Nat.le_of_eq len),sliceNB nb (Nat.le_of_eq len),rfl,?_⟩
    change x (j+p) = x j
    rw [len]
    exact ok.2.symm
  · rw [loss,if_pos ok, if_pos ds, closedWeight, if_pos ⟨hp3,ds'⟩,
      paid_congr F (fun _ h => canon_eval x h),wt_congr F.w (fun _ h => canon_eval (fun i => x (j+i)) h),
      ← paid_concat F x j hp,len]
    exact Nat.le_refl _

theorem loss_le (C : Path.Catalog E) (K : Catalog E)
    (F : Frame E) (v : V) (len : j+p = k+1) (hp : 0 < p) {c : Nat}
    (bound : ∀ z, F.w z * sumN (K.words z p) (closedWeight F p) ≤ c) :
    sumN (C.words v (k+1)) (loss F k j) ≤ mass C F v j * c := by
  let a (x : Nat → V) := canon j x
  let b (x : Nat → V) := canon p (fun i => x (j+i))
  let g (x y : Nat → V) := (if distinct x j then paid F x j else 0) *
      (F.w (x j) * closedWeight F p y)
  refine Nat.le_trans (charge (C.nd v (k+1)) (C.words v j) (fun u => K.words (u j) p)
    (loss F k j) g a b (fun _ hx live => loss_cut C K F hx len hp live) ?_) ?_
  · intro x hx y hy ha hb
    apply Path.word_ext C hx hy
    intro i hi
    by_cases h : i ≤ j
    · exact canon_agree ha i h
    · have e : x (j+(i-j)) = y (j+(i-j)) := canon_agree hb (i-j) (by omega)
      rwa [show j+(i-j)=i by omega] at e
  · unfold mass
    rw [← sn_mul]
    apply sn_le
    intro u _
    unfold g
    rw [mul_sn,mul_sn]
    exact Nat.mul_le_mul_left _ (bound _)

theorem recurrence (C : Path.Catalog E) (K : Catalog E)
    (F : Frame E) (minimum : ∀ a, 3 ≤ (F.nbr a).length) (v : V) (k : Nat)
    (cost : Nat → Nat)
    (bound : ∀ p, 0 < p → p ≤ k+1 → ∀ z,
      F.w z * sumN (K.words z p) (closedWeight F p) ≤ cost p) :
    F.D * mass C F v k ≤ mass C F v (k+1) +
      sumN (List.range (k+1)) (fun i => mass C F v (k-i) * cost (i+1)) := by
  refine Nat.le_trans (extend C F minimum v k) (Nat.le_trans (trial_le C F v k) ?_)
  apply Nat.add_le_add_left
  apply sn_le
  intro i hi
  have h := List.mem_range.mp hi
  exact loss_le C K F v (by omega : k-i+(i+1) = k+1) (Nat.succ_pos i)
    (bound _ (Nat.succ_pos i) (by omega))

end
end StageZero.Survival

end


/-! ## Survival -/
section

/-!
A nonempty finite graph of minimum degree three provides a finite sequence
of masses obeying the survival recurrence, positive at zero and vanishing
at the graph order. No upper limit on that order is used.
-/
namespace StageZero.Survival
open Classical
noncomputable section
variable {V : Type} {E : V → V → Prop} {x : Nat → V} {k : Nat}

theorem init_pos (C : Path.Catalog E) (F : Frame E) (v : V) :
    0 < mass C F v 0 := by
  let x (_ : Nat) := v
  have valid : Path.Valid E v 0 x := ⟨fun i hi => by omega,fun i hi => by omega,rfl⟩
  have ds : distinct (canon 0 x) 0 := by intro i j ij hj; omega
  unfold mass
  refine Nat.lt_of_lt_of_le ?_ (sn_one (Path.canon_mem C valid) _)
  simp [ds,paid]

theorem vertex_count (xs : List V) (all : ∀ v, v ∈ xs) (h : distinct x k) :
    k < xs.length := by
  let hit (i : Nat) (v : V) := if x i = v then 1 else 0
  have b : sumN (List.range (k+1)) (fun _ => 1) ≤ sumN xs (fun _ => 1) := by
    calc
      _ ≤ sumN (List.range (k+1)) (fun i => sumN xs (hit i)) := by
        apply sn_le
        intro i _
        refine Nat.le_trans ?_ (sn_one (all (x i)) _)
        simp [hit]
      _ ≤ _ := by
        rw [sn_swap]
        apply sn_le
        intro v _
        apply sn_single List.nodup_range
        · intro i _
          unfold hit
          split <;> omega
        · intro i hi h1 j hj h2
          have ei : x i = v := Classical.byContradiction fun hn => h1 (if_neg hn)
          have ej : x j = v := Classical.byContradiction fun hn => h2 (if_neg hn)
          have hi' := List.mem_range.mp hi
          have hj' := List.mem_range.mp hj
          rcases Nat.lt_trichotomy i j with l|e|g
          · exact False.elim (h i j l (by omega) (ei.trans ej.symm))
          · exact e
          · exact False.elim (h j i g (by omega) (ej.trans ei.symm))
  simpa only [sn_const,List.length_range,Nat.mul_one] using b

theorem polynomial (C : Path.Catalog E) (F : Frame E) (v : V) (xs : List V)
    (all : ∀ v, v ∈ xs) (hk : xs.length ≤ k) :
    mass C F v k = 0 := by
  refine Eq.trans ?_ (sn_zero (C.words v k))
  apply sn_congr
  intro x _
  exact if_neg fun h => Nat.not_lt_of_ge hk (vertex_count xs all h)

theorem exists_mass (F : Frame E) (xs : List V) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (minimum : ∀ v, 3 ≤ (F.nbr v).length) (cost : Nat → Nat)
    (bound : ∀ p, 0 < p → p ≤ xs.length → ∀ v,
      F.w v * sumN ((StageZero.catalog E xs all).words v p) (fun x =>
        if 3 ≤ p ∧ ∀ i j, i < j → j < p → x i ≠ x j then wt F.w x p else 0) ≤ cost p) :
    ∃ u : Nat → Nat, 0 < u 0 ∧ u xs.length = 0 ∧ ∀ n, n < xs.length →
      F.D * u n ≤ u (n+1) + sumN (List.range (n+1)) (fun i => u (n-i) * cost (i+1)) := by
  let v := xs[0]'hn
  let C := Path.catalog E xs all
  refine ⟨mass C F v,init_pos C F v,polynomial C F v xs all (Nat.le_refl _),?_⟩
  intro n h
  exact recurrence C (StageZero.catalog E xs all) F minimum v n cost
    (fun p hp le => bound p hp (by omega))

end
end StageZero.Survival

end


/-! ## LoopMass -/
section

/-! Relax the first turn of a final simple cycle. No closing turn. -/
namespace StageZero.Escape
open Classical
noncomputable section
variable {V : Type} {E : V → V → Prop} {xs : List V} {p L R : Nat}

def loops (C : Catalog E) (F : Frame E) (p : Nat) (v : V) :=
  F.w v * sumN (C.words v p) (fun x =>
    if 3 ≤ p ∧ ∀ i j, i < j → j < p → x i ≠ x j then wt F.w x p else 0)

theorem loop_charge (C : Catalog E) (F : Frame E) (v : V) (hp : 0 < p) :
    loops C F p v ≤ F.w v * sumN (F.nbr v) (fun i =>
      sumN (F.nbr v) (Path.simpleRet C F p v i)) := by
  unfold loops Path.simpleRet
  apply Nat.mul_le_mul_left
  conv => rhs; arg 2; ext i; rw [sn_swap]
  rw [sn_swap (F.nbr v) (C.words v p)]
  apply sn_le
  intro x hx
  obtain ⟨walk,_,r,s⟩ := ((C.mem _ _ _).mp hx).1
  have first := walk 0 hp
  have last := walk (p-1) (by omega)
  rw [r] at first
  rw [Nat.sub_add_cancel hp,s] at last
  refine Nat.le_trans ?_ (sn_one ((F.mem _ _).mpr first) _)
  refine Nat.le_trans ?_ (sn_one ((F.mem _ _).mpr (F.symm last)) _)
  simp [entry]

theorem ones (ys : List V) (A : mat V) (a : Bound ys A L R) :
    L * sumN ys (fun i => sumN ys (A i)) ≤ R * ys.length := by
  have h := a.bilin (fun _ => 1) (fun _ => 1)
  simp only [energy,act,Nat.one_mul,Nat.mul_one,sn_const,Nat.mul_add,
    Nat.mul_assoc] at h
  change L * sumN ys (fun i => sumN ys (fun j => A i j)) ≤ _
  omega

theorem local_bound (F : Frame E) (all : ∀ v, v ∈ xs) (hp : 0 < p)
    (a : (Path.simpleRadius F xs all p).upper L R) (v : V) :
    L * loops (catalog E xs all) F p v ≤ 2 * R * F.D^p := by
  have h : F.w v * (F.nbr v).length ≤ 2*F.D := by
    have h₁ := F.two_le v
    have h₂ := F.degree_le v
    rw [Nat.mul_comm]
    have h₃ := Nat.mul_le_mul_right (F.w v)
      (show (F.nbr v).length ≤ (F.nbr v).length-1+1 from by omega)
    rw [Nat.add_mul,Nat.one_mul] at h₃
    omega
  refine Nat.le_trans (Nat.mul_le_mul_left L (loop_charge _ _ _ hp)) ?_
  rw [Nat.mul_left_comm]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (ones _ _ (a v))) ?_
  calc
    _ = (F.w v * (F.nbr v).length) * (R * F.D^(p-1)) := by ac_rfl
    _ ≤ 2*F.D * (R * F.D^(p-1)) := Nat.mul_le_mul_right _ h
    _ = _ := by
      conv => rhs; rw [← Nat.sub_add_cancel hp,Nat.pow_succ]
      ac_rfl

def peak (ys : List V) (f : V → Nat) : Nat :=
  ys.foldr (fun v r => max (f v) r) 0

theorem peak_le {f : V → Nat} {ys : List V} (h : ∀ v, v ∈ ys → L * f v ≤ R) :
    L * peak ys f ≤ R := by
  induction ys with
  | nil => simp [peak]
  | cons v vs ih =>
    change L * max (f v) (peak vs f) ≤ R
    rcases Nat.le_total (f v) (peak vs f) with a|a
    · rw [Nat.max_eq_right a]
      exact ih (fun w hw => h w (List.mem_cons_of_mem v hw))
    · rw [Nat.max_eq_left a]
      exact h v List.mem_cons_self

theorem le_peak {v : V} {ys : List V} (h : v ∈ ys) (f : V → Nat) : f v ≤ peak ys f := by
  induction ys with
  | nil => simp at h
  | cons w ws ih =>
    change f v ≤ max (f w) (peak ws f)
    rcases List.mem_cons.mp h with rfl|m
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih m) (Nat.le_max_right _ _)

end
end StageZero.Escape

end


/-! ## SurvivalEnd -/
section

/-!
An elementary finite terminal test for minimum degree at least three.
The prefactor of the growth rate is a ratio A/B. No upper bound on the
graph order, no inverse series, and no limit or determinant are needed.
-/
namespace StageZero.Survival
open Escape
variable {V : Type} {E : V → V → Prop}
variable {n m i A B M D : Nat} {u cost w : Nat → Nat}

theorem earlier (ih : ∀ l, l < n → A*D*u l ≤ B*u (l+1)) (hi : i ≤ n) :
    (A*D)^i*u (n-i) ≤ B^i*u n := by
  induction i with
  | zero => simp
  | succ i h =>
    rw [Nat.pow_succ,Nat.mul_assoc]
    have rs := ih (n-(i+1)) (by omega)
    rw [show n-(i+1)+1=n-i by omega] at rs
    refine Nat.le_trans (Nat.mul_le_mul_left _ rs) ?_
    rw [Nat.mul_left_comm,Nat.pow_succ',Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (h (by omega))

theorem delay_cost (hA : 0 < A) (hB : 0 < B) (hD : 0 < D)
    (ratio : (A*D)^i*u (n-i) ≤ B^i*u n)
    (bound : M*B^i*cost (i+1) ≤ 2*(w i*A^i)*D^(i+1)) :
    M * (u (n-i) * cost (i+1)) ≤ 2*D*u n*w i := by
  have h := Nat.mul_le_mul ratio bound
  apply Nat.le_of_mul_le_mul_left (c := (A*D)^i*B^i) _
    (Nat.mul_pos (Nat.pow_pos (Nat.mul_pos hA hD)) (Nat.pow_pos hB))
  simpa only [Nat.mul_pow,Nat.pow_succ D,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    using h

theorem upto (w : Nat → Nat) (le : n ≤ m) :
    sumN (List.range n) w ≤ sumN (List.range m) w := by
  induction m with
  | zero => simp [show n=0 by omega]
  | succ m h =>
    rcases Nat.eq_or_lt_of_le le with e|l
    · rw [e]; exact Nat.le_refl _
    refine Nat.le_trans (h (by omega)) ?_
    rw [List.range_succ]
    suffices h : ∀ ys, sumN ys w ≤ sumN (ys ++ [m]) w from h _
    intro ys
    induction ys with
    | nil => simp
    | cons y ys ih => simpa only [List.cons_append,sn_cons] using Nat.add_le_add_left ih (w y)

private theorem compare {X Y Z : Nat} (h : M*D*X ≤ M*Y + 2*D*X*Z)
    (b : A*M+2*B*Z ≤ B*M) (hM : 0 < M) : A*D*X ≤ B*Y := by
  have h₁ := Nat.mul_le_mul_right (D*X) b
  have h₂ := Nat.mul_le_mul_left B h
  rw [Nat.add_mul] at h₁
  rw [Nat.mul_add] at h₂
  have h₃ : M*(A*D*X) + 2*B*Z*(D*X) ≤ M*(B*Y) + 2*B*Z*(D*X) := by
    calc
      _ = A*M*(D*X)+2*B*Z*(D*X) := by ac_rfl
      _ ≤ B*M*(D*X) := h₁
      _ = B*(M*D*X) := by ac_rfl
      _ ≤ B*(M*Y)+B*(2*D*X*Z) := h₂
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right h₃) hM

theorem growth (hA : 0 < A) (hB : 0 < B) (hM : 0 < M) (hD : 0 < D)
    (rec : ∀ n, n < m → D*u n ≤ u (n+1) +
      sumN (List.range (n+1)) (fun i => u (n-i) * cost (i+1)))
    (bound : ∀ i, i < m → M*B^i*cost (i+1) ≤ 2*(w i*A^i)*D^(i+1))
    (budget : A*M + 2*B*sumN (List.range m) w ≤ B*M)
    (hn : n < m) : A*D*u n ≤ B*u (n+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have short (i : Nat) (hi : i ∈ List.range (n+1)) :
        M * (u (n-i) * cost (i+1)) ≤ 2*D*u n*w i := by
      have h := List.mem_range.mp hi
      exact delay_cost hA hB hD (earlier (fun l lt => ih l lt (by omega)) (by omega))
        (bound i (by omega))
    have paid := sn_le short
    rw [mul_sn,mul_sn] at paid
    have hr := Nat.mul_le_mul_left M (rec n hn)
    rw [← Nat.mul_assoc,Nat.mul_add] at hr
    apply compare _ budget hM
    exact Nat.le_trans hr (Nat.add_le_add_left (Nat.le_trans paid
      (Nat.mul_le_mul_left _ (upto w hn))) _)

theorem scalar_end (hA : 0 < A) (hB : 0 < B) (hM : 0 < M) (hD : 0 < D)
    (init : 0 < u 0) (last : u m = 0)
    (rec : ∀ n, n < m → D*u n ≤ u (n+1) +
      sumN (List.range (n+1)) (fun i => u (n-i) * cost (i+1)))
    (bound : ∀ i, i < m → M*B^i*cost (i+1) ≤ 2*(w i*A^i)*D^(i+1))
    (budget : A*M + 2*B*sumN (List.range m) w ≤ B*M) : False := by
  have r := earlier (n := m) (u := u) (fun _ l => growth hA hB hM hD rec bound budget l)
    (Nat.le_refl m)
  rw [Nat.sub_self,last,Nat.mul_zero] at r
  exact Nat.not_le_of_lt (Nat.mul_pos (Nat.pow_pos (Nat.mul_pos hA hD)) init) r

theorem no_small_cycles (F : Frame E) (xs : List V) (all : ∀ v, v ∈ xs)
    (hn : 0 < xs.length) (minimum : ∀ v, 3 ≤ (F.nbr v).length)
    (hA : 0 < A) (hB : 0 < B) (hM : 0 < M)
    (radii : ∀ i, i < xs.length →
      (Path.simpleRadius F xs all (i+1)).upper (M*B^i) (w i*A^i))
    (budget : A*M + 2*B*sumN (List.range xs.length) w ≤ B*M) : False := by
  let cost := fun p => peak xs (loops (catalog E xs all) F p)
  obtain ⟨u,init,last,rec⟩ := exists_mass F xs all hn minimum cost
    (fun p _ _ v => le_peak (all v) (loops (catalog E xs all) F p))
  exact scalar_end hA hB hM F.pos init last rec
    (fun i hi => peak_le (fun v _ => local_bound F all (Nat.succ_pos i) (radii i hi) v))
    budget

end StageZero.Survival

end


/-! ## WideRates -/
section

/-!
Finite rational rates for the proposed Wide induction.
At i ≥ 1 the next rate adds 32768(i+1)/T_i to the current rate.
Rates are recorded as numerator over denominator, without reducing.
-/
namespace StageZero.WideRates
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 70000

def T : Nat → Nat
  | 0 => 65536
  | i+1 => 32768 * T i

def den (i : Nat) := 1000000 * T i

def num : Nat → Nat
  | 0 => 707200 * T 0
  | 1 => 999460 * T 1
  | i+2 => 32768 * (num (i+1) + 32768*1000000*(i+2))

theorem T_power (i : Nat) : T i = 2^(16+15*i) := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [T,ih, Nat.mul_succ,← Nat.add_assoc,Nat.pow_add 2 (16+15*i),Nat.mul_comm]

theorem tpos (i : Nat) : 0 < T i := by rw [T_power]; exact Nat.pow_pos (by decide)

theorem dpos (i : Nat) : 0 < den i := Nat.mul_pos (by decide) (tpos _)

theorem den_succ (i : Nat) : den (i+1) = 32768*den i := by
  unfold den
  rw [T,Nat.mul_left_comm]

theorem reserves (i : Nat) :
    999460*T (i+1) ≤ num (i+1) ∧
    num (i+1) + 33000*1000000*(i+2) ≤ 999491*T (i+1) := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [num,show T (i+1+1) = 32768*T (i+1) from rfl]
    omega

theorem bounds (i : Nat) :
    0 < num i ∧ 1000000*num i ≤ 999491*den i ∧ num i ≤ den i ∧
    (0 < i → 999460*den i ≤ 1000000*num i) := by
  unfold den
  have t := tpos i
  cases i with
  | zero => simp only [num]; omega
  | succ i =>
    have r := reserves i
    omega

theorem comparison (i : Nat) :
    num i*den (i+1) < num (i+1)*den i := by
  cases i with
  | zero => decide
  | succ i =>
    rw [den_succ (i+1),show num (i+1+1) = 32768 * (num (i+1) + 32768*1000000*(i+2)) from rfl,Nat.mul_left_comm]
    rw [← Nat.mul_assoc]
    apply Nat.mul_lt_mul_of_pos_right _ (dpos _)
    omega

private theorem room (i : Nat) :
    512 * (32704*(i+2)) ≤ T (i+1) := by
  induction i with
  | zero => decide
  | succ i ih => rw [show T (i+1+1) = 32768*T (i+1) from rfl]; omega

private theorem blocks (i : Nat) :
    ∃ m : Nat, m*(32704*(i+2)) ≤ T (i+1) ∧
      num (i+1) ≤ m*(32768*1000000*(i+2)) := by
  let n := 32704*(i+2)
  let t := T (i+1)
  let m := t/n
  have hn : 0 < n := by unfold n; omega
  have mh : 512 ≤ m := (Nat.le_div_iff_mul_le hn).mpr (room i)
  have div : n*m+t%n=t := Nat.div_add_mod _ _
  have mod : t%n < n := Nat.mod_lt _ hn
  refine ⟨m,by rw [Nat.mul_comm]; change n*m ≤ t; omega,?_⟩
  have l := Nat.mul_le_mul_right (i+2) mh
  have e : t ≤ 32768*(m*(i+2)) := by
    unfold n at div mod
    rw [Nat.mul_assoc,Nat.mul_comm (i+2)] at div
    omega
  have r : num (i+1) + 33000*1000000*(i+2) ≤ 999491*t := (reserves i).2
  rw [Nat.mul_left_comm m]
  omega

private theorem bernoulli (p q m : Nat) : p^m * (p+m*q) ≤ p*(p+q)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : p * (p+m.succ*q) ≤ (p+m*q)*(p+q) := by
      rw [Nat.succ_mul,Nat.mul_add p,Nat.mul_add p,Nat.mul_add _ p,
        Nat.add_mul, Nat.add_mul p, Nat.mul_comm (m*q) p]
      omega
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ h)
    rw [← Nat.mul_assoc, ← Nat.mul_assoc p]
    exact Nat.mul_le_mul_right _ ih

private theorem double {p q m : Nat} (hp : 0 < p) (h : p ≤ m*q) :
    2*p^m ≤ (p+q)^m := by
  apply Nat.le_of_mul_le_mul_left _ hp
  apply Nat.le_trans _ (bernoulli _ _ m)
  rw [Nat.mul_comm _ (2*p^m),Nat.mul_comm 2, Nat.mul_assoc,Nat.two_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left h _)

private theorem growth {p q m t n : Nat} (hp : 0 < p) (h : p ≤ m*q) (fit : m*n ≤ t) :
    2^n*p^t ≤ (p+q)^t := by
  have l := Nat.pow_le_pow_left (double hp h) n
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at l
  have r := Nat.pow_le_pow_left (Nat.le_add_right p q) (t-m*n)
  have z := Nat.mul_le_mul l r
  rwa [Nat.mul_assoc,← Nat.pow_add,← Nat.pow_add, Nat.add_sub_of_le fit] at z

theorem first :
    2^32704 * 707200^65536 ≤ 999460^65536 := by decide +kernel

theorem gain (i : Nat) :
    2^(32704*(i+1)) * (num i * den (i+1)) ^ T i ≤ (num (i+1) * den i)^T i := by
  cases i with
  | zero =>
    rw [show num 0 * den 1=707200*(T 0*den 1) by decide,
      show num 1 * den 0=999460*(T 0*den 1) by decide,
      Nat.mul_pow 707200,Nat.mul_pow 999460,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ first
  | succ i =>
    obtain ⟨m,fit,h⟩ := blocks i
    have g := growth (bounds _).1 h fit
    rw [den_succ (i+1),
      show num (i+1+1)=32768*(num (i+1)+32768*1000000*(i+2)) from rfl,
      Nat.mul_comm 32768 (_ + _),Nat.mul_assoc (_ + _),
      Nat.mul_pow (num (i+1)),Nat.mul_pow (_ + _),← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ g

/-- The reserve T_i² times the inverse ratio to power T_i is at most
    2^(-4-6i) times the placement budget reciprocal. -/
theorem reserve_cap (i : Nat) :
    2^(4+6*i) * 2^(32668*(i+1)) * T i^2 * (num i * den (i+1)) ^ T i ≤
      (num (i+1) * den i)^T i := by
  have eq : 2^(4+6*i) * 2^(32668*(i+1)) * T i^2 = 2^(32704*(i+1)) := by
    rw [T_power,← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add]
    congr 1
    omega
  rw [eq]
  exact gain i

theorem jump (i : Nat) :
    19000 * (den i*den (i+1)) + T i * (num i * den (i+1)) ≤
      T i * (num (i+1) * den i) := by
  cases i with
  | zero => decide
  | succ i =>
    have e : T (i+1) * (num (i+1+1)*den (i+1)) =
        32768*(i+2) * (den (i+1)*den (i+1+1)) +
        T (i+1) * (num (i+1) * den (i+1+1)) := by
      rw [show num (i+1+1)=32768*(num (i+1)+32768*1000000*(i+2)) from rfl,
        den_succ (i+1)]
      unfold den
      rw [Nat.mul_add 32768,Nat.add_mul, Nat.mul_add]
      ac_rfl
    rw [e]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

private theorem gap_scalar {p q s t : Nat}
    (pt : p ≤ s) (qt : q ≤ s)
    (jump' : 19000*s+t*p ≤ t*q) (large : 3*s ≤ 2*(p+q)) :
    10000*(s*s+q*q)+t*(p*p) ≤ t*(q*q) := by
  have h := Nat.mul_le_mul_right (p+q) jump'
  have v := Nat.mul_le_mul_left s large
  have z := Nat.mul_le_mul qt qt
  have l := Nat.mul_le_mul pt pt
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm s 2,Nat.mul_left_comm s 3,
    Nat.mul_comm q p] at h v
  omega

theorem squared_gap (i : Nat) :
    let p := num i * den (i+1)
    let q := num (i+1) * den i
    let s := den i * den (i+1)
    10000*(s*s+q*q)+T i*(p*p) ≤ T i*(q*q) := by
  have l := Nat.mul_le_mul_right (den (i+1)) (bounds i).2.2.1
  have r := Nat.mul_le_mul_right (den i) (bounds (i+1)).2.2.1
  rw [Nat.mul_comm (den (i+1))] at r
  have b : 3*(den i*den (i+1)) ≤ 2*(num i*den (i+1) + num (i+1)*den i) := by
    cases i with
    | zero => decide
    | succ i =>
      have a := Nat.mul_le_mul_right (den (i+1+1)) ((bounds (i+1)).2.2.2 (by omega))
      have z := Nat.mul_le_mul_right (den (i+1)) ((bounds (i+1+1)).2.2.2 (by omega))
      rw [Nat.mul_assoc,Nat.mul_assoc] at a z
      rw [Nat.mul_comm (den (i+1+1))] at z
      omega
  exact gap_scalar l r (jump i) b

end StageZero.WideRates

end


/-! ## Bands -/
section

/-!
Combining the simple-cycle estimates from completed scales. We use the
same denominator for every duration at the current scale, multiplying
the old numerators by the denominator ratio on each extension. The
latest band costs at most T_(i+1)^2 in the weighted sum. A geometric
integer reserve pays for all later extensions.
-/
namespace StageZero.Bands
open WideRates
set_option exponentiation.threshold 70000
set_option maxHeartbeats 2000000

def M (i : Nat) : Nat := 2^(8000*i)

def weight : Nat → Nat → Nat
  | 0, _ => 0
  | i+1, d => if d < T i then 2^8000 * weight i d else 1

def AtStage (r : Nat → NNcut) (i : Nat) : Prop :=
  ∀ d, T i ≤ d → d < T (i+1) →
    (r (d+1)).upper (M (i+1)*den (i+1)^d) (num (i+1)^d)

theorem M_pos (i : Nat) : 0 < M i := Nat.pow_pos (by decide)

theorem M_step (i : Nat) : M (i+1) = 2^8000 * M i := by
  rw [M, M, Nat.mul_succ, Nat.add_comm, Nat.pow_add]

theorem size_step (i : Nat) : T i ≤ T (i+1) := by
  rw [show T (i+1) = 32768 * T i from rfl]
  omega

variable {i d : Nat} {r : Nat → NNcut}

theorem collect (base : ∀ d, d < 65536 → (r (d+1)).upper 1 0)
    (done : ∀ j, j < i → AtStage r j) (hd : d < T i) :
    (r (d+1)).upper (M i*den i^d) (weight i d*num i^d) := by
  induction i with
  | zero =>
    exact (r (d+1)).mono (by decide) (Nat.mul_pos (M_pos _) (Nat.pow_pos (dpos _)))
      (by rw [Nat.zero_mul]; exact Nat.zero_le _) (base d hd)
  | succ i ih =>
    rw [weight]
    by_cases h : d < T i
    · rw [if_pos h]
      specialize ih (fun j hj => done j (by omega)) h
      apply (r (d+1)).mono (Nat.mul_pos (M_pos _) (Nat.pow_pos (dpos _)))
        (Nat.mul_pos (M_pos _) (Nat.pow_pos (dpos _))) _ ih
      have a := Nat.pow_le_pow_left (Nat.le_of_lt (comparison i)) d
      rw [Nat.mul_pow, Nat.mul_pow] at a
      rw [M_step]
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl :
          weight i d*num i^d*(2^8000*M i*den (i+1)^d) =
            (2^8000*M i*weight i d)*(num i^d*den (i+1)^d)))
        (Nat.le_trans (Nat.mul_le_mul_left _ a) (Nat.le_of_eq (by ac_rfl)))
    · rw [if_neg h, Nat.one_mul]
      exact done i (Nat.lt_succ_self _) d (Nat.le_of_not_lt h) hd

def spent (i : Nat) : Nat :=
  sumN (List.range (T i)) (fun d => (d+1)*weight i d)

theorem spent_step (i : Nat) :
    spent (i+1) ≤ 2^8000*spent i + T (i+1)^2 := by
  let s := List.range (T i)
  let u := (List.range (T (i+1)-T i)).map (fun d => T i+d)
  have split : List.range (T (i+1)) = s ++ u := by
    unfold s u
    rw [← List.range_add, Nat.add_sub_of_le (size_step i)]
  unfold spent
  rw [split, sn_append]
  apply Nat.add_le_add
  · rw [← mul_sn]
    apply sn_le
    intro d hd
    rw [weight, if_pos (List.mem_range.mp hd), Nat.mul_left_comm]
    exact Nat.le_refl _
  · have bound : sumN u (fun d => (d+1)*weight (i+1) d) ≤
        sumN u (fun _ => T (i+1)) := by
      apply sn_le
      intro d hd
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
      have := List.mem_range.mp he
      rw [weight, if_neg (by omega), Nat.mul_one]
      omega
    rw [sn_const, Nat.pow_two] at *
    exact Nat.le_trans bound (Nat.mul_le_mul_right _ (by
      simp only [u,List.length_map,List.length_range]
      exact Nat.sub_le _ _))

private theorem reserve (i : Nat) :
    1000000*T (i+1)^2 + 2^(40*(i+1)) ≤ 2^8000*2^(40*i) := by
  have a : 1000000*T (i+1)^2 ≤ 2^(83+40*i) := by
    rw [T_power, ← Nat.pow_mul]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 1000000 ≤ 2^20))
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have b : 2^(40*(i+1)) ≤ 2^(83+40*i) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_trans (Nat.add_le_add a b)
  rw [← Nat.two_mul, Nat.mul_comm 2, ← Nat.pow_succ, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem with_reserve (i : Nat) :
    1000000*spent i + 2^(40*i) ≤ M i := by
  induction i with
  | zero =>
    have h : spent 0 = 0 := by simp [spent,weight]
    rw [h]
    decide
  | succ i ih =>
    calc
      _ ≤ 1000000*(2^8000*spent i + T (i+1)^2) + 2^(40*(i+1)) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (spent_step i)) _
      _ = 2^8000*(1000000*spent i) + (1000000*T (i+1)^2 + 2^(40*(i+1))) := by
        rw [Nat.mul_add, Nat.mul_left_comm 1000000, Nat.add_assoc]
      _ ≤ 2^8000*(1000000*spent i) + 2^8000*2^(40*i) :=
        Nat.add_le_add_left (reserve i) _
      _ ≤ M (i+1) := by
        rw [← Nat.mul_add, M_step]
        exact Nat.mul_le_mul_left _ ih

theorem budget (i : Nat) :
    1000000*sumN (List.range (T i)) (fun d => (d+1)*weight i d) ≤ M i :=
  Nat.le_trans (Nat.le_add_right _ _) (with_reserve i)

theorem prefix_budget {n : Nat} (hi : n ≤ T i) :
    1000000*sumN (List.range n) (weight i) ≤ M i := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) (budget i)
  refine Nat.le_trans (Survival.upto _ hi) ?_
  apply sn_le
  intro d _
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem terminal_budget {n : Nat} (hi : n ≤ T i) :
    num i*M i + 2*den i*sumN (List.range n) (weight i) ≤ den i*M i := by
  have a := Nat.mul_le_mul_right (M i) (bounds i).2.1
  have b := Nat.mul_le_mul_left (den i) (prefix_budget hi)
  rw [Nat.mul_assoc, Nat.mul_assoc] at a
  rw [Nat.mul_left_comm] at b
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1000000)
  rw [Nat.mul_add, Nat.mul_assoc 2, Nat.mul_left_comm 1000000 2]
  omega

variable {V : Type} {E : V → V → Prop} {xs : List V}

theorem cycle_budget (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (g : High E 65536) (done : ∀ j, j < i → AtStage (Path.simpleRadius F xs all) j) :
    (∀ d, d < T i → (Path.simpleRadius F xs all (d+1)).upper
      (M i*den i^d) (weight i d*num i^d)) ∧
    1000000*sumN (List.range (T i)) (fun d => (d+1)*weight i d) ≤ M i := by
  refine ⟨fun _ hd => collect ?_ done hd, budget i⟩
  intro d hd
  exact Path.simpleRadius_le F nd all (Nat.succ_pos d) (by decide : 0 < 1)
    (short_radius F xs nd all g (Nat.succ_pos d) hd)

theorem finish (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (g : High E 65536) (hn : 0 < xs.length) (minimum : ∀ v, 3 ≤ (F.nbr v).length)
    (enough : xs.length ≤ T i)
    (done : ∀ j, j < i → AtStage (Path.simpleRadius F xs all) j) : False :=
  Survival.no_small_cycles F xs all hn minimum (bounds i).1 (dpos i) (M_pos i)
    (fun d hd => (cycle_budget F nd all g done).1 d (Nat.lt_of_lt_of_le hd enough))
    (terminal_budget enough)

end StageZero.Bands

end


/-! ## GlueGain -/
section

/-!
The next band and placement cost from a uniform legal-column estimate.
The comparison uses the full interval endpoint 2^(16333*(i+1)), with
no loss from non-reduced rate fractions. X/Y names the input multiplier
2*((num i / den i)/(z/d))^t at the anchor t = T i / 2.
-/
namespace StageZero.GlueGain
open Classical WideRates Bands
noncomputable section
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 70000

variable {V : Type} {E : V → V → Prop} {xs : List V} {F : Frame E}
  {C : Path.Catalog E} {i t N j z d k U R H : Nat}

def X (i t d : Nat) := 2 * (num i)^t * d^t
def Y (i t z : Nat) := (den i)^t * z^t

theorem simple_entry (C : Path.Catalog E) (D : Catalog E) (F : Frame E)
    (v a b : V) (h : H < k) :
    Path.simpleRet D F k v a b ≤ Path.legal C F H k (v,a) (b,v) := by
  rw [← LegalRec.ret_legal F (⟨D⟩ : LegalRec.Book E H) C v a b h]
  simp only [LegalRec.ret,LegalRec.Book.words,sn_filter,Path.simpleRet,decide_eq_true_eq]
  apply sn_le
  intro x hx
  split
  · next e =>
    have root := ((D.mem _ _ _).mp hx).1.2.2
    have loose := (LegalRec.simple_iff (Nat.le_refl k) (root.1.trans root.2.symm)).mpr e.2
    have ok : LegalRec.Loose x k H := fun a b p => Nat.lt_trans h (loose a b p)
    rw [if_pos ok]
    exact Nat.le_refl _
  · exact Nat.zero_le _

theorem simple_le_legal (C : Path.Catalog E) (F : Frame E) (all : ∀ v, v ∈ xs)
    (h : H < k) :
    (Path.simpleRadius F xs all k).Le (LegalRec.legalRadius C F xs all H k) := by
  intro l r _ bound v
  exact Bound.of_le (fun a _ b _ => simple_entry C _ F v a b h) (bound v)

theorem legal_root (all : ∀ v, v ∈ xs)
    (bound : Path.ColumnBound F xs (Path.legal C F H (j+1)) j U R) :
    (LegalRec.legalRadius C F xs all H (j+1)).upper U R := by
  intro v u
  refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) (bound v u)
  exact sn_one (all v) (fun a => StageZero.energy (F.nbr a)
    (fun b => Path.run F (Path.legal C F H (j+1)) v u (a,b)))

theorem gain_any (i : Nat) (rate : num (i+1)*d ≤ z*den (i+1)) :
    2^(32704*(i+1)) * (num i*d)^(T i) ≤ (den i*z)^(T i) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (dpos (i+1)) : 0 < den (i+1)^T i)
  have a := Nat.mul_le_mul_right (d^(T i)) (gain i)
  have b := Nat.pow_le_pow_left (Nat.mul_le_mul_left (den i) rate) (T i)
  simp only [Nat.mul_pow,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at a b ⊢
  exact Nat.le_trans a b

theorem anchor_gain (ht : T i = 2*t) (rate : num (i+1)*d ≤ z*den (i+1)) :
    2^(16352*(i+1)) * ((num i)^t*d^t) ≤ Y i t z := by
  have h := gain_any i rate
  rw [ht,show 2*t=t*2 by omega,show 32704*(i+1)=16352*(i+1)*2 by omega,
    Nat.pow_mul 2 (16352*(i+1)) 2,Nat.pow_mul (num i*d) t 2,Nat.pow_mul (den i*z) t 2] at h
  apply EuclidNat.root
  unfold Y
  simp only [Nat.pow_two,Nat.mul_pow,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at h ⊢
  exact h

theorem placement (ht : T i = 2*t) (rate : num (i+1)*d ≤ z*den (i+1))
    (hk : k ≤ 2^(16333*(i+1))) :
    16*k*k*(X i t d*X i t d) ≤ Y i t z * Y i t z := by
  have h : 8*k ≤ 2^(16352*(i+1)) := by
    apply Nat.le_trans (Nat.mul_le_mul_left 8 hk)
    rw [show 8 = 2^3 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have b := Nat.le_trans (Nat.mul_le_mul_right ((num i)^t*d^t) h) (anchor_gain ht rate)
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul b b)
  unfold X
  rw [show 16=4*4 by decide,show 8=4*2 by decide]
  ac_rfl

theorem margin (ht : T i = 2*t) (rate : num (i+1)*d ≤ z*den (i+1)) :
    X i t d * M (i+1) ≤ Y i t z := by
  have b : 2*M (i+1) ≤ 2^(16352*(i+1)) := by
    rw [M,Nat.mul_comm,← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have m := Nat.mul_le_mul_right ((num i)^t*d^t) b
  apply Nat.le_trans _ (anchor_gain ht rate)
  unfold X
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at m ⊢
  exact m

theorem next_band (all : ∀ v, v ∈ xs) (ht : T i = 2*t) (hn : T (i+1) ≤ N)
    (h : ∀ j, t ≤ j → j ≤ N →
      Path.ColumnBound F xs (Path.legal C F (T i) (j+1)) j
        (Y i t (num (i+1))*den (i+1)^j) (X i t (den (i+1))*num (i+1)^j)) :
    AtStage (Path.simpleRadius F xs all) i := by
  intro j hj hu
  have hp : 0 < Y i t (num (i+1)) :=
    Nat.mul_pos (Nat.pow_pos (dpos _)) (Nat.pow_pos (bounds _).1)
  have hc := h j (by omega) (by omega)
  have hs := simple_le_legal C F all (Nat.lt_succ_of_le hj)
    (Nat.mul_pos hp (Nat.pow_pos (dpos _))) (legal_root all hc)
  apply (Path.simpleRadius F xs all (j+1)).mono
    (Nat.mul_pos hp (Nat.pow_pos (dpos _))) (Nat.mul_pos (M_pos _) (Nat.pow_pos (dpos _))) _ hs
  have b := margin ht (Nat.le_refl (num (i+1)*den (i+1)))
  have m := Nat.mul_le_mul_right (num (i+1)^j*den (i+1)^j) b
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at m ⊢
  exact m

end
end StageZero.GlueGain

end


/-! ## LowGain -/
section

/-!
Squaring the reserve by splitting a simple return at a shared edge.
The legal columns stop at N, but the product covers every transition
index through 2*N, including 2*N itself. Only the strict prefix is
needed for the next band. Rates need not be reduced fractions.
-/
namespace StageZero.Low
noncomputable section
set_option maxHeartbeats 1000000

variable {V : Type} {E : V → V → Prop} {xs : List V} {F : Frame E}
    {C : Path.Catalog E} {H t N j A B z d z' d' M k : Nat}

theorem gain_mono (hd : 0 < d) (rate : z*d' ≤ d*z')
    (gain : 4*M*(A*d)^H ≤ (z*B)^H) :
    4*M*(A*d')^H ≤ (z'*B)^H := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hd : 0 < d^H)
  have a := Nat.mul_le_mul_right (d'^H) gain
  have b := Nat.pow_le_pow_left (Nat.mul_le_mul_right B rate) H
  simp only [Nat.mul_pow,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at a b ⊢
  exact Nat.le_trans a b

theorem square_gain (ht : H = 2*t) (gain : 4*M*(A*d)^H ≤ (z*B)^H) :
    M*((2*A^t*d^t)*(2*A^t*d^t)) ≤ (B^t*z^t)*(B^t*z^t) := by
  rw [ht, Nat.mul_comm 2 t, Nat.pow_mul (A*d) t 2, Nat.pow_mul (z*B) t 2] at gain
  simp only [show 4=2*2 by decide,Nat.pow_two,Nat.mul_pow,Nat.mul_assoc,
    Nat.mul_left_comm,Nat.mul_comm] at gain ⊢
  exact gain

theorem placement (ht : H = 2*t) (hd : 0 < d)
    (gain : 4*M*(A*d)^H ≤ (z*B)^H) (slots : 16*k*k ≤ M)
    (rate : z*d' ≤ d*z') :
    16*k*k*((2*A^t*d'^t)*(2*A^t*d'^t)) ≤ (B^t*z'^t)*(B^t*z'^t) :=
  Nat.le_trans (Nat.mul_le_mul_right _ slots) (square_gain ht (gain_mono hd rate gain))

theorem shared_band {X Y : Nat} (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (ht : H = 2*t) (hy : 0 < Y) (hd : 0 < d) (hm : 0 < M)
    (reserve : M*(X*X) ≤ Y*Y)
    (columns : ∀ a, t ≤ a → a ≤ N →
      Path.ColumnBound F xs (Path.legal C F H (a+1)) a (Y*d^a) (X*z^a))
    (lo : H ≤ j) (hi : j ≤ 2*N) :
    (Path.simpleRadius F xs all (j+1)).upper (M*d^j) (z^j) := by
  let p := j/2
  let q := j-p
  have len : p+q=j := by unfold q p; omega
  have g := Path.glue_radius_shared nd all
    (columns p (by unfold p; omega) (by unfold p; omega))
    (columns q (by unfold q p; omega) (by unfold q p; omega))
  rw [len] at g
  have lhs : 0 < Y*d^p*(Y*d^q) :=
    Nat.mul_pos (Nat.mul_pos hy (Nat.pow_pos hd)) (Nat.mul_pos hy (Nat.pow_pos hd))
  have e := GlueGain.simple_le_legal C F all (Nat.lt_succ_of_le lo) lhs g
  apply (Path.simpleRadius F xs all (j+1)).mono lhs (Nat.mul_pos hm (Nat.pow_pos hd)) _ e
  rw [← len,Nat.pow_add,Nat.pow_add]
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
    Nat.mul_le_mul_right (z^p*z^q*d^p*d^q) reserve

theorem next_band (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (ht : H = 2*t) (hb : 0 < B) (hz : 0 < z) (hd : 0 < d) (hm : 0 < M)
    (gain : 4*M*(A*d)^H ≤ (z*B)^H)
    (columns : ∀ a, t ≤ a → a ≤ N →
      Path.ColumnBound F xs (Path.legal C F H (a+1)) a
        (B^t*z^t*d^a) (2*A^t*d^t*z^a))
    (j : Nat) (lo : H ≤ j) (hi : j < 2*N) :
    (Path.simpleRadius F xs all (j+1)).upper (M*d^j) (z^j) :=
  shared_band nd all ht (Nat.mul_pos (Nat.pow_pos hb) (Nat.pow_pos hz)) hd hm
    (square_gain ht gain) columns lo (Nat.le_of_lt hi)

end
end StageZero.Low

end


/-! ## LowGrid -/
section

/-!
A finite substitute for a positive root or an attained maximum over
test vectors. A monotone family of rational upper bounds includes all
columns, with no rational approximation of an operator norm required.
Move in integer numerator steps at one fixed denominator. A failed
base comparison therefore supplies a successful nearby comparison
with an almost touching index. The rate need not be at most one.
-/
namespace StageZero.LowGrid
variable {t N A B C D : Nat} {y n M : Nat}

private theorem loss (M y : Nat) (h : M ≤ y+1) (n : Nat) :
    M*(y+1)^n ≤ M*y^n + n*(y+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := Nat.mul_le_mul_right (y+1) ih
    have step : M*y^n ≤ (y+1)^(n+1) := by
      rw [Nat.pow_succ']
      exact Nat.mul_le_mul h (Nat.pow_le_pow_left (Nat.le_succ _) _)
    rw [Nat.add_mul, Nat.mul_assoc,Nat.mul_assoc, Nat.mul_assoc n, ← Nat.pow_succ,
      Nat.mul_add (y^n),Nat.mul_one, ← Nat.pow_succ, Nat.mul_add M] at prev
    rw [Nat.succ_mul]
    simp only [Nat.succ_eq_add_one] at prev
    omega

theorem adjacent (hn : 0 < N) (hy : 10000*N ≤ y) (e : n ≤ 2*N) :
    999^2 * (y+1)^n ≤ 1000^2 * y^n := by
  have l := loss (10000*N) y (by omega) n
  have r := Nat.mul_le_mul_right ((y+1)^n) e
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [Nat.mul_assoc,Nat.mul_assoc] at l
  rw [Nat.mul_assoc] at r
  rw [Nat.mul_left_comm N,Nat.mul_left_comm N]
  omega

private theorem enough (hp : 0 < n) (a : 0 < A) (b : 0 < B) :
    B^(2*t)*D^n ≤ 4*A^(2*t)*(y+D*B^(2*t))^n := by
  have bp : 0 < B^(2*t) := Nat.pow_pos b
  have dh : D ≤ D*B^(2*t) := Nat.le_mul_of_pos_right D bp
  have p := Nat.pow_le_pow_left (Nat.le_trans dh (Nat.le_add_left _ y)) (n-1)
  have q := Nat.mul_le_mul (Nat.le_add_left (D*B^(2*t)) y) p
  rw [Nat.mul_comm D, Nat.mul_assoc,← Nat.pow_succ',← Nat.pow_succ',
    show (n-1).succ=n by omega,Nat.mul_comm (B^(2*t)) D] at q
  exact Nat.le_trans q (Nat.le_mul_of_pos_left _
    (Nat.mul_pos (by decide) (Nat.pow_pos a)))

def Covers (E : Nat → Nat → Nat → Prop) (t N A B z d : Nat) : Prop :=
  ∀ j, t ≤ j → j ≤ N → E j (B^(2*t)*d^(2*(j-t))) (4*A^(2*t)*z^(2*(j-t)))

def Touches (E : Nat → Nat → Nat → Prop) (t N A B z d : Nat) : Prop :=
  ∃ j, t < j ∧ j ≤ N ∧ ¬ E j (1000^2*(B^(2*t)*d^(2*(j-t))))
    (999^2*(4*A^(2*t)*z^(2*(j-t))))

private theorem left (E : Nat → Nat → Nat → Prop) (hB : 0 < B)
    (mono : ∀ j L R L' R', 0 < L → 0 < L' → E j L R → L' * R ≤ L * R' → E j L' R')
    (early : E t (B^(2*t)) (A^(2*t))) (z d : Nat) :
    E t (B^(2*t)*d^(2*(t-t))) (4*A^(2*t)*z^(2*(t-t))) := by
  simp only [Nat.sub_self,Nat.mul_zero,Nat.pow_zero,Nat.mul_one]
  apply mono _ _ _ _ _ (Nat.pow_pos hB) (Nat.pow_pos hB) early
  apply Nat.mul_le_mul_left
  omega

private theorem descent (E : Nat → Nat → Nat → Prop) (hB : 0 < B)
    (hD : 0 < D) (ht : t < N) (hy : 10000*N ≤ C)
    (mono : ∀ j L R L' R', 0 < L → 0 < L' → E j L R → L' * R ≤ L * R' → E j L' R')
    (early : E t (B^(2*t)) (A^(2*t))) (m : Nat)
    (start : Covers E t N A B (C+m) D) :
    Covers E t N A B C D ∨ ∃ z, C ≤ z ∧ Covers E t N A B z D ∧ Touches E t N A B z D := by
  induction m with
  | zero => exact Or.inl start
  | succ m ih =>
    by_cases ok : Covers E t N A B (C+m) D
    · exact ih ok
    refine Or.inr ⟨C+m+1, by omega, start, ?_⟩
    apply Classical.byContradiction
    intro no_touch
    apply ok
    intro j hj hu
    rcases Nat.eq_or_lt_of_le hj with e|l
    · subst j
      exact left E hB mono early _ _
    have near : E j (1000^2*(B^(2*t)*D^(2*(j-t))))
        (999^2*(4*A^(2*t)*(C+m+1)^(2*(j-t)))) :=
      Classical.byContradiction fun h => no_touch ⟨j,l,hu,h⟩
    have pos : 0 < B^(2*t)*D^(2*(j-t)) := Nat.mul_pos (Nat.pow_pos hB) (Nat.pow_pos hD)
    apply mono _ _ _ _ _ (Nat.mul_pos (by decide) pos) pos near
    have a := adjacent (by omega : 0 < N) (by omega : 10000*N ≤ C+m) (by omega : 2*(j-t) ≤ 2*N)
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
      Nat.mul_le_mul_left ((B^(2*t)*D^(2*(j-t)))*(4*A^(2*t))) a

theorem dichotomy (E : Nat → Nat → Nat → Prop) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hD : 0 < D) (ht : t < N)
    (mono : ∀ j L R L' R', 0 < L → 0 < L' → E j L R → L' * R ≤ L * R' → E j L' R')
    (unit : ∀ j, j ≤ N → E j 1 1) (early : E t (B^(2*t)) (A^(2*t))) :
    (∀ j, t ≤ j → j ≤ N → E j (B^(2*t)*D^(2*(j-t))) (4*A^(2*t)*C^(2*(j-t)))) ∨
    ∃ z d : Nat, 0 < z ∧ 0 < d ∧ C*d ≤ D*z ∧
      (∀ j, t ≤ j → j ≤ N → E j (B^(2*t)*d^(2*(j-t))) (4*A^(2*t)*z^(2*(j-t)))) ∧
      ∃ j, t < j ∧ j ≤ N ∧ ¬ E j (1000^2*(B^(2*t)*d^(2*(j-t))))
        (999^2*(4*A^(2*t)*z^(2*(j-t)))) := by
  let h := 10000*N
  have hp : 0 < h := by unfold h; omega
  have dp := Nat.mul_pos hD hp
  have cp := Nat.mul_pos hC hp
  have hy : 10000*N ≤ C*h := Nat.le_mul_of_pos_left h hC
  have start : Covers E t N A B (C*h + D*h*B^(2*t)) (D*h) := by
    intro j hj hu
    rcases Nat.eq_or_lt_of_le hj with e|l
    · subst j
      exact left E hB mono early _ _
    apply mono _ _ _ _ _ (by decide) (Nat.mul_pos (Nat.pow_pos hB) (Nat.pow_pos dp)) (unit j hu)
    rw [Nat.mul_one,Nat.one_mul]
    exact enough (by omega) hA hB
  rcases descent E hB dp ht hy mono early _ start with ok|⟨z,lo,cov,touch⟩
  · left
    intro j hj hu
    apply mono _ _ _ _ _ (Nat.mul_pos (Nat.pow_pos hB) (Nat.pow_pos dp))
      (Nat.mul_pos (Nat.pow_pos hB) (Nat.pow_pos hD)) (ok j hj hu)
    rw [Nat.mul_pow C,Nat.mul_pow D]
    apply Nat.le_of_eq
    ac_rfl
  · refine Or.inr ⟨z,D*h,Nat.lt_of_lt_of_le cp lo,dp,?_,cov,touch⟩
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ lo

end StageZero.LowGrid

end


/-! ## LowColumns -/
section

/-!
The discrete comparison for actual legal columns. Use squared energy
first, then put all positive-index bounds on one rational slope z/d
with intercept (2*A^t*d^t)/(B^t*z^t). All columns share the same test
family and slope. The initial scale is only used through the bound at t.
-/
namespace StageZero.LowGrid
open Path
noncomputable section
variable {V : Type} {E : V → V → Prop} {xs : List V} {t N A B C D j L R z d : Nat}

def squared (P : Path.Catalog E) (F : Frame E) (xs : List V) (t j L R : Nat) : Prop :=
  ∀ v u, L * output F xs (legal P F (2*t) (j+1)) v u ≤
    R * F.D^(2*j) * StageZero.energy (F.nbr v) u

theorem square_iff (P : Path.Catalog E) (F : Frame E) (xs : List V) :
    squared P F xs t j (L^2) (R^2) ↔
    ColumnBound F xs (legal P F (2*t) (j+1)) j L R := by
  simp only [squared, ColumnBound,Nat.mul_comm 2 j,Nat.pow_mul,Nat.pow_two,
    Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem squared_mono (P : Path.Catalog E) (F : Frame E) (xs : List V) (t j L R U W : Nat)
    (hl : 0 < L) (_hu : 0 < U) (h : squared P F xs t j L R) (le : U*R ≤ L*W) :
    squared P F xs t j U W := by
  intro v u
  apply Nat.le_of_mul_le_mul_left _ hl
  rw [Nat.mul_left_comm]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (h v u)) ?_
  rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc L,← Nat.mul_assoc L]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)

theorem unit_bound (P : Path.Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (t j : Nat) :
    squared P F xs t j 1 1 := by
  have g : High E 0 := fun _ le c => by have := c.1; omega
  have h := tiny_of_le F nd all g (legal_le_power P F nd all (2*t) (Nat.succ_pos j))
  simpa only [squared,Tiny,Nat.add_sub_cancel,Nat.zero_div,Nat.min_zero,Nat.pow_zero,Nat.one_mul]
    using h

private theorem normalize (P : Path.Catalog E) (F : Frame E) (xs : List V)
    (hb : 0 < B) (hd : 0 < d) (hz : 0 < z) (hj : t ≤ j) (hl : 0 < L)
    (h : squared P F xs t j (L^2*(B^(2*t)*d^(2*(j-t))))
      (R^2*(4*A^(2*t)*z^(2*(j-t))))) :
    ColumnBound F xs (legal P F (2*t) (j+1)) j
      (L*(B^t*z^t*d^j)) (R*(2*A^t*d^t*z^j)) := by
  apply (square_iff P F xs).mp
  apply squared_mono _ _ _ _ _ _ _ _ _
    (Nat.mul_pos (Nat.pow_pos hl) (Nat.mul_pos (Nat.pow_pos hb) (Nat.pow_pos hd)))
    (Nat.pow_pos (Nat.mul_pos hl (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hb) (Nat.pow_pos hz))
      (Nat.pow_pos hd)))) h
  apply Nat.le_of_eq
  rw [show d^j = d^t*d^(j-t) by rw [← Nat.pow_add,Nat.add_sub_of_le hj],
    show z^j = z^t*z^(j-t) by rw [← Nat.pow_add,Nat.add_sub_of_le hj]]
  simp only [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm 2, show 4=2^2 by decide,
    Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

private theorem linear (P : Path.Catalog E) (F : Frame E) (xs : List V)
    (hb : 0 < B) (hd : 0 < d) (hz : 0 < z)
    (h : Covers (squared P F xs t) t N A B z d) :
    ∀ j, t ≤ j → j ≤ N →
      ColumnBound F xs (legal P F (2*t) (j+1)) j (B^t*z^t*d^j) (2*A^t*d^t*z^j) := by
  intro j hj hu
  have b := normalize (t := t) (A := A) (R := 1) P F xs hb hd hz hj (by decide : 0 < 1)
    (by simpa only [Nat.one_pow,Nat.one_mul] using h j hj hu)
  simpa only [Nat.one_mul] using b

theorem columns (P : Path.Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hD : 0 < D) (ht : t < N)
    (early : ColumnBound F xs (legal P F (2*t) (t+1)) t (B^t) (A^t)) :
    (∀ j, t ≤ j → j ≤ N →
      ColumnBound F xs (legal P F (2*t) (j+1)) j (B^t*C^t*D^j) (2*A^t*D^t*C^j)) ∨
    ∃ z d : Nat, 0 < z ∧ 0 < d ∧ C*d ≤ D*z ∧
      (∀ j, t ≤ j → j ≤ N →
        ColumnBound F xs (legal P F (2*t) (j+1)) j (B^t*z^t*d^j) (2*A^t*d^t*z^j)) ∧
      ∃ j, t < j ∧ j ≤ N ∧
        ¬ ColumnBound F xs (legal P F (2*t) (j+1)) j
          (1000*(B^t*z^t*d^j)) (999*(2*A^t*d^t*z^j)) := by
  have h : squared P F xs t t (B^(2*t)) (A^(2*t)) := by
    rw [Nat.mul_comm 2 t,Nat.pow_mul,Nat.pow_mul]
    exact (square_iff P F xs).mpr early
  rcases dichotomy (squared P F xs t) hA hB hC hD ht (squared_mono P F xs t)
      (fun j _ => unit_bound P F nd all t j) h with ok|⟨z,d,hz,hd,le,cov,j,hj,hu,fails⟩
  · exact Or.inl (linear P F xs hB hD hC ok)
  · refine Or.inr ⟨z,d,hz,hd,le,linear P F xs hB hd hz cov,j,hj,hu,?_⟩
    intro near
    apply fails
    have b := (square_iff (t := t) (j := j) P F xs).mpr near
    apply squared_mono _ _ _ _ _ _ _ _ _
      (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hB)
        (Nat.pow_pos hz)) (Nat.pow_pos hd))))
      (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos hB) (Nat.pow_pos hd))) b
    apply Nat.le_of_eq
    rw [show d^j = d^t*d^(j-t) by rw [← Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt hj)],
      show z^j = z^t*z^(j-t) by rw [← Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt hj)]]
    rw [Nat.mul_comm 2 t,Nat.mul_comm 2 (j-t),Nat.pow_mul B, Nat.pow_mul A, Nat.pow_mul d,
      Nat.pow_mul z,show 4=2^2 by decide]
    simp only [Nat.mul_pow]
    ac_rfl

end
end StageZero.LowGrid

end


/-! ## LowRates -/
section

/-!
Rational parameters for the cutoff starting at 64. The denominator
uses the current cutoff so that every subsequent increment is exact.
-/
namespace StageZero.Low
set_option exponentiation.threshold 70000
set_option maxHeartbeats 3000000

def T : Nat → Nat
  | 0 => 64
  | 1 => 2500
  | i+2 => 2^(14+4*i)

def k : Nat → Nat
  | 0 => 4096
  | 1 => 2^14
  | i+2 => 2^(18+4*i)

def M : Nat → Nat
  | 0 => 1
  | 1 => 2^28
  | 2 => 2^39
  | i+3 => 2^(46+12*i)

def den (i : Nat) := 1000000 * T i

def num : Nat → Nat
  | 0 => 707200 * T 0
  | 1 => 986000 * T 1
  | 2 => 997300 * T 2
  | 3 => 999350 * T 3
  | i+4 => 16 * (num (i+3) + 1000000*(61+12*i))

theorem T_pos (i : Nat) : 0 < T i := by
  match i with
  | 0 | 1 => decide
  | i+2 => exact Nat.pow_pos (by decide)

theorem tpos (i : Nat) : 0 < T i := T_pos i
theorem dpos (i : Nat) : 0 < den i := Nat.mul_pos (by decide) (T_pos i)

theorem M_pos (i : Nat) : 0 < M i := by
  match i with
  | 0 | 1 | 2 => decide
  | i+3 => exact Nat.pow_pos (by decide)

theorem T_step (i : Nat) (hi : 2 ≤ i) : T (i+1) = 16*T i := by
  obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
  change 2^(14+4*(j+1)) = 16*2^(14+4*j)
  rw [show 14+4*(j+1)=4+(14+4*j) by omega,Nat.pow_add]

theorem den_step (i : Nat) (hi : 2 ≤ i) : den (i+1) = 16*den i := by
  unfold den
  rw [T_step i hi, Nat.mul_left_comm]

theorem size_step (i : Nat) : T i ≤ T (i+1) := by
  match i with
  | 0 | 1 => decide
  | i+2 => rw [T_step (i+2) (by omega)]; omega

theorem M_step (i : Nat) (hi : 3 ≤ i) : M (i+1) = 4096*M i := by
  obtain ⟨j,rfl⟩ : ∃ j, i=j+3 := ⟨i-3,by omega⟩
  change 2^(46+12*(j+1)) = 4096*2^(46+12*j)
  rw [show 46+12*(j+1)=12+(46+12*j) by omega,Nat.pow_add]

theorem M_dvd (i : Nat) : M i ∣ M (i+1) := by
  match i with
  | 0 | 1 | 2 => decide
  | i+3 => exact ⟨4096,(M_step _ (by omega)).trans (Nat.mul_comm _ _)⟩

theorem reserves (i : Nat) :
    999350*T (i+3) ≤ num (i+3) ∧
    num (i+3)+1000000*(75+15*i) ≤ 999650*T (i+3) := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [show num (i+1+3)=16*(num (i+3)+1000000*(61+12*i)) from rfl,
      show T (i+1+3)=16*T (i+3) from T_step (i+3) (by omega)]
    omega

theorem bounds (i : Nat) :
    0 < num i ∧ 1000000*num i ≤ 999650*den i ∧ num i ≤ den i ∧
    (0 < i → 986000*den i ≤ 1000000*num i) := by
  match i with
  | 0 | 1 | 2 => decide
  | i+3 =>
    have := reserves i
    have h := T_pos (i+3)
    unfold den
    omega

theorem npos (i : Nat) : 0 < num i := (bounds i).1

theorem comparison (i : Nat) :
    num i*den (i+1) < num (i+1)*den i := by
  match i with
  | 0 | 1 | 2 => decide
  | i+3 =>
    rw [den_step _ (by omega),
      show num (i+3+1)=16*(num (i+3)+1000000*(61+12*i)) from rfl, Nat.mul_left_comm]
    rw [← Nat.mul_assoc]
    apply Nat.mul_lt_mul_of_pos_right _ (dpos _)
    omega

theorem slots (i : Nat) : 16*k i*k i ≤ M (i+1) := by
  match i with
  | 0 | 1 => decide
  | i+2 =>
    change 2^4 * 2^(18+4*i) * 2^(18+4*i) ≤ 2^(46+12*i)
    rw [← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem k_next (i : Nat) : T (i+1) ≤ k i := by
  match i with
  | 0 | 1 => decide
  | i+2 =>
    change 2^(14+4*(i+1)) ≤ 2^(18+4*i)
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem k_gt (i : Nat) : 2*T i < k i := by
  match i with
  | 0 | 1 => decide
  | i+2 =>
    have h := k_next (i+2)
    rw [T_step (i+2) (by omega)] at h
    have := T_pos (i+2)
    omega

theorem k_pos (i : Nat) : 0 < k i := Nat.lt_of_le_of_lt (Nat.zero_le _) (k_gt i)

theorem T_even (i : Nat) : T i % 2 = 0 := by
  match i with
  | 0 | 1 => decide
  | i+2 =>
    change 2^(14+4*i)%2=0
    rw [show 14+4*i=13+4*i+1 by omega,Nat.pow_succ',Nat.mul_mod_right]

theorem k_power (i : Nat) : ∃ e, 12 ≤ e ∧ k i = 2^e := by
  match i with
  | 0 => exact ⟨12,by decide,by decide⟩
  | 1 => exact ⟨14,by decide,rfl⟩
  | i+2 => exact ⟨18+4*i,by omega,rfl⟩

theorem k_even (i : Nat) : k i % 2 = 0 := by
  obtain ⟨e,he,h⟩ := k_power i
  rw [h, show e=e-1+1 by omega,Nat.pow_succ',Nat.mul_mod_right]

private theorem space (i : Nat) : (60+12*i)*(60+12*i) ≤ T (i+3) := by
  induction i with
  | zero => decide
  | succ i ih =>
    have b : 60+12*(i+1) ≤ 4*(60+12*i) := by omega
    apply Nat.le_trans (Nat.mul_le_mul b b)
    rw [show T (i+1+3)=16*T (i+3) from T_step (i+3) (by omega)]
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ ih)
    rw [show 16=4*4 by decide]
    exact Nat.le_of_eq (by ac_rfl)

private theorem blocks (i : Nat) :
    ∃ m : Nat, m*(60+12*i) ≤ T (i+3) ∧
      num (i+3) ≤ m*(1000000*(61+12*i)) := by
  let n := 60+12*i
  let t := T (i+3)
  let m := t/n
  have hn : 0 < n := by unfold n; omega
  have hm : n ≤ m := (Nat.le_div_iff_mul_le hn).mpr (space i)
  have div : n*m+t%n=t := Nat.div_add_mod _ _
  have rem : t%n < n := Nat.mod_lt _ hn
  have h : t ≤ m*(61+12*i) := by
    rw [show 61+12*i=n+1 by unfold n; omega,Nat.mul_succ,Nat.mul_comm m]
    omega
  refine ⟨m,by rw [Nat.mul_comm]; change n*m ≤ t; omega,?_⟩
  rw [Nat.mul_left_comm]
  exact Nat.le_trans (bounds (i+3)).2.2.1 (Nat.mul_le_mul_left _ h)

private theorem bernoulli (p q m : Nat) : p^m * (p+m*q) ≤ p*(p+q)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : p * (p+m.succ*q) ≤ (p+m*q)*(p+q) := by
      rw [Nat.succ_mul,Nat.mul_add p,Nat.mul_add p,Nat.mul_add _ p,
        Nat.add_mul, Nat.add_mul p, Nat.mul_comm (m*q) p]
      omega
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ h)
    rw [← Nat.mul_assoc, ← Nat.mul_assoc p]
    exact Nat.mul_le_mul_right _ ih

private theorem double {p q m : Nat} (hp : 0 < p) (h : p ≤ m*q) :
    2*p^m ≤ (p+q)^m := by
  apply Nat.le_of_mul_le_mul_left _ hp
  apply Nat.le_trans _ (bernoulli _ _ m)
  rw [Nat.mul_comm _ (2*p^m),Nat.mul_comm 2, Nat.mul_assoc,Nat.two_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left h _)

private theorem growth {p q m t n : Nat} (hp : 0 < p) (h : p ≤ m*q) (fit : m*n ≤ t) :
    2^n*p^t ≤ (p+q)^t := by
  have l := Nat.pow_le_pow_left (double hp h) n
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at l
  have r := Nat.pow_le_pow_left (Nat.le_add_right p q) (t-m*n)
  have z := Nat.mul_le_mul l r
  rwa [Nat.mul_assoc,← Nat.pow_add,← Nat.pow_add, Nat.add_sub_of_le fit] at z

theorem gain (i : Nat) :
    4*M (i+1)*(num i*den (i+1))^(T i) ≤ (num (i+1)*den i)^(T i) := by
  match i with
  | 0 | 1 | 2 => decide +kernel
  | i+3 =>
    obtain ⟨m,fit,h⟩ := blocks i
    have g := growth (npos _) h fit
    have em : 4*M (i+3+1)=2^(60+12*i) := by
      change 2^2*2^(46+12*(i+1))=2^(60+12*i)
      rw [← Nat.pow_add,show 2+(46+12*(i+1))=60+12*i by omega]
    rw [em,den_step (i+3) (by omega),
      show num (i+3+1)=16*(num (i+3)+1000000*(61+12*i)) from rfl,
      Nat.mul_comm 16 (_ + _),Nat.mul_assoc (_ + _),
      Nat.mul_pow (num (i+3)),Nat.mul_pow (_ + _),← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ g

end StageZero.Low

end


/-! ## LowBudgetBase -/
section

/-!
A single piecewise linear weight pays for both the placement sum
and the terminal survival budget. Flooring d+1 at 125 incurs an
extra total at most 7750 for a whole band, regardless of its width.
-/
namespace StageZero.Low
set_option maxHeartbeats 1500000

def factor : Nat → Nat
  | 0 => 2^28
  | 1 => 2^11
  | 2 => 2^7
  | _+3 => 2^12

def weight : Nat → Nat → Nat
  | 0, _ => 0
  | i+1, d => if d < T i then factor i * weight i d else 1

def AtStage (r : Nat → NNcut) (i : Nat) : Prop :=
  ∀ d, T i ≤ d → d < T (i+1) →
    (r (d+1)).upper (M (i+1)*den (i+1)^d) (num (i+1)^d)

theorem factor_scale (i : Nat) : M (i+1) = factor i * M i := by
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | i+3 =>
    change 2^(46+12*(i+1)) = 2^12 * 2^(46+12*i)
    rw [← Nat.pow_add]
    congr 1
    omega

def tariff (d : Nat) := max (d+1) 125

theorem tariff_sum (n : Nat) :
    2*sumN (List.range n) tariff + (125-n)*(124-n) = n*(n+1) + 15500 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.range_succ,sn_append,sn_cons,sn_nil,Nat.add_zero,Nat.mul_add,
      tariff,Nat.succ_mul n,Nat.mul_succ n (n+1)]
    by_cases h : n < 124
    · rw [Nat.max_eq_right (by omega)]
      have q : (125-n)*(124-n) = (125-(n+1))*(124-(n+1)) + 2*(124-n) := by
        rw [show 125-n=124-(n+1)+2 by omega, Nat.add_mul, Nat.mul_comm (124-(n+1)),
          show 125-(n+1)=124-n by omega]
      omega
    · rw [Nat.max_eq_left (by omega), Nat.sub_eq_zero_of_le (by omega : 124 ≤ n+1), Nat.mul_zero]
      rw [Nat.sub_eq_zero_of_le (by omega : 124 ≤ n), Nat.mul_zero] at ih
      omega

def spent (i : Nat) : Nat :=
  sumN (List.range (T i)) (fun d => tariff d*weight i d)

def chargeBound (n : Nat) := n*(n+1)+15500

def reserve : Nat → Nat
  | 0 => 1
  | 1 => 17715456
  | 2 => 25542560288
  | i+3 => 7 * 2^(36+8*i)

private theorem charge_le (i : Nat) :
    chargeBound (2^(22+4*i)) ≤ chargeBound (2^22)*2^(8*i) := by
  have h : 2^(4*i) ≤ 2^(8*i) := Nat.pow_le_pow_right (by decide) (by omega)
  have p : 1 ≤ 2^(8*i) := Nat.pow_pos (by decide)
  unfold chargeBound
  rw [Nat.mul_add,Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.mul_one,
    ← Nat.pow_two,← Nat.pow_mul,show (22+4*i)*2=22*2+8*i by omega,Nat.pow_add,
    Nat.pow_mul, Nat.pow_two,Nat.pow_add 2 22]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)
    (Nat.le_mul_of_pos_right _ p)

theorem reserve_step (i : Nat) :
    40*chargeBound (T (i+1)) + reserve (i+1) ≤ factor i * reserve i := by
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | i+3 =>
    change 40*chargeBound (2^(14+4*(i+2))) + 7*2^(36+8*(i+1)) ≤
      2^12 * (7*2^(36+8*i))
    rw [show 14+4*(i+2)=22+4*i by omega, show 36+8*(i+1)=44+8*i by omega]
    refine Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 40 (charge_le i)) _) ?_
    rw [Nat.pow_add 2 44, Nat.pow_add 2 36, ← Nat.mul_assoc, ← Nat.mul_assoc 7,
      ← Nat.add_mul, ← Nat.mul_assoc 7, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)

end StageZero.Low

end


/-! ## LowBudget -/
section

/-!
A common budget for the column comparisons and the final contradiction.
The floor at 125 permits an unweighted prefix estimate at 1/10000 even
though the first moment is charged at 1/80.
-/
namespace StageZero.Low
set_option maxHeartbeats 1500000
variable {i d : Nat} {r : Nat → NNcut}

theorem collect (base : ∀ d, d < 64 → (r (d+1)).upper 1 0)
    (done : ∀ j, j < i → AtStage r j) (hd : d < T i) :
    (r (d+1)).upper (M i*den i^d) (weight i d*num i^d) := by
  induction i with
  | zero =>
    exact (r (d+1)).mono (by decide) (Nat.mul_pos (M_pos _) (Nat.pow_pos (dpos _)))
      (by rw [Nat.zero_mul]; exact Nat.zero_le _) (base d hd)
  | succ i ih =>
    rw [weight]
    by_cases h : d < T i
    · rw [if_pos h]
      specialize ih (fun j hj => done j (by omega)) h
      apply (r (d+1)).mono (Nat.mul_pos (M_pos _) (Nat.pow_pos (dpos _)))
        (Nat.mul_pos (M_pos _) (Nat.pow_pos (dpos _))) _ ih
      have a := Nat.pow_le_pow_left (Nat.le_of_lt (comparison i)) d
      rw [Nat.mul_pow,Nat.mul_pow] at a
      rw [factor_scale]
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
        Nat.mul_le_mul_left (factor i*M i*weight i d) a
    · rw [if_neg h,Nat.one_mul]
      exact done i (Nat.lt_succ_self _) d (Nat.le_of_not_lt h) hd

theorem spent_step (i : Nat) :
    spent (i+1) ≤ factor i * spent i + sumN (List.range (T (i+1))) tariff := by
  let s := List.range (T i)
  let u := (List.range (T (i+1)-T i)).map (fun d => T i+d)
  have split : List.range (T (i+1)) = s ++ u := by
    unfold s u
    rw [← List.range_add, Nat.add_sub_of_le (size_step i)]
  unfold spent
  rw [split,sn_append,sn_append]
  apply Nat.add_le_add
  · rw [← mul_sn]
    apply sn_le
    intro d hd
    rw [weight, if_pos (List.mem_range.mp hd), Nat.mul_left_comm]
    exact Nat.le_refl _
  · refine Nat.le_trans ?_ (Nat.le_add_left _ _)
    apply sn_le
    intro d hd
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hd
    rw [weight,if_neg (by omega),Nat.mul_one]
    exact Nat.le_refl _

theorem with_reserve (i : Nat) : 80*spent i + reserve i ≤ M i := by
  induction i with
  | zero =>
    have h : spent 0 = 0 := by simp [spent,weight]
    rw [h]
    decide
  | succ i ih =>
    have amount : 2*sumN (List.range (T (i+1))) tariff ≤ chargeBound (T (i+1)) :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (tariff_sum _))
    calc
      _ ≤ 80*(factor i*spent i + sumN (List.range (T (i+1))) tariff) + reserve (i+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (spent_step i)) _
      _ = factor i*(80*spent i) + (80*sumN (List.range (T (i+1))) tariff + reserve (i+1)) := by
        rw [Nat.mul_add,Nat.mul_left_comm 80,Nat.add_assoc]
      _ ≤ factor i*(80*spent i) + factor i*reserve i := by
        apply Nat.add_le_add_left
        exact Nat.le_trans (Nat.add_le_add_right (by omega : 80*sumN (List.range (T (i+1))) tariff ≤
          40*chargeBound (T (i+1))) _) (reserve_step i)
      _ ≤ M (i+1) := by
        rw [← Nat.mul_add,factor_scale]
        exact Nat.mul_le_mul_left _ ih

theorem budget (i : Nat) :
    80*sumN (List.range (T i)) (fun d => (d+1)*weight i d) ≤ M i := by
  refine Nat.le_trans ?_ (with_reserve i)
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  exact Nat.mul_le_mul_left _ (sn_le (fun d _ => Nat.mul_le_mul_right _ (Nat.le_max_left _ _)))

theorem prefix_budget {n : Nat} (hi : n ≤ T i) :
    10000*sumN (List.range n) (weight i) ≤ M i := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Survival.upto _ hi)) ?_
  refine Nat.le_trans ?_ (with_reserve i)
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  rw [show 10000=80*125 by decide,Nat.mul_assoc,← mul_sn 125]
  exact Nat.mul_le_mul_left _ (sn_le (fun d _ => Nat.mul_le_mul_right _ (Nat.le_max_right _ _)))

theorem terminal_budget {n : Nat} (hi : n ≤ T i) :
    num i*M i + 2*den i*sumN (List.range n) (weight i) ≤ den i*M i := by
  have a := Nat.mul_le_mul_right (M i) (bounds i).2.1
  have b := Nat.mul_le_mul_left (den i) (prefix_budget hi)
  rw [Nat.mul_assoc,Nat.mul_assoc] at a
  rw [Nat.mul_left_comm] at b
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1000000)
  rw [Nat.mul_add,Nat.mul_assoc 2,Nat.mul_left_comm 1000000 2]
  omega

variable {V : Type} {E : V → V → Prop} {xs : List V}

theorem cycle_budget (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (g : High E 64) (done : ∀ j, j < i → AtStage (Path.simpleRadius F xs all) j) :
    (∀ d, d < T i → (Path.simpleRadius F xs all (d+1)).upper
      (M i*den i^d) (weight i d*num i^d)) ∧
    80*sumN (List.range (T i)) (fun d => (d+1)*weight i d) ≤ M i := by
  refine ⟨fun _ hd => collect ?_ done hd,budget i⟩
  intro d hd
  exact Path.simpleRadius_le F nd all (Nat.succ_pos d) (by decide : 0 < 1)
    (short_radius F xs nd all g (Nat.succ_pos d) hd)

theorem finish (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (g : High E 64) (hn : 0 < xs.length) (minimum : ∀ v, 3 ≤ (F.nbr v).length)
    (enough : xs.length ≤ T i)
    (done : ∀ j, j < i → AtStage (Path.simpleRadius F xs all) j) : False :=
  Survival.no_small_cycles F xs all hn minimum (bounds i).1 (dpos i) (M_pos i)
    (fun d hd => (cycle_budget F nd all g done).1 d (Nat.lt_of_lt_of_le hd enough))
    (terminal_budget enough)

end StageZero.Low

end


/-! ## LowStep -/
section

namespace StageZero.Low
noncomputable section
open Path
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 70000
variable {V : Type} {E : V → V → Prop} {xs : List V} {F : Frame E}
  {t N j A B z d U W : Nat}

theorem compare (hb : 0 < B) (h : A*W ≤ U*B) (hu : U*d ≤ z*W)
    (hw : 0 < W) (large : 986*B ≤ 1000*A) :
    A*d ≤ z*B ∧ 986*d ≤ 1000*z := by
  have c : A*d ≤ z*B := by
    apply Nat.le_of_mul_le_mul_right _ hw
    calc
      _ = A*W*d := by ac_rfl
      _ ≤ U*B*d := Nat.mul_le_mul_right _ h
      _ = U*d*B := by ac_rfl
      _ ≤ z*W*B := Nat.mul_le_mul_right _ hu
      _ = _ := by ac_rfl
  refine ⟨c, Nat.le_of_mul_le_mul_right ?_ hb⟩
  rw [Nat.mul_right_comm, Nat.mul_assoc 1000]
  exact Nat.le_trans (Nat.mul_le_mul_right _ large)
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ c)

/- A failed trial slope can be improved at every possible near-touch. -/
theorem propagate (C : Path.Catalog E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (ht : 1 ≤ t) (hn : 2*t < N)
    (ha : 0 < A) (hb : 0 < B) (hab : A ≤ B) (large : 986*W ≤ 1000*U)
    (hu : 0 < U) (hw : 0 < W) (up : A*W ≤ U*B)
    (room : ∀ z d, 0 < z → 0 < d → U*d ≤ z*W →
      16*(2*N)*(2*N)*((2*A^t*d^t)*(2*A^t*d^t)) ≤ (B^t*z^t)*(B^t*z^t))
    (start : ∀ j, j ≤ t → ColumnBound F xs (legal C F (2*t) (j+1)) j (B^j) (A^j))
    (short : Short (simpleRadius F xs all) (2*t) A B)
    (absent : ¬ Cycle E (2*N)) :
    ∀ i, t ≤ i → i ≤ N → ColumnBound F xs (legal C F (2*t) (i+1)) i
      (B^t*U^t*W^i) (2*A^t*W^t*U^i) := by
  rcases LowGrid.columns C F nd all ha hb hu hw (by omega : t < N)
    (start t (Nat.le_refl _)) with good | ⟨z,d,hz,hd,step,cols,j,hj,limit,bad⟩
  · exact good
  rw [Nat.mul_comm W z] at step
  have comp : A*d ≤ z*B := by
    apply Nat.le_of_mul_le_mul_right _ hw
    calc
      _ = A*W*d := by ac_rfl
      _ ≤ U*B*d := Nat.mul_le_mul_right _ up
      _ = U*d*B := by ac_rfl
      _ ≤ z*W*B := Nat.mul_le_mul_right _ step
      _ = _ := by ac_rfl
  have big := (compare hw (Nat.le_refl (U*W)) step hw large).2
  exact False.elim (bad (strict nd all ht hn ha hb hab hz hd comp big
    (room z d hz hd step) short start cols absent hj limit))


theorem stage (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (g : High E 64) {i q : Nat} (lower : 2*T i < q) (next : T (i+1) ≤ q)
    (size : 16*q*q ≤ M (i+1)) (even : q%2=0) (absent : ¬ Cycle E q)
    (done : ∀ j, j < i → AtStage (simpleRadius F xs all) j) :
    AtStage (simpleRadius F xs all) i := by
  obtain ⟨N,rfl⟩ : ∃ N, q = 2*N := ⟨q/2,by omega⟩
  obtain ⟨t,eq⟩ : ∃ t, T i = 2*t := ⟨T i/2,by have := T_even i; omega⟩
  have ht : 1 ≤ t := by have := tpos i; omega
  have hn : 2*t < N := by omega
  have s := cycle_budget F nd all g done
  have short : Short (simpleRadius F xs all) (2*t) (num i) (den i) := by
    rw [← eq]
    exact ⟨M i,weight i,M_pos i,s.2,s.1⟩
  obtain ⟨ha,_,hab,hlarge⟩ := bounds i
  have big := (bounds (i+1)).2.2.2 (by omega)
  let C := Path.catalog E xs all
  have start : ∀ j, j ≤ t → ColumnBound F xs (legal C F (2*t) (j+1)) j
      (den i^j) (num i^j) := by
    by_cases h : i=0
    · subst i
      rw [← eq]
      have h64 : 2*t = 64 := eq.symm
      have anchor := tiny C F nd all (h64.symm ▸ g : High E (2*t))
        (show den 0*den 0 ≤ 2*(num 0*num 0) by decide)
      rw [eq]
      exact anchor
    · have high := hlarge (by omega)
      exact early C nd all ha (dpos i) hab (by omega) short
  have cols := propagate C nd all ht hn ha (dpos i) hab
    (by omega : 986*den (i+1) ≤ 1000*num (i+1)) (npos (i+1)) (dpos (i+1))
    (Nat.le_of_lt (comparison i))
    (fun _ _ _ _ rate => placement eq (dpos (i+1)) (gain i) size
      (by rw [Nat.mul_comm (den (i+1))]; exact rate)) start short absent
  rw [← eq] at cols
  intro j hj hu
  exact next_band nd all eq (dpos i) (npos (i+1)) (dpos (i+1)) (M_pos (i+1))
    (gain i) cols j hj (Nat.lt_of_lt_of_le hu next)

end
end StageZero.Low

end


/-! ## MicroWallet -/
section

/-! A budget with a free common denominator. This lets the first
comparison be discounted to a slightly larger rate, before entering
the unchanged schedule from Low at index two. -/
namespace StageZero.Micro
open Low
set_option maxHeartbeats 2200000
variable {r : Nat → NNcut} {t n A B U W a b c e s : Nat} {w : Nat → Nat}

def Wallet (r : Nat → NNcut) (t A B a b : Nat) : Prop :=
  ∃ (s : Nat) (w : Nat → Nat), 0 < s ∧
    80*sumN (List.range t) (fun i => tariff i * w i) + s*b ≤ s*a ∧
    ∀ i, i < t → (r (i+1)).upper (s*a*B^i) (w i*A^i)

theorem Wallet.short (h : Wallet r t A B a b) (ha : 0 < a) : Low.Short r t A B := by
  obtain ⟨s,w,hs,budget,cols⟩ := h
  refine ⟨s*a,w,Nat.mul_pos hs ha,?_,cols⟩
  exact Nat.le_trans (Nat.mul_le_mul_left _ (sn_le (fun _ _ =>
    Nat.mul_le_mul_right _ (Nat.le_max_left _ _)))) (Nat.le_trans (Nat.le_add_right _ _) budget)

private theorem spend (s a c : Nat) (w : Nat → Nat) (le : t ≤ n) :
    sumN (List.range n) (fun i => tariff i * (if i<t then c*w i else s*a)) ≤
      c*sumN (List.range t) (fun i => tariff i*w i) +
        (s*a)*sumN (List.range n) tariff := by
  let u := (List.range (n-t)).map (fun i => t+i)
  have split : List.range n = List.range t ++ u := by
    unfold u
    rw [← List.range_add, Nat.add_sub_of_le le]
  rw [split,sn_append,sn_append,← mul_sn]
  apply Nat.add_le_add
  · apply sn_le
    intro i hi
    rw [if_pos (List.mem_range.mp hi), Nat.mul_left_comm]
    exact Nat.le_refl _
  · rw [Nat.mul_add]
    refine Nat.le_trans ?_ (Nat.le_add_left _ _)
    rw [← mul_sn]
    apply sn_le
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    rw [if_neg (by omega),Nat.mul_comm]
    exact Nat.le_refl _

private theorem pay {x y z : Nat} (first : 80*x+s*b ≤ s*a)
    (last : 80*y ≤ 40*chargeBound n) (g : (40*chargeBound n+e)*a ≤ c*b)
    (h : z ≤ c*x+s*a*y) :
    80*z+s*a*e ≤ s*a*c := by
  have f := Nat.mul_le_mul_left c first
  have l := Nat.mul_le_mul_left s (Nat.le_trans
    (Nat.mul_le_mul_right a (Nat.add_le_add_right last e)) g)
  calc
    _ ≤ 80*(c*x+s*a*y)+s*a*e := Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
    _ = c*(80*x) + s*((80*y+e)*a) := by rw [Nat.mul_add,Nat.add_mul,Nat.mul_add s]; ac_rfl
    _ ≤ c*(80*x) + s*(c*b) := Nat.add_le_add_left l _
    _ = c*(80*x+s*b) := by rw [Nat.mul_add c]; ac_rfl
    _ ≤ c*(s*a) := f
    _ = _ := by ac_rfl

theorem Wallet.grow (h : Wallet r t A B a b)
    (ha : 0 < a) (hc : 0 < c) (hb : 0 < B) (hw : 0 < W)
    (le : t ≤ n) (step : A*W ≤ U*B) (g : (40*chargeBound n+e)*a ≤ c*b)
    (extra : ∀ i, t ≤ i → i < n → (r (i+1)).upper (c*W^i) (U^i)) :
    Wallet r n U W c e := by
  obtain ⟨s,w,hs,budget,cols⟩ := h
  have p := Nat.mul_pos hs ha
  refine ⟨s*a,fun i => if i<t then c*w i else s*a,p,?_,?_⟩
  · have amount : 2*sumN (List.range n) tariff ≤ chargeBound n :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (tariff_sum _))
    exact pay budget (by omega) g (spend s a c w le)
  · intro i hi
    have pos := Nat.mul_pos (Nat.mul_pos p hc) (Nat.pow_pos (n := i) hw)
    dsimp only
    split
    · next l =>
      apply (r (i+1)).mono (Nat.mul_pos p (Nat.pow_pos hb)) pos _ (cols i l)
      have bnd := Nat.pow_le_pow_left step i
      rw [Nat.mul_pow,Nat.mul_pow] at bnd
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
        Nat.mul_le_mul_left (s*a*c*w i) bnd
    · next l =>
      apply (r (i+1)).mono (Nat.mul_pos hc (Nat.pow_pos hw)) pos _
        (extra i (Nat.le_of_not_lt l) hi)
      exact Nat.le_of_eq (by ac_rfl)

variable {V : Type} {E : V → V → Prop} {xs : List V}

theorem Wallet.finish (F : Frame E) (all : ∀ v, v ∈ xs)
    (h : Wallet (Path.simpleRadius F xs all) t A B a b)
    (hn : 0 < xs.length) (minimum : ∀ v, 3 ≤ (F.nbr v).length)
    (hp : 0 < A) (hd : 0 < B) (ha : 0 < a) (upper : 1000000*A ≤ 999650*B)
    (enough : xs.length ≤ t) : False := by
  obtain ⟨s,w,hs,budget,cols⟩ := h
  apply Survival.no_small_cycles F xs all hn minimum hp hd (Nat.mul_pos hs ha)
    (fun i hi => cols i (Nat.lt_of_lt_of_le hi enough))
  have pre : 10000*sumN (List.range xs.length) w ≤ s*a := by
    refine Nat.le_trans (Nat.mul_le_mul_left _ (Survival.upto _ enough)) ?_
    refine Nat.le_trans ?_ budget
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    rw [show 10000=80*125 by decide,Nat.mul_assoc,← mul_sn 125]
    exact Nat.mul_le_mul_left _ (sn_le (fun i _ => Nat.mul_le_mul_right _ (Nat.le_max_right _ _)))
  have x := Nat.mul_le_mul_right (s*a) upper
  have y := Nat.mul_le_mul_left B pre
  rw [Nat.mul_assoc,Nat.mul_assoc] at x
  rw [Nat.mul_left_comm] at y
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1000000)
  rw [Nat.mul_add,Nat.mul_assoc 2,Nat.mul_left_comm 1000000 2]
  omega

end StageZero.Micro

end


/-! ## MicroGrid -/
section

/-! Retune the intercept at the first comparison. The grid is tested
only above the left endpoint and the endpoint itself is supplied with
a direct bound, permitting a fraction of the factor-two slack. -/
namespace StageZero.Micro
open Path LowGrid
noncomputable section
set_option maxHeartbeats 1500000
variable {V : Type} {E : V → V → Prop} {xs : List V} {t N A B C D j L R z d : Nat}

private theorem normalize (P : Path.Catalog E) (F : Frame E) (xs : List V)
    (hb : 0 < B) (hd : 0 < d) (hz : 0 < z) (hj : t ≤ j) (hl : 0 < L)
    (h : squared P F xs t j (L^2*(B^(2*t)*d^(2*(j-t))))
      (R^2*(4*A^(2*t)*z^(2*(j-t))))) :
    ColumnBound F xs (legal P F (2*t) (j+1)) j
      (L*(B^t*z^t*d^j)) (R*(2*A^t*d^t*z^j)) := by
  apply (square_iff P F xs).mp
  apply squared_mono _ _ _ _ _ _ _ _ _
    (Nat.mul_pos (Nat.pow_pos hl) (Nat.mul_pos (Nat.pow_pos hb) (Nat.pow_pos hd)))
    (Nat.pow_pos (Nat.mul_pos hl (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hb) (Nat.pow_pos hz))
      (Nat.pow_pos hd)))) h
  apply Nat.le_of_eq
  rw [show d^j = d^t*d^(j-t) by rw [← Nat.pow_add,Nat.add_sub_of_le hj],
    show z^j = z^t*z^(j-t) by rw [← Nat.pow_add,Nat.add_sub_of_le hj]]
  simp only [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm 2, show 4=2^2 by decide,
    Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

private theorem linear (P : Path.Catalog E) (F : Frame E) (xs : List V)
    (hb : 0 < B) (hd : 0 < d) (hz : 0 < z)
    (h : Covers (squared P F xs t) t N A B z d) :
    ∀ j, t ≤ j → j ≤ N →
      ColumnBound F xs (legal P F (2*t) (j+1)) j (B^t*z^t*d^j) (2*A^t*d^t*z^j) := by
  intro j hj hu
  have b := normalize (t := t) (A := A) (R := 1) P F xs hb hd hz hj (by decide : 0 < 1)
    (by simpa only [Nat.one_pow,Nat.one_mul] using h j hj hu)
  simpa only [Nat.one_mul] using b

theorem columns (P : Path.Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hD : 0 < D) (ht : t < N)
    (early : ColumnBound F xs (legal P F (2*t) (t+1)) t (B^t) (2*A^t)) :
    (∀ j, t ≤ j → j ≤ N →
      ColumnBound F xs (legal P F (2*t) (j+1)) j (B^t*C^t*D^j) (2*A^t*D^t*C^j)) ∨
    ∃ z d : Nat, 0 < z ∧ 0 < d ∧ C*d ≤ D*z ∧
      (∀ j, t ≤ j → j ≤ N →
        ColumnBound F xs (legal P F (2*t) (j+1)) j (B^t*z^t*d^j) (2*A^t*d^t*z^j)) ∧
      ∃ j, t < j ∧ j ≤ N ∧
        ¬ ColumnBound F xs (legal P F (2*t) (j+1)) j
          (1000*(B^t*z^t*d^j)) (999*(2*A^t*d^t*z^j)) := by
  let test := fun i u w => t < i → squared P F xs t i u w
  have fix (a b : Nat) (h : Covers test t N A B a b) :
      Covers (squared P F xs t) t N A B a b := by
    intro i hi hu
    rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · have g := (square_iff P F xs).mpr early
      rw [Nat.mul_pow] at g
      simp only [Nat.sub_self,Nat.mul_zero,Nat.pow_zero,Nat.mul_one,
        Nat.mul_comm 2 t,Nat.pow_mul, show 4=2^2 by decide]
      exact g
    · exact h i hi hu lt
  rcases dichotomy test hA hB hC hD ht
      (fun i _ _ _ _ hl hu a u hi => squared_mono P F xs t i _ _ _ _ hl hu (a hi) u)
      (fun i _ _ => unit_bound P F nd all t i) (fun absurd => False.elim (Nat.lt_irrefl _ absurd))
      with ok|⟨z,d,hz,hd,le,cov,j,hj,hu,fails⟩
  · exact Or.inl (linear P F xs hB hD hC (fix _ _ ok))
  · refine Or.inr ⟨z,d,hz,hd,le,linear P F xs hB hd hz (fix _ _ cov),j,hj,hu,?_⟩
    intro near
    apply fails
    intro _
    have b := (square_iff (t := t) (j := j) P F xs).mpr near
    apply squared_mono _ _ _ _ _ _ _ _ _
      (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hB)
        (Nat.pow_pos hz)) (Nat.pow_pos hd))))
      (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos hB) (Nat.pow_pos hd))) b
    apply Nat.le_of_eq
    rw [show d^j = d^t*d^(j-t) by rw [← Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt hj)],
      show z^j = z^t*z^(j-t) by rw [← Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt hj)]]
    rw [Nat.mul_comm 2 t,Nat.mul_comm 2 (j-t),Nat.pow_mul B, Nat.pow_mul A, Nat.pow_mul d,
      Nat.pow_mul z,show 4=2^2 by decide]
    simp only [Nat.mul_pow]
    ac_rfl

private theorem rate {i : Nat} (comp : A*d ≤ z*B) (hi : i ≤ j) :
    d^j * A^(j-i) * z^i ≤ d^i * z^j * B^(j-i) := by
  have a := Nat.pow_le_pow_left comp (j-i)
  rw [Nat.mul_pow,Nat.mul_pow] at a
  rw [show d^j = d^i*d^(j-i) by rw [← Nat.pow_add,Nat.add_sub_of_le hi],
    show z^j = z^i*z^(j-i) by rw [← Nat.pow_add,Nat.add_sub_of_le hi]]
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
    Nat.mul_le_mul_left (d^i*z^i) a

theorem back {F : Frame E} {P : Path.Catalog E} (hB : 0 < B) (hz : 0 < z) (hd : 0 < d)
    (comp : A*d ≤ z*B) (hj : t ≤ j) (hu : j ≤ N)
    (early : ∀ i, i ≤ t → ColumnBound F xs (legal P F (2*t) (i+1)) i (B^i) (2*A^i))
    (late : ∀ i, t ≤ i → i ≤ N → ColumnBound F xs (legal P F (2*t) (i+1)) i
      (B^t*z^t*d^i) (2*A^t*d^t*z^i)) :
    ∀ i, i ≤ j → ColumnBound F xs (legal P F (2*t) (i+1)) i
      ((B^t*z^t*d^j)*A^(j-i)) ((2*A^t*d^t*z^j)*B^(j-i)) := by
  intro i hi
  rcases Nat.le_total i t with lo|up
  · apply (early i lo).mono (Nat.pow_pos hB)
    have a := Nat.mul_le_mul_left (B^t*A^t) (rate comp hj)
    have q : B^t*z^t*d^j*A^j ≤ A^t*d^t*z^j*B^j := by
      rw [show A^j=A^t*A^(j-t) by rw [← Nat.pow_add,Nat.add_sub_of_le hj],
        show B^j=B^t*B^(j-t) by rw [← Nat.pow_add,Nat.add_sub_of_le hj]]
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using a
    have k := Nat.mul_le_mul_left 2 q
    rw [Nat.mul_assoc _ (A^(j-i)),Nat.mul_left_comm _ 2,
      ← Nat.pow_add,Nat.sub_add_cancel hi, Nat.mul_left_comm (B^i),← Nat.pow_add,Nat.add_sub_of_le hi]
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using k
  · apply (late i up (Nat.le_trans hi hu)).mono
      (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hB) (Nat.pow_pos hz)) (Nat.pow_pos hd))
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
      Nat.mul_le_mul_left ((B^t*z^t)*(2*A^t*d^t)) (rate comp hi)

end
end StageZero.Micro

end


/-! ## MicroConflict -/
section

/-! A sharper endpoint estimate using the vanishing short returns in
the opening band and the actual count of placement slots. -/
namespace StageZero.Micro
open LegalRec NNcut
noncomputable section
set_option maxHeartbeats 1500000
variable {V : Type} {E : V → V → Prop} {xs : List V}
    {T k p q A B x y m n L d : Nat}

theorem charge_62 (a : Nat → Nat)
    (sh : a (k-2) * (100*d) ≤ 104*m*L)
    (sm : 10*(sumN (small T) (fun q => (q-1)*a (k-q)*a q)*d) ≤ 0*(L*L))
    (lo : 10*(sumN (lengths T k) (fun q => (q+1)*a (k-q)*a q)*d) ≤ m*(L*L)) :
    num T k L a * (100*d) ≤ 62*m*(2*L*L) := by
  have g : 100*(L*a (k-2)*d) ≤ 104*(m*(L*L)) := by
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left L sh
  unfold num
  rw [Nat.mul_comm 100 d,← Nat.mul_assoc,Nat.add_mul _ _ d,Nat.add_mul _ _ d,Nat.mul_assoc 2 _ d,
    Nat.mul_assoc 2 _ d,show 62*m*(2*L*L)=124*(m*(L*L)) by rw [show 124=62*2 by decide]; ac_rfl]
  omega

private theorem penultimate {X : NNcut} (hk : 4 < k)
    (hy : 0 < y) (hB : 0 < B) (large : 981*B ≤ 1000*A)
    (h : X.upper (y*B^(k-2-1)) (x*A^(k-2-1))) :
    X.upper (100*(y*B^(k-1))) (104*(x*A^(k-1))) := by
  have sq := Nat.pow_le_pow_left large 2
  rw [Nat.mul_pow,Nat.mul_pow] at sq
  have g : 100*B^2 ≤ 104*A^2 := by omega
  apply NNcut.mono _ (Nat.mul_pos hy (Nat.pow_pos hB))
    (Nat.mul_pos (by decide) (Nat.mul_pos hy (Nat.pow_pos hB))) _ h
  rw [show k-1=k-2-1+2 by omega,Nat.pow_add,Nat.pow_add]
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
    Nat.mul_le_mul_left (x*y*A^(k-2-1)*B^(k-2-1)) g

private theorem pair {X Y : NNcut} (hp : 0 < p) (hq : 0 < q) (len : p+q=k)
    (hy : 0 < y) (hn : 0 < n) (hB : 0 < B) (large : 981*B ≤ 1000*A)
    (hx : X.upper (y*B^(p-1)) (x*A^(p-1)))
    (hz : Y.upper (n*B^(q-1)) (m*A^(q-1))) :
    (mul X Y).upper (50*n*(y*B^(k-1))) (51*m*(x*A^(k-1))) := by
  have lx := Nat.mul_pos hy (Nat.pow_pos (n := p-1) hB)
  have ly := Nat.mul_pos hn (Nat.pow_pos (n := q-1) hB)
  apply NNcut.mono _ (Nat.mul_pos lx ly) (Nat.mul_pos (Nat.mul_pos (by decide) hn) (Nat.mul_pos hy (Nat.pow_pos hB)))
    _ (mul_upper lx ly hx hz)
  rw [show k-1=p-1+(q-1)+1 by omega,Nat.pow_succ,Nat.pow_succ,Nat.pow_add,Nat.pow_add]
  have g : 50*B ≤ 51*A := by omega
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
    Nat.mul_le_mul_left (x*y*m*n*A^(p-1)*A^(q-1)*B^(p-1)*B^(q-1)) g

theorem envelope_upper (r : Nat → NNcut)
    (ht : 2 ≤ T) (hk : 2*T < k)
    (hy : 0 < y) (hB : 0 < B) (large : 981*B ≤ 1000*A)
    (budget : 10*StageZero.slots T (k-(T+1))*(51*x) ≤ 50*y) (sm : ∀ q, q ∈ small T → (r q).upper 1 0)
    (h : Envelope r T k x y A B) :
    (rhs T k r).upper (100*(y*B^(k-1))) (62*(x*A^(k-1))) := by
  have hD := Nat.mul_pos hy (Nat.pow_pos (n := k-1) hB)
  apply lower_test _ _ _ (Nat.mul_pos (by decide) hD)
  intro l hl
  apply charge_62
  · exact (r (k-2)).grid_lower hl (Nat.mul_pos (by decide) hD)
      (penultimate (by omega) hy hB large (h _ (by omega) (by omega)))
  · have wgt : 10*sumN (small T) (fun q => (q-1)*0) ≤ 1 := by simp
    apply aggregate (a := fun j => (r j).grid l hl-1) (k := k) (w := fun _ => 0) (by decide : 0 < 1) wgt
    intro q hq
    have e := (r q).grid_lower hl (by decide : 0 < 1) (sm q hq)
    rw [Nat.mul_one,Nat.zero_mul] at e
    rw [Nat.eq_zero_of_le_zero e]
    simp
  · have wgt : 10*sumN (lengths T k) (fun q => (q+1)*(51*x)) ≤ 50*y := by
      rw [sn_mul,lengths_sum,← Nat.mul_assoc]
      exact budget
    have hS := Nat.mul_pos (by decide : 0 < 50) hy
    apply aggregate (a := fun j => (r j).grid l hl-1) (k := k) (w := fun _ => 51*x) hS wgt
    intro q hq
    have := len_mem.mp hq
    exact low_product _ _ hl (Nat.mul_pos hS hD)
      (pair (p := k-q) (q := q) (by omega) (by omega) (by omega)
        hy hy hB large (h _ (by omega) (by omega)) (h _ (by omega) (by omega)))

theorem window_upper (F : Frame E) (P : Path.Catalog E)
    (all : ∀ v, v ∈ xs) (ht : 2 ≤ T) (hk : 2*T < k)
    (hy : 0 < y) (hB : 0 < B) (large : 981*B ≤ 1000*A)
    (budget : 10*StageZero.slots T (k-(T+1))*(51*x) ≤ 50*y)
    (sm : ∀ q, q ∈ small T → (Path.simpleRadius F xs all q).upper 1 0)
    (h : Envelope (legalRadius P F xs all T) T k x y A B)
    (absent : ¬ Cycle E k) :
    (legalRadius P F xs all T k).upper (100*(y*B^(k-1))) (62*(x*A^(k-1))) := by
  apply equation_five F P all ht hk absent (Nat.mul_pos (by decide) (Nat.mul_pos hy (Nat.pow_pos hB)))
  apply envelope_upper _ ht hk hy hB large budget
  · intro q hq
    rw [mixed,if_pos (mem_small.mp hq).2]
    exact sm q hq
  · intro j hj hu
    rw [mixed,if_neg (Nat.not_le_of_lt hj)]
    exact h j hj hu

theorem slots (k T : Nat) (ht : 52 ≤ T) (hu : k ≤ 2048) :
    10*StageZero.slots T (k-(T+1))*51 ≤ 50*20971520 := by
  have h := triangle T (k-(T+1))
  have a := Nat.mul_le_mul (show k-(T+1)+1 ≤ 1996 by omega) (show k-(T+1)+2 ≤ 1997 by omega)
  omega

end
end StageZero.Micro

end


/-! ## MicroEdge -/
section

namespace StageZero.Micro
noncomputable section
open Path LegalRec
set_option maxHeartbeats 2500000
variable {V : Type} {E : V → V → Prop} {xs : List V} {F : Frame E}
  {C : Path.Catalog E} {t N j p q A B z d X Y : Nat}

private theorem from_split (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (len : p+q=2*j+1)
    (l : Path.ColumnBound F xs (Path.legal C F (2*t) (p+1)) p
      (100*(Y*d^p)) (92*(X*z^p)))
    (r : Path.ColumnBound F xs (Path.legal C F (2*t) (q+1)) q (Y*d^q) (X*z^q)) :
    (legalRadius C F xs all (2*t) (2*j+2)).upper
      (100*(Y*d^j)*(Y*d^j)*d) (92*(X*z^j)*(X*z^j)*z) := by
  have h := Path.glue_radius_shared nd all l r
  rw [len] at h
  have e (a b c : Nat) : a*(b*c^p)*(b*c^q)=a*(b*c^j)*(b*c^j)*c := by
    calc
      _ = a*b*b*(c^p*c^q) := by ac_rfl
      _ = a*b*b*(c^j*c^j*c) := by
        rw [← Nat.pow_add,len,Nat.pow_succ,Nat.two_mul,Nat.pow_add]
      _ = _ := by ac_rfl
  rw [e,e] at h
  exact h

theorem interior (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (h : ∀ i, t ≤ i → i ≤ N →
      Path.ColumnBound F xs (Path.legal C F (2*t) (i+1)) i (Y*d^i) (X*z^i))
    (left : Path.ColumnBound F xs (Path.legal C F (2*t) (t+1)) t
      (100*(Y*d^t)) (92*(X*z^t)))
    (right : Path.ColumnBound F xs (Path.legal C F (2*t) (N+1)) N
      (100*(Y*d^N)) (92*(X*z^N)))
    (hj : t ≤ j) (hu : j+1 ≤ N) :
    (legalRadius C F xs all (2*t) (2*j+2)).upper
      (100*(Y*d^j)*(Y*d^j)*d) (92*(X*z^j)*(X*z^j)*z) := by
  by_cases lo : 2*j+1 ≤ t+N
  · exact from_split (p := t) (q := 2*j+1-t) nd all (by omega) left (h _ (by omega) (by omega))
  · exact from_split (p := N) (q := 2*j+1-N) nd all (by omega) right (h _ (by omega) (by omega))

theorem margins (large : 981*d ≤ 1000*z) :
    Low.Margin 0 1000 z d ∧ Low.Margin 62 920 z d ∧ Low.Margin 92 999 z d := by
  have a := Nat.mul_le_mul large large
  have b := Nat.mul_le_mul_right z large
  simp only [Low.Margin, Nat.pow_two,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm d 1013,
    Nat.mul_left_comm d 10,Nat.mul_left_comm d 62,Nat.mul_left_comm d 92,Nat.mul_zero,Nat.zero_mul,
    Nat.mul_left_comm d 981,Nat.mul_left_comm z 1000] at a b ⊢
  omega

theorem terminal_scale {r : NNcut}
    (h : r.upper (100*(Y*Y*d^(2*(j+1)-1))) (62*(X*X*z^(2*(j+1)-1)))) :
    r.upper (100*(Y*d^j)*(Y*d^j)*d) (62*(X*z^j)*(X*z^j)*z) := by
  rw [show 2*(j+1)-1=j+j+1 by omega,Nat.pow_succ,Nat.pow_succ z,
    Nat.pow_add,Nat.pow_add] at h
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

theorem right (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (ht : 52 ≤ 2*t) (huN : 2*N ≤ 2048) (hn : 2*t < N)
    (ha : 0 < A) (hb : 0 < B) (hab : A ≤ B)
    (hz : 0 < z) (hd : 0 < d) (comp : A*d ≤ z*B) (large : 981*d ≤ 1000*z)
    (budget : 20971520*((2*A^t*d^t)*(2*A^t*d^t)) ≤ (B^t*z^t)*(B^t*z^t))
    (sm : ∀ q, q ∈ small (2*t) → (simpleRadius F xs all q).upper 1 0)
    (short : Low.Short (simpleRadius F xs all) (2*t) A B)
    (start : ∀ i, i ≤ t → ColumnBound F xs (legal C F (2*t) (i+1)) i (B^i) (2*A^i))
    (cols : ∀ i, t ≤ i → i ≤ N → ColumnBound F xs (legal C F (2*t) (i+1)) i
      (B^t*z^t*d^i) (2*A^t*d^t*z^i))
    (absent : ¬ Cycle E (2*N)) :
    ColumnBound F xs (legal C F (2*t) (N+1)) N
      (100*(B^t*z^t*d^N)) (92*(2*A^t*d^t*z^N)) := by
  obtain ⟨j,rfl⟩ : ∃ j, N = j+1 := ⟨N-1,by omega⟩
  have hy := Nat.mul_pos (Nat.pow_pos (n := t) hb) (Nat.pow_pos (n := t) hz)
  have r := terminal_scale (j := j)
    (window_upper F C all (by omega) (by omega) (Nat.mul_pos hy hy) hd large (by
      rw [← Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (slots _ _ ht huN))
        (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ budget))
      sm (column_envelope nd all cols) absent)
  rw [show 2*(j+1) = 2*j+2 by omega] at r
  have b := back hb hz hd comp (show t ≤ j by omega) (by omega : j ≤ j+1) start cols
  have g := Low.improve nd all ha hb hab hd (Nat.mul_pos hy (Nat.pow_pos hd)) short b r
    (margins large).2.1
  have p := Nat.mul_pos hy (Nat.pow_pos (n := j) hd)
  apply g.mono (Nat.mul_pos (Nat.mul_pos (by decide) p) hd)
  rw [Nat.pow_succ d j,Nat.pow_succ z j,show 1000=100*10 by decide,show 920=92*10 by decide]
  exact Nat.le_of_eq (by ac_rfl)

theorem strict (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (ht : 52 ≤ 2*t) (huN : 2*N ≤ 2048) (hn : 2*t < N)
    (ha : 0 < A) (hb : 0 < B) (hab : A ≤ B)
    (hz : 0 < z) (hd : 0 < d) (comp : A*d ≤ z*B) (large : 981*d ≤ 1000*z)
    (budget : 20971520*((2*A^t*d^t)*(2*A^t*d^t)) ≤ (B^t*z^t)*(B^t*z^t))
    (sm : ∀ q, q ∈ small (2*t) → (simpleRadius F xs all q).upper 1 0)
    (short : Low.Short (simpleRadius F xs all) (2*t) A B)
    (start : ∀ i, i ≤ t → ColumnBound F xs (legal C F (2*t) (i+1)) i (B^i) (2*A^i))
    (cols : ∀ i, t ≤ i → i ≤ N → ColumnBound F xs (legal C F (2*t) (i+1)) i
      (B^t*z^t*d^i) (2*A^t*d^t*z^i))
    (left : ColumnBound F xs (legal C F (2*t) (t+1)) t (100*B^t) (92*(2*A^t)))
    (absent : ¬ Cycle E (2*N)) (hj : t < j) (hu : j ≤ N) :
    ColumnBound F xs (legal C F (2*t) (j+1)) j
      (1000*(B^t*z^t*d^j)) (999*(2*A^t*d^t*z^j)) := by
  obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
  have edge := right nd all ht huN hn ha hb hab hz hd comp large budget sm short start cols absent
  have hti : t ≤ i := by omega
  have r := interior nd all cols (by
    apply left.mono (Nat.mul_pos (by decide) (Nat.pow_pos hb))
    exact Nat.le_of_eq (by ac_rfl)) edge hti hu
  have b := back hb hz hd comp hti (by omega : i ≤ N) start cols
  have g := Low.improve nd all ha hb hab hd
    (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hb) (Nat.pow_pos hz)) (Nat.pow_pos hd))
    short b r (margins large).2.2
  rw [Nat.pow_succ d i,Nat.pow_succ z i]
  simpa only [Nat.mul_assoc] using g

end
end StageZero.Micro

end


/-! ## MicroFirst -/
section

/-! First transition. Analytically the anchor 2 × .690740^26 has
enough room to cover the true tree rate 1/√2 at 92% occupancy. -/
namespace StageZero.Micro
noncomputable section
open Path
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 70000
variable {V : Type} {E : V → V → Prop} {xs : List V} {F : Frame E}
  {t N j A B z d U W : Nat}

theorem below {a b : Nat} (ha : 0 < a) (lt : a ≤ b)
    (h : 100*b^t ≤ 92*(2*a^t)) (hj : j ≤ t) : b^j ≤ 2*a^j := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos ha : 0 < a^(t-j))
  rw [Nat.mul_assoc 2,← Nat.pow_add,Nat.add_sub_of_le hj]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lt (t-j)))
  rw [← Nat.pow_add,Nat.add_sub_of_le hj]
  omega

theorem compare (hb : 0 < B) (h : A*W ≤ U*B) (hu : U*d ≤ z*W)
    (hw : 0 < W) (large : 981*B ≤ 1000*A) :
    A*d ≤ z*B ∧ 981*d ≤ 1000*z := by
  have c : A*d ≤ z*B := by
    apply Nat.le_of_mul_le_mul_right _ hw
    calc
      _ = A*W*d := by ac_rfl
      _ ≤ U*B*d := Nat.mul_le_mul_right _ h
      _ = U*d*B := by ac_rfl
      _ ≤ z*W*B := Nat.mul_le_mul_right _ hu
      _ = _ := by ac_rfl
  refine ⟨c, Nat.le_of_mul_le_mul_right ?_ hb⟩
  rw [Nat.mul_right_comm, Nat.mul_assoc 1000]
  exact Nat.le_trans (Nat.mul_le_mul_right _ large)
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ c)

/- A failed trial slope can be improved at every possible near-touch. -/
theorem propagate (C : Path.Catalog E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (ht : 52 ≤ 2*t) (huN : 2*N ≤ 2048) (hn : 2*t < N)
    (ha : 0 < A) (hb : 0 < B) (hab : A ≤ B) (large : 981*W ≤ 1000*U)
    (hu : 0 < U) (hw : 0 < W) (up : A*W ≤ U*B)
    (room : ∀ z d, 0 < z → 0 < d → U*d ≤ z*W →
      20971520*((2*A^t*d^t)*(2*A^t*d^t)) ≤ (B^t*z^t)*(B^t*z^t))
    (start : ∀ j, j ≤ t → ColumnBound F xs (legal C F (2*t) (j+1)) j (B^j) (2*A^j))
    (sm : ∀ q, q ∈ LegalRec.small (2*t) → (simpleRadius F xs all q).upper 1 0)
    (left : ColumnBound F xs (legal C F (2*t) (t+1)) t (100*B^t) (92*(2*A^t)))
    (short : Low.Short (simpleRadius F xs all) (2*t) A B)
    (absent : ¬ Cycle E (2*N)) :
    ∀ i, t ≤ i → i ≤ N → ColumnBound F xs (legal C F (2*t) (i+1)) i
      (B^t*U^t*W^i) (2*A^t*W^t*U^i) := by
  rcases columns C F nd all ha hb hu hw (by omega : t < N)
    (start t (Nat.le_refl _)) with good | ⟨z,d,hz,hd,step,cols,j,hj,limit,bad⟩
  · exact good
  rw [Nat.mul_comm W z] at step
  have comp : A*d ≤ z*B := by
    apply Nat.le_of_mul_le_mul_right _ hw
    calc
      _ = A*W*d := by ac_rfl
      _ ≤ U*B*d := Nat.mul_le_mul_right _ up
      _ = U*d*B := by ac_rfl
      _ ≤ z*W*B := Nat.mul_le_mul_right _ step
      _ = _ := by ac_rfl
  have big := (compare hw (Nat.le_refl (U*W)) step hw large).2
  exact False.elim (bad (strict nd all ht huN hn ha hb hab hz hd comp big
    (room z d hz hd step) sm short start cols left absent hj limit))


theorem first (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (g : High E 52) (missing : ¬ Cycle E 2048) (j : Nat) (hj : j < 2048) :
    (simpleRadius F xs all (j+1)).upper (20971520*10000^j) (9811^j) := by
  let C := Path.catalog E xs all
  have van : ∀ q, 0 < q → q ≤ 52 → (simpleRadius F xs all q).upper 1 0 := fun _ hq u =>
    Path.simpleRadius_le F nd all hq (by decide : 0 < 1) (short_radius F xs nd all g hq u)
  by_cases lo : j < 52
  · exact NNcut.mono _ (by decide : 0 < 1) (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
      (by simp) (van _ (Nat.succ_pos _) lo)
  have short : Low.Short (simpleRadius F xs all) (2*26) 690740 1000000 := by
    refine ⟨1,fun _ => 0,by decide,by simp,?_⟩
    intro a ha
    exact NNcut.mono _ (by decide : 0 < 1) (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
      (by simp) (van _ (Nat.succ_pos _) ha)
  have tree := Low.tiny C F nd all (t := 26) g
    (show 1000000*1000000 ≤ 2*(707107*707107) by decide)
  have slack : 100*707107^26 ≤ 92*(2*690740^26) := by decide +kernel
  have start : ∀ i, i ≤ 26 → ColumnBound F xs (legal C F (2*26) (i+1)) i
      (1000000^i) (2*690740^i) := by
    intro i hi
    apply (tree i hi).mono (Nat.pow_pos (by decide))
    exact Nat.mul_le_mul_left _ (below (by decide) (by decide) slack hi)
  have left : ColumnBound F xs (legal C F (2*26) (26+1)) 26
      (100*1000000^26) (92*(2*690740^26)) := by
    apply (tree 26 (by decide)).mono (Nat.pow_pos (by decide))
    rw [Nat.mul_comm 100,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ slack
  have gain : 4*20971520*(690740*10000)^52 ≤ (9811*1000000)^52 := by decide +kernel
  have cols := propagate C nd all (t := 26) (N := 1024) (U := 9811) (W := 10000)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro z d _ _ rate
      rw [Nat.mul_comm z] at rate
      exact Low.square_gain (by decide : 52=2*26) (Low.gain_mono (by decide) rate gain))
    start (fun q hq => van q (Nat.lt_trans (by decide) (LegalRec.mem_small.mp hq).1) (LegalRec.mem_small.mp hq).2)
    left short missing
  exact Low.next_band nd all (by decide : 52=2*26) (by decide) (by decide) (by decide)
    (by decide) gain cols j (by omega) hj

end
end StageZero.Micro

end


/-! ## MicroDiscount -/
section

/-! In the opening band we charge (401/402)^j against the new
rate .98355. A telescoping majorant bounds the linear tariff. -/
namespace StageZero.Micro
open Low
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 70000
variable {V : Type} {E : V → V → Prop} {xs : List V} {r : Nat → NNcut}

def discount (n i : Nat) := 401^i*402^(n-i)
def cap (i : Nat) := 402*(i+526)

private theorem pay_one {i n : Nat} (h : i<n) :
    tariff i * discount n i + cap (i+1)*discount n (i+1) ≤ cap i * discount n i := by
  have a : tariff i * 402 + cap (i+1) * 401 ≤ cap i * 402 := by
    unfold tariff cap
    omega
  unfold discount
  rw [show n-i = n-(i+1)+1 by omega, Nat.pow_succ, Nat.pow_succ 401]
  simpa only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
    Nat.mul_le_mul_right (401^i * 402^(n-(i+1))) a

theorem bill {i n : Nat} (hi : i ≤ n) :
    sumN (List.range i) (fun j => tariff j * discount n j) + cap i * discount n i ≤
      cap 0*402^n := by
  induction i with
  | zero => simp [discount]
  | succ i ih =>
    rw [List.range_succ,sn_append,sn_cons,sn_nil,Nat.add_zero,Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left (pay_one hi) _) (ih (by omega))

private theorem change_rate {i n : Nat} (hi : i ≤ n) :
    (2097152*402^n*10*100000^i)*9811^i ≤
      20971520*10000^i*(discount n i*98355^i) := by
  have a := Nat.pow_le_pow_left (by decide : 402*100000*9811 ≤ 401*10000*98355) i
  rw [show 402^n=402^i*402^(n-i) by rw [← Nat.pow_add,Nat.add_sub_of_le hi]]
  unfold discount
  simpa only [show 20971520=2097152*10 by decide,Nat.mul_pow,Nat.mul_assoc,
    Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left (20971520*402^(n-i)) a

theorem discounted {n : Nat} (raw : ∀ i, i<n → (r (i+1)).upper (20971520*10000^i) (9811^i)) :
    Wallet r n 98355 100000 10 1 := by
  refine ⟨2097152*402^n,discount n,Nat.mul_pos (by decide) (Nat.pow_pos (by decide)),?_,?_⟩
  · have h := bill (Nat.le_refl n)
    unfold cap at h
    omega
  · intro i hi
    apply (r (i+1)).mono (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
        (by decide)) (Nat.pow_pos (by decide))) _ (raw i hi)
    rw [Nat.mul_comm (9811^i),Nat.mul_comm _ (20971520 * _)]
    exact change_rate (Nat.le_of_lt hi)

theorem seed (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (g : High E 52) (missing : ¬ Cycle E 2048) :
    Wallet (Path.simpleRadius F xs all) 2048 98355 100000 10 1 :=
  discounted (first F nd all g missing)

end StageZero.Micro

end


/-! ## MicroAdvance -/
section

/-! From the second transition on, use the established Low column
propagation. Allow the incoming rate to start slightly lower. -/
namespace StageZero.Micro
noncomputable section
open Path Low
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 70000
variable {V : Type} {E : V → V → Prop} {xs : List V} {F : Frame E}
  {t n q A B U W a b c e : Nat}

theorem early (C : Path.Catalog E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (ha : 0 < A) (hb : 0 < B) (hab : A ≤ B) (large : 981*B ≤ 1000*A)
    (short : Short (simpleRadius F xs all) (2*t) A B) :
    ∀ j, j ≤ t → ColumnBound F xs (legal C F (2*t) (j+1)) j (B^j) (A^j) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    cases j with
    | zero =>
      intro v u
      have h := TouchGrid.unit_bound C F nd all t 0 v u
      simpa only [Nat.mul_zero,Nat.pow_zero,Nat.one_mul,Nat.mul_one] using h
    | succ j =>
      have b := TouchGrid.back_early (j := j) hb
        (fun i hi => ih i (by omega) (by omega))
      have vanish := LegalRec.legal_vanish F C all (show 0 < 2*j+2 by omega) (by omega : 2*j+2 ≤ 2*t)
      have hp := Nat.pow_pos (n := j) hb
      have r : (LegalRec.legalRadius C F xs all (2*t) (2*j+2)).upper
          (100*B^j*B^j*B) (0*A^j*A^j*A) := by
        exact NNcut.mono _ (by decide : 0 < 1)
          (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hp) hp) hb) (by simp) vanish
      have improved := improve nd all ha hb hab hb hp short b r (margins large).1
      apply improved.mono (Nat.mul_pos (Nat.mul_pos (by decide) hp) hb)
      rw [Nat.pow_succ, Nat.pow_succ A]
      exact Nat.le_of_eq (by ac_rfl)

theorem advance (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (wallet : Wallet (simpleRadius F xs all) t A B a b)
    (ha : 0 < a) (hc : 0 < c) (hA : 0 < A) (hB : 0 < B) (hab : A ≤ B)
    (hU : 0 < U) (hW : 0 < W)
    (le : t ≤ n) (step : A*W ≤ U*B) (g : (40*chargeBound n+e)*a ≤ c*b)
    (large : 981*B ≤ 1000*A) (big : 986*W ≤ 1000*U)
    (gain : 4*c*(A*W)^t ≤ (U*B)^t)
    (hp : 0 < t) (ev : t%2=0) (lower : 2*t < q) (next : n ≤ q)
    (size : 16*q*q ≤ c) (even : q%2=0) (absent : ¬ Cycle E q) :
    Wallet (simpleRadius F xs all) n U W c e := by
  apply wallet.grow ha hc hB hW le step g
  obtain ⟨N,rfl⟩ : ∃ N, q = 2*N := ⟨q/2,by omega⟩
  obtain ⟨u,rfl⟩ : ∃ u, t = 2*u := ⟨t/2,by omega⟩
  let C := Path.catalog E xs all
  have short := wallet.short ha
  have start := early C nd all hA hB hab large short
  have cols := Low.propagate C nd all (by omega) (by omega : 2*u < N)
    hA hB hab big hU hW step
    (fun _ _ _ _ rate => placement rfl hW gain size
      (by rw [Nat.mul_comm W]; exact rate)) start short absent
  intro j hj hu
  exact next_band nd all rfl hB hU hW hc gain cols j hj (Nat.lt_of_lt_of_le hu next)

def Ready (r : Nat → NNcut) (i : Nat) :=
  Wallet r (T i) (num i) (den i) (M i) (reserve i)

theorem second (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (g : High E 52) (missing : ¬ Cycle E 2048)
    (lower : 2*2048 < q) (next : T 2 ≤ q) (size : 16*q*q ≤ M 2)
    (even : q%2=0) (absent : ¬ Cycle E q) :
    Ready (simpleRadius F xs all) 2 :=
  advance F nd all (seed F nd all g missing)
    (by decide) (M_pos 2) (by decide) (by decide) (by decide) (npos 2) (dpos 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide) lower next size even absent

theorem later (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    {i : Nat} (hi : 2 ≤ i) (h : Ready (simpleRadius F xs all) i)
    (lower : 2*T i < q) (next : T (i+1) ≤ q) (size : 16*q*q ≤ M (i+1))
    (even : q%2=0) (absent : ¬ Cycle E q) :
    Ready (simpleRadius F xs all) (i+1) := by
  have old := (bounds i).2.2.2 (by omega)
  have new := (bounds (i+1)).2.2.2 (by omega)
  apply advance F nd all h (M_pos i) (M_pos (i+1)) (npos i) (dpos i) (bounds i).2.2.1
    (npos (i+1)) (dpos (i+1)) (size_step i) (Nat.le_of_lt (comparison i)) _
    (by omega) (by omega) (gain i) (T_pos i) (T_even i) lower next size even absent
  rw [factor_scale,Nat.mul_right_comm (factor i)]
  exact Nat.mul_le_mul_right _ (reserve_step i)

end
end StageZero.Micro

end


/-! ## SmallCost -/
section

/-!
A two-part terminal certificate, using the improved rate only at the end.
For the first 2048 durations the initial estimate at .9811 admits
a geometric discount with ratio 54/55. Later terms take their
allowance from the first moment of the previous short-cycle budget.
-/
namespace StageZero.Small
set_option maxHeartbeats 1500000
variable {n i d t L A B : Nat}

def discount (n d : Nat) := 54^d*55^(n-d)
def scale (n : Nat) := 20971520*55^n
def lateWeight (w : Nat → Nat) (d : Nat) := if 2048 ≤ d then w d else 0

private theorem pay_one (h : i < n) :
    discount n i + 55*discount n (i+1) = 55*discount n i := by
  unfold discount
  rw [show n-i=n-(i+1)+1 by omega,Nat.pow_succ,Nat.pow_succ 54]
  rw [Nat.mul_assoc (54^i),Nat.mul_comm 54 (55^(n-(i+1))),
    ← Nat.mul_assoc (54^i),← Nat.mul_assoc (54^i)]
  omega

theorem geometric (h : i ≤ n) :
    sumN (List.range i) (discount n) + 55*discount n i = 55*55^n := by
  induction i with
  | zero => simp [discount]
  | succ i ih =>
    rw [List.range_succ,sn_append,sn_cons,sn_nil,Nat.add_zero,Nat.add_assoc,pay_one h]
    exact ih (by omega)

theorem early_budget (n : Nat) :
    1000000*sumN (List.range n) (discount n) ≤ 3*scale n := by
  have h := geometric (Nat.le_refl n)
  unfold scale
  omega

theorem late_budget {w : Nat → Nat} (fit : n ≤ t)
    (budget : 80*sumN (List.range t) (fun d => (d+1)*w d) ≤ L) :
    1000000*sumN (List.range n) (lateWeight w) ≤ 7*L := by
  have h : 2048*sumN (List.range n) (lateWeight w) ≤ sumN (List.range t) (fun d => (d+1)*w d) := by
    refine Nat.le_trans ?_ (Survival.upto _ fit)
    rw [← mul_sn]
    apply sn_le
    intro d _
    unfold lateWeight
    split
    · exact Nat.mul_le_mul_right _ (by omega)
    · rw [Nat.mul_zero]; exact Nat.zero_le _
  omega

private theorem early_rate (h : d ≤ n) :
    9811^d * (scale n*1000000^d) ≤ discount n d*999400^d*(20971520*10000^d) := by
  have g := Nat.pow_le_pow_left (by decide : 55*1000000*9811 ≤ 54*10000*999400) d
  unfold scale discount
  rw [show 55^n=55^d*55^(n-d) by rw [← Nat.pow_add,Nat.add_sub_of_le h]]
  simpa only [Nat.mul_pow,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
    Nat.mul_le_mul_left (20971520*55^(n-d)) g

theorem terminal_cost {r : Nat → NNcut} {A B n t : Nat}
    (a : 0 < A) (b : 0 < B) (rate : 1000000*A ≤ 999400*B)
    (fit : n ≤ t)
    (start : ∀ d, d < 2048 → (r (d+1)).upper (20971520 * 10000^d) (9811^d))
    (short : Low.Short r t A B) :
    ∃ (M : Nat) (w : Nat → Nat), 0 < M ∧
      (∀ d, d < n → (r (d+1)).upper (M*1000000^d) (w d*999400^d)) ∧
      100000 * sumN (List.range n) w ≤ M := by
  obtain ⟨L,w,hL,cost,s⟩ := short
  have hs : 0 < scale n := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hp := Nat.mul_pos hL hs
  have _rate_pos : 0 < 999400*B := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) a) rate
  refine ⟨L*scale n,fun d => L*discount n d + scale n*lateWeight w d,hp,?_,?_⟩
  · intro d hd
    by_cases he : d < 2048
    · apply (r (d+1)).mono (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
        (Nat.mul_pos hp (Nat.pow_pos (by decide))) _ (start d he)
      refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
        Nat.mul_le_mul_left L (early_rate (Nat.le_of_lt hd))
    · apply (r (d+1)).mono (Nat.mul_pos hL (Nat.pow_pos b))
        (Nat.mul_pos hp (Nat.pow_pos (by decide))) _ (s d (by omega))
      simp only [lateWeight,if_pos (Nat.le_of_not_lt he)]
      refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
      have u := Nat.pow_le_pow_left rate d
      rw [Nat.mul_pow,Nat.mul_pow] at u
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
        Nat.mul_le_mul_left (w d*L*scale n) u
  · rw [sn_add,mul_sn,mul_sn]
    have e := Nat.mul_le_mul_left L (early_budget n)
    have l := Nat.mul_le_mul_left (scale n) (late_budget fit cost)
    rw [Nat.mul_left_comm,Nat.mul_left_comm L 3] at e
    rw [Nat.mul_left_comm,Nat.mul_left_comm (scale n) 7,Nat.mul_comm (scale n) L] at l
    rw [Nat.mul_add]
    omega

end StageZero.Small

end


/-! ## ExitCore -/
section

namespace StageZero.Exit
open Classical
noncomputable section
variable {V : Type} {E : V → V → Prop}
abbrev Part (V : Type) := Nat × (Nat → V)
abbrev Code (V : Type) := Part V × List (Part V)
def appendAt (p : Nat) (x : Nat → V) : Part V := (p,x)
def loops (C : Catalog E) (v : V) (m : Nat) :=
  (List.range (m+1)).flatMap (fun p => (C.words v p).map (appendAt p))
def positive (C : Catalog E) (v : V) (m : Nat) :=
  (loops C v m).filter (fun u => decide (0 < u.1))
def pair (v a : V) : Part V := (2,fun i => if i=1 then a else v)
def simple (C : Catalog E) (v : V) (p : Nat) :=
  ((C.words v p).filter (fun x =>
    decide (3 ≤ p ∧ ∀ i j, i < j → j < p → x i ≠ x j))).map (appendAt p)
def skeletons (C : Catalog E) (F : Frame E) (v : V) (n : Nat) :=
  ((F.nbr v).map (pair v)) ++ (List.range n).flatMap (fun i => simple C v (i+1))
def choices (C : Catalog E) (m : Nat) (u : Part V) (i : Nat) :=
  if u.1 = 2 ∧ i = 1 then positive C (u.2 i) m else loops C (u.2 i) m
def decos (C : Catalog E) (m : Nat) (u : Part V) (i : Nat) : Nat → List (List (Part V))
  | 0 => [[]]
  | p+1 => (choices C m u i).flatMap fun y => (decos C m u (i+1) p).map (y::·)
def len (ds : List (Part V)) := (ds.map Prod.fst).sum
def pay (F : Frame E) (u : Part V) := Survival.paid F u.2 u.1
def prod (f : Part V → Nat) : List (Part V) → Nat
  | [] => 1
  | u::ds => f u * prod f ds
def D (F : Frame E) := 999510*F.D
def U : Nat := 1000000
def unit (F : Frame E) (m : Nat) (u : Part V) :=
  U^u.1 * pay F u * D F^(m-u.1)
def total (C : Catalog E) (F : Frame E) (m : Nat) (v : V) :=
  sumN (loops C v m) (unit F m)
def nonempty (C : Catalog E) (F : Frame E) (m : Nat) (v : V) :=
  sumN (positive C v m) (unit F m)
def Safe (C : Catalog E) (F : Frame E) (m : Nat) :=
  ∀ v, 100000*nonempty C F m v ≤ D F^m
def base (F : Frame E) := 100000*D F
def weight (F : Frame E) (n : Nat) (u : Part V) :=
  U^u.1 * pay F u * (if u.1 = 2 then 100001 else 100001^u.1) * base F^(n-u.1)
def block (F : Frame E) (m n : Nat) (u : Part V) (ds : List (Part V)) :=
  U^u.1 * pay F u * (100000^u.1) * prod (unit F m) ds *
    (base F * D F^m)^(n-u.1)
end
end StageZero.Exit

end


/-! ## ExitRules -/
section

/-! Name the four computation rules once. This keeps fresh composite
kernel environments free of collisions between private match helpers. -/
namespace StageZero.Exit
variable {V : Type} {E : V → V → Prop}
theorem prod_nil (f : Part V → Nat) : prod f [] = 1 := rfl
theorem prod_cons (f : Part V → Nat) (u : Part V) (ds : List (Part V)) :
    prod f (u::ds) = f u * prod f ds := rfl
theorem decos_zero (C : Catalog E) (m : Nat) (u : Part V) (i : Nat) :
    decos C m u i 0 = [[]] := rfl
theorem decos_succ (C : Catalog E) (m : Nat) (u : Part V) (i p : Nat) :
    decos C m u i (p+1) =
      (choices C m u i).flatMap fun y => (decos C m u (i+1) p).map (y::·) := rfl
end StageZero.Exit

end


/-! ## ExitCodeTrail -/
section

/-!
A trail partitions a closed word into a skeleton with one decoration
immediately after each skeleton edge. The last decoration may contain
later returns to the starting vertex. Reconstruction and payment here
use only the coding equations, independently of how the cuts were chosen.
-/
namespace StageZero.Exit
open Survival
noncomputable section
variable {V : Type} {E : V → V → Prop} {x y z : Nat → V} {v : V}
    {a b d k m p r : Nat} {ds : List (Part V)}

def segment (x : Nat → V) (a b : Nat) : Part V :=
  (b-a,canon (b-a) (fun j => x (a+j)))

def dropHead (x : Nat → V) (i : Nat) := x (i+1)

inductive Trail (x : Nat → V) :
    Nat → Nat → Nat → (Nat → V) → List (Part V) → Prop
  | nil {k : Nat} {y : Nat → V} (start : y 0 = x k) : Trail x k k 0 y []
  | cons {d b k p : Nat} {y : Nat → V} {ds : List (Part V)}
      (start : y 0 = x d) (step : d+1 ≤ b) (close : x (d+1) = x b)
      (tail : Trail x b k p (dropHead y) ds) :
      Trail x d k (p+1) y (segment x (d+1) b :: ds)

theorem Trail.start (h : Trail x d k p y ds) : y 0 = x d := by
  cases h with
  | nil s | cons s => exact s

theorem Trail.finish (h : Trail x d k p y ds) : y p = x k := by
  induction h with
  | nil s => exact s
  | cons _ _ _ _ ih => exact ih

theorem Trail.length (h : Trail x d k p y ds) : k = d + p + len ds := by
  induction h with
  | nil => simp [len]
  | cons _ _ _ _ ih =>
    simp only [len,List.map_cons,List.sum_cons,segment] at *
    omega

theorem Trail.le (h : Trail x d k p y ds) : d ≤ k := by have := h.length; omega

theorem Trail.rewrite (h : Trail x d k p y ds) (eq : ∀ i, i ≤ p → y i = z i) :
    Trail x d k p z ds := by
  induction h generalizing z with
  | nil s => exact .nil ((eq _ (by decide)).symm.trans s)
  | cons s step close _ ih =>
    exact .cons ((eq _ (Nat.zero_le _)).symm.trans s) step close
      (ih (fun i hi => eq (i+1) (by omega)))

theorem Trail.walk (h : Trail x d k p y ds) (w : Walk E x k) : Walk E y p := by
  induction h with
  | nil => intro i hi; omega
  | @cons d b k p y ds s step close tail ih =>
    intro i hi
    cases i with
    | zero =>
      have e : y 1 = x b := tail.start
      rw [s,e,← close]
      have := tail.le
      exact w d (by omega)
    | succ i => exact ih w i (by omega)

theorem segment_eq (h : segment x a b = segment z a b) (i : Nat)
    (lo : a ≤ i) (hi : i ≤ b) : x i = z i := by
  have c := congrFun (congrArg Prod.snd h) (i-a)
  simp only [segment,canon_eval _ (show i-a ≤ b-a by omega),Nat.add_sub_of_le lo] at c
  exact c

theorem Trail.reconstruct (h : Trail x d k p y ds) (g : Trail z d k p y ds) :
    ∀ i, d ≤ i → i ≤ k → x i = z i := by
  induction h with
  | nil s =>
    intro i lo hi
    rw [Nat.le_antisymm hi lo]
    exact s.symm.trans g.start
  | @cons d b k p y ds s step close tail ih =>
    generalize he : segment x (d+1) b :: ds = ds' at g
    cases g with
    | @cons _ c _ _ _ us t step' _ tail' =>
      obtain ⟨eq,rfl⟩ := List.cons.inj he
      have len : b-(d+1)=c-(d+1) := congrArg Prod.fst eq
      have e : c = b := by omega
      subst c
      intro i lo hi
      by_cases u : i = d
      · subst i
        exact s.symm.trans t
      rcases Nat.le_total i b with l|r
      · exact segment_eq eq i (by omega) l
      exact ih tail' i r hi

theorem paid_head (F : Frame E) (x : Nat → V) (k : Nat) :
    paid F x (k+1) = F.w (x 0) * paid F (dropHead x) k := by
  induction k with
  | zero =>
    rw [paid_succ]
    simp [paid]
  | succ k ih =>
    rw [paid_succ,ih,paid_succ F (dropHead x)]
    change F.w (x (k+1)) * (F.w (x 0) * paid F (dropHead x) k) =
      F.w (x 0) * (F.w (x (k+1)) * paid F (dropHead x) k)
    ac_rfl

theorem segment_pay (F : Frame E) (x : Nat → V) (h : a ≤ b) :
    paid F x b = paid F x a * pay F (segment x a b) := by
  unfold pay segment
  rw [paid_congr F (x := canon (b-a) (fun i => x (a+i))) (y := fun i => x (a+i))
    (fun _ h => canon_eval _ h)]
  by_cases eq : b = a
  · subst b
    simp [paid]
  have pos : 0 < b-a := by omega
  have e := paid_concat F x a pos
  rw [Nat.add_sub_of_le h] at e
  rw [e]
  simp only [paid,if_neg (Nat.ne_of_gt pos),Nat.add_zero]

theorem Trail.payment (h : Trail x d k p y ds) (F : Frame E) :
    paid F x k = paid F x d * (paid F y p * prod (pay F) ds) := by
  induction h with
  | nil => simp [prod_nil,paid]
  | @cons d b k p y ds start step _ _ ih =>
    rw [ih,segment_pay F x step,paid_succ F x d,paid_head F y p,start,prod_cons]
    ac_rfl

theorem segment_loop (C : Catalog E) (w : Walk E x k) (nb : NB x k)
    (h : a ≤ b) (hi : b ≤ k) (eq : x a = x b) (bound : b-a ≤ m) :
    segment x a b ∈ loops C (x a) m := by
  refine List.mem_flatMap.mpr ⟨b-a,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_map.mpr ⟨canon (b-a) (fun j => x (a+j)),?_,rfl⟩
  apply canon_mem
  refine ⟨sliceWalk w (by omega),sliceNB nb (by omega),rfl,?_⟩
  change x (a+(b-a)) = x a
  rw [Nat.add_sub_of_le h,eq]

theorem Trail.decs (h : Trail x d k p y ds) (C : Catalog E)
    (w : Walk E x k) (nb : NB x k) (bound : k ≤ m+1) (u : Part V) (j : Nat)
    (view : ∀ i, i ≤ p → y i = u.2 (j+i))
    (extra : u.1 = 2 → j = 0 → ∀ z zs, ds = z::zs → 0 < z.1) :
    ds ∈ decos C m u (j+1) p := by
  induction h generalizing j with
  | nil => simp [decos_zero]
  | @cons d b k p y ds start step close tail ih =>
    rw [decos_succ]
    refine List.mem_flatMap.mpr ⟨_,?_,List.mem_map.mpr ⟨ds,?_,rfl⟩⟩
    · have e : x (d+1) = u.2 (j+1) := close.trans
        (tail.start.symm.trans (view 1 (by omega)))
      have := tail.le
      have mem := segment_loop C w nb step tail.le close (m := m) (by omega)
      rw [e] at mem
      rw [choices]
      split
      · next h =>
        exact List.mem_filter.mpr ⟨mem,decide_eq_true (extra h.1 (by omega) _ _ rfl)⟩
      · exact mem
    · apply ih w nb bound
      · intro i hi
        rw [dropHead,view (i+1) (by omega),show j+(i+1)=j+1+i by omega]
      · intro _ bad
        omega

end
end StageZero.Exit

end


/-! ## ExitCodeBuild -/
section

/-!
Choose the first return r to the initial vertex. Starting at position a,
the next decoration runs through the final occurrence of x a before r.
The endpoint r itself receives the entire remainder. A two-edge
skeleton forces a nonempty first decoration.
-/
namespace StageZero.Exit
noncomputable section
variable {V : Type} {E : V → V → Prop} {x y : Nat → V} {v : V}
    {a b d k m p r : Nat} {ds : List (Part V)}

theorem first_return (F : Frame E) (w : Walk E x k) (nb : NB x k)
    (hk : 0 < k) (close : x 0 = x k) :
    ∃ r, 3 ≤ r ∧ r ≤ k ∧ x 0 = x r ∧ ∀ a, 0 < a → a < r → x a ≠ x r := by
  have hg : High E 2 := fun _ h c => by have := c.1; omega
  have gap := gap_of_girth F.ir hg w nb
  suffices ∀ b, 0 < b → b ≤ k → x 0 = x b →
      ∃ r, 3 ≤ r ∧ r ≤ k ∧ x 0 = x r ∧ ∀ a, 0 < a → a < r → x a ≠ x r from
    this k hk (Nat.le_refl _) close
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro pos le eq
    by_cases h : ∃ a, 0 < a ∧ a < b ∧ x a = x b
    · obtain ⟨a,ha,lt,e⟩ := h
      exact ih a lt ha (by omega) (eq.trans e.symm)
    have g := gap 0 b pos le eq
    exact ⟨b,by omega,le,eq,fun a ha lt e => h ⟨a,ha,lt,e⟩⟩

theorem last_index (x : Nat → V) (lt : a < r) :
    ∃ b, a ≤ b ∧ b < r ∧ x a = x b ∧ ∀ i, b < i → i < r → x a ≠ x i := by
  suffices ∀ l j, r-j = l → a ≤ j → j < r → x a = x j →
      ∃ b, a ≤ b ∧ b < r ∧ x a = x b ∧ ∀ i, b < i → i < r → x a ≠ x i from
    this _ a rfl (Nat.le_refl _) lt rfl
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro j eq lo hi e
    by_cases h : ∃ u, j < u ∧ u < r ∧ x a = x u
    · obtain ⟨u,ju,ur,h⟩ := h
      exact ih (r-u) (by omega) u rfl (by omega) ur h
    exact ⟨j,lo,hi,e,fun i ji ir k => h ⟨i,ji,ir,k⟩⟩

def push (v : V) (y : Nat → V) : Nat → V
  | 0 => v
  | i+1 => y i

theorem drop_push (v : V) (y : Nat → V) : dropHead (push v y) = y := by
  funext i
  rfl

structure Built (x : Nat → V) (k r d p : Nat) (y : Nat → V) (ds : List (Part V)) : Prop where
  trail : Trail x d k p y ds
  pos : 0 < p
  last : p = 1 → d+1 = r
  seen : ∀ i, 1 ≤ i → i ≤ p → ∃ j, d+1 ≤ j ∧ j ≤ r ∧ y i = x j
  unique : ∀ i j, 1 ≤ i → i < j → j ≤ p → y i ≠ y j
  extra : p = 2 → ∀ z zs, ds = z::zs → z.1 = r-(d+2)

theorem build (bound : r ≤ k) (close : x r = x k)
    (first : ∀ a, 0 < a → a < r → x a ≠ x r) (hd : d < r) :
    ∃ p y ds, Built x k r d p y ds := by
  suffices ∀ n d, r-d = n → d < r → ∃ p y ds, Built x k r d p y ds from
    this _ d rfl hd
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro d eq lt
    by_cases fin : d+1=r
    · refine ⟨1,push (x d) (fun _ => x k),[segment x (d+1) k],
        .cons rfl (by omega) (by rw [fin,close]) (.nil rfl),by decide,
        fun _ => fin,?_,?_,?_⟩
      · intro i lo hi
        rw [show i=1 by omega]
        exact ⟨r,by omega,Nat.le_refl _,close.symm⟩
      · intro i j lo ij hi
        omega
      · intro h
        omega
    obtain ⟨b,db,br,c,last⟩ := last_index x (show d+1 < r by omega)
    obtain ⟨p,y,ds,g⟩ := ih (r-b) (by omega) b rfl br
    have t := g.trail
    have h : y 0 = x b := t.start
    have pre : Trail x d k (p+1) (push (x d) y) (segment x (d+1) b :: ds) := by
      refine .cons rfl db c ?_
      rw [drop_push]
      exact t
    have hp := g.pos
    refine ⟨p+1,push (x d) y,_,pre,by omega,by omega,?_,?_,?_⟩
    · intro i lo hi
      obtain ⟨i,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
      rw [push]
      cases i with
      | zero => exact ⟨b,db,by omega,h⟩
      | succ i =>
        obtain ⟨u,hu,ur,e⟩ := g.seen (i+1) (by omega) (by omega)
        exact ⟨u,by omega,ur,e⟩
    · intro i j lo ij hi
      obtain ⟨i,rfl⟩ : ∃ u, i=u+1 := ⟨i-1,by omega⟩
      obtain ⟨j,rfl⟩ : ∃ u, j=u+1 := ⟨j-1,by omega⟩
      rw [push,push]
      cases i with
      | zero =>
        obtain ⟨u,hu,ur,e⟩ := g.seen j (by omega) (by omega)
        rw [h,← c,e]
        rcases Nat.eq_or_lt_of_le ur with ueq|ult
        · rw [ueq]
          exact first _ (by omega) (by omega)
        exact last u hu ult
      | succ i => exact g.unique (i+1) j (by omega) (by omega) (by omega)
    · intro two z zs he
      have b1 := g.last (by omega)
      rw [← (List.cons.inj he).1]
      change b-(d+1) = r-(d+2)
      omega

end
end StageZero.Exit

end


/-! ## ExitCode -/
section

/-!
Turn a last-exit trail into a member of the independent finite code
catalogue. For two skeleton edges the interior decoration must have
positive length. Otherwise the skeleton is an ordinary simple cycle.
-/
namespace StageZero.Exit
open Classical Survival
noncomputable section
variable {V : Type} {E : V → V → Prop} {x y : Nat → V} {v : V}
    {a b d k m p r : Nat} {ds : List (Part V)}

theorem Built.skeleton (h : Built x k r 0 p y ds)
    (C : Catalog E) (F : Frame E) (xs : List V) (all : ∀ v, v ∈ xs)
    (w : Walk E x k) (start : x 0 = v) (stop : x k = v) :
    ∃ s, s ∈ skeletons C F v xs.length ∧ s.1 = p ∧ ∀ i, i ≤ p → y i = s.2 i := by
  have pos := h.pos
  have walk := h.trail.walk w
  have left := h.trail.start.trans start
  have right := h.trail.finish.trans stop
  have two : 2 ≤ p := by
    by_cases eq : p = 1
    · have e := walk 0 pos
      rw [show 0+1=p by omega,right,left] at e
      exact False.elim (F.ir v e)
    omega
  by_cases isPair : p = 2
  · subst p
    have mem : y 1 ∈ F.nbr v := by
      apply (F.mem _ _).mpr
      rw [← left]
      exact walk 0 (by decide)
    refine ⟨pair v (y 1),List.mem_append_left _
      (List.mem_map.mpr ⟨_,mem,rfl⟩),rfl,?_⟩
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      simp [pair,left,right]
  have unique : ∀ i j, i < j → j < p → y i ≠ y j := by
    intro i j ij jp
    by_cases z : i = 0
    · rw [z,left,← right]
      exact Ne.symm (h.unique j p (by omega) jp (Nat.le_refl p))
    exact h.unique i j (by omega) ij (by omega)
  have size := vertex_count xs all (x := y) (k := p-1)
    (fun i j ij h => unique i j ij (by omega))
  have good : Valid E v p y := by
    refine ⟨walk,?_,left,right⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with eq|lt
    · exact h.unique _ _ (by omega) (by omega) hi
    exact unique i _ (by omega) lt
  refine ⟨appendAt p (canon p y),?_,rfl,fun i hi => (canon_eval y hi).symm⟩
  refine List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨p-1,List.mem_range.mpr size,?_⟩)
  rw [show p-1+1=p by omega]
  apply List.mem_map.mpr
  refine ⟨canon p y,List.mem_filter.mpr ⟨canon_mem C good,decide_eq_true ⟨by omega,?_⟩⟩,rfl⟩
  intro i j ij jp
  rw [canon_eval y (by omega : i ≤ p),canon_eval y (by omega : j ≤ p)]
  exact unique i j ij jp

structure Coded (C : Catalog E) (F : Frame E) (n : Nat) (v : V) (m : Nat)
    (u : Part V) (z : Code V) : Prop where
  sk : z.1 ∈ skeletons C F v n
  dec : z.2 ∈ decos C m z.1 1 z.1.1
  trail : Trail u.2 0 u.1 z.1.1 z.1.2 z.2

theorem source {C : Catalog E} {u : Part V} (mem : u ∈ positive C v (m+1)) :
    0 < u.1 ∧ u.1 ≤ m+1 ∧ u.2 ∈ C.words v u.1 := by
  obtain ⟨list,pos⟩ := List.mem_filter.mp mem
  obtain ⟨p,hp,hit⟩ := List.mem_flatMap.mp list
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hit
  have := List.mem_range.mp hp
  exact ⟨of_decide_eq_true pos,by unfold appendAt; dsimp; omega,hy⟩

theorem obtain_code (C : Catalog E) (F : Frame E) (xs : List V)
    (all : ∀ v, v ∈ xs) {u : Part V} (mem : u ∈ positive C v (m+1)) :
    ∃ z, Coded C F xs.length v m u z := by
  obtain ⟨pos,bound,ok⟩ := source mem
  obtain ⟨walk,nb,start,stop⟩ := ((C.mem _ _ _).mp ok).1
  obtain ⟨r,hr,rk,close,first⟩ := first_return F walk nb pos (start.trans stop.symm)
  obtain ⟨p,y,ds,g⟩ := build rk (close.symm.trans (start.trans stop.symm)) first
    (show 0 < r by omega)
  obtain ⟨s,sk,eq,view⟩ := g.skeleton C F xs all walk start stop
  subst p
  have trail := g.trail.rewrite view
  refine ⟨(s,ds),sk,?_,trail⟩
  apply trail.decs C walk nb bound s 0 (fun i _ => congrArg s.2 (Nat.zero_add i).symm)
  intro two _ z zs he
  rw [g.extra two _ _ he]
  omega

theorem Coded.length {C : Catalog E} {F : Frame E} {n : Nat}
    {u : Part V} {z : Code V} (h : Coded C F n v m u z) :
    u.1 = z.1.1 + len z.2 := by
  simpa only [Nat.zero_add] using h.trail.length

theorem Coded.payment {C : Catalog E} {F : Frame E} {n : Nat}
    {u : Part V} {z : Code V} (h : Coded C F n v m u z) :
    pay F u = pay F z.1 * prod (pay F) z.2 := by
  have a := h.trail.payment F
  rw [show paid F u.2 0=1 by simp [paid],Nat.one_mul] at a
  exact a

theorem Coded.unique {C : Catalog E} {F : Frame E} {n : Nat}
    {u y : Part V} {z : Code V} (h : Coded C F n v m u z) (g : Coded C F n v m y z)
    (hu : u ∈ positive C v (m+1)) (hy : y ∈ positive C v (m+1)) : u = y := by
  have eq := h.length.trans g.length.symm
  have r := g.trail
  have b := (source hy).2.2
  rw [← eq] at r b
  have t := h.trail.reconstruct r
  exact Prod.ext eq (word_ext C (source hu).2.2 b (fun i hi => t i (Nat.zero_le i) hi))

theorem codes (C : Catalog E) (F : Frame E) (xs : List V)
    (all : ∀ v, v ∈ xs) (v : V) (m : Nat) :
    ∃ f : Part V → Code V,
      (∀ u, u ∈ positive C v (m+1) →
        (f u).1 ∈ skeletons C F v xs.length ∧
        (f u).2 ∈ decos C m (f u).1 1 (f u).1.1 ∧
        u.1 = (f u).1.1 + len (f u).2 ∧
        pay F u = pay F (f u).1 * prod (pay F) (f u).2) ∧
      (∀ u, u ∈ positive C v (m+1) → ∀ y, y ∈ positive C v (m+1) →
        f u = f y → u = y) := by
  have sel (u : Part V) : ∃ z, u ∈ positive C v (m+1) → Coded C F xs.length v m u z := by
    by_cases mem : u ∈ positive C v (m+1)
    · obtain ⟨z,h⟩ := obtain_code C F xs all mem
      exact ⟨z,fun _ => h⟩
    exact ⟨(u,[]),fun h => False.elim (mem h)⟩
  let f := fun u => Classical.choose (sel u)
  have ok (u) (hu : u ∈ positive C v (m+1)) : Coded C F xs.length v m u (f u) :=
    Classical.choose_spec (sel u) hu
  refine ⟨f,fun u hu => ⟨(ok u hu).sk,(ok u hu).dec,(ok u hu).length,(ok u hu).payment⟩,?_⟩
  intro u hu y hy eq
  have h := ok u hu
  rw [eq] at h
  exact h.unique (ok y hy) hu hy

end
end StageZero.Exit

end


/-! ## ExitLowerMass -/
section

/-!
Every even orbit cross term is bounded by the squared energy of the
single-root input times the rooted mass of ordinary nonbacktracking
closed walks. The mass pays for the initial departure, which only
increases the unnormalized integer weight.
-/
namespace StageZero.Exit
open Classical Scalar Embed
noncomputable section

variable {V : Type} {E : V → V → Prop} {xs : List V} {F : Frame E}
    {p : Nat}

theorem return_sum_bound (C : Catalog E) (F : Frame E) (v : V) (hp : 0 < p) :
    sumN (F.nbr v) (fun a => sumN (F.nbr v) (fun b => ret C F.w v p a b)) ≤
      sumN (C.words v p) (fun x => Survival.paid F x p) := by
  unfold ret
  conv =>
    lhs
    arg 2
    ext a
    rw [sn_swap]
  rw [sn_swap (F.nbr v) (C.words v p)]
  apply sn_le
  intro x _
  have hw : 0 < F.w (x 0) := by
    apply Nat.pos_of_ne_zero
    intro z
    have h := F.scale (x 0)
    rw [z,Nat.mul_zero] at h
    exact (Nat.ne_of_gt F.pos) h.symm
  rw [Survival.paid,if_neg (Nat.ne_of_gt hp)]
  apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ hw)
  have eq (a : V) (nz : sumN (F.nbr v) (fun b => entry F.w p a b x) ≠ 0) :
      x 1 = a := by
    apply Classical.byContradiction
    intro bad
    exact nz (by simp [entry,bad])
  apply sn_single (F.nd v)
  · intro a _
    have endEq (b : V) (nz : entry F.w p a b x ≠ 0) : x (p-1) = b := by
      apply Classical.byContradiction
      intro bad
      exact nz (if_neg (fun h => bad h.2))
    apply sn_single (F.nd v)
    · intro b _
      unfold entry
      split
      · exact Nat.le_refl _
      · exact Nat.zero_le _
    · intro b _ hb c _ hc
      exact (endEq b hb).symm.trans (endEq c hc)
  · intro a _ ha b _ hb
    exact (eq a ha).symm.trans (eq b hb)

theorem num_paid (C : Catalog E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (s : Test F) (hp : 0 < p) :
    num xs p s ≤ StageZero.energy (F.nbr s.v) s.u *
      sumN (C.words s.v p) (fun x => Survival.paid F x p) := by
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (return_sum_bound C F s.v hp))
  unfold num act matrix
  rw [← mul_sn]
  apply sn_le
  intro a ha
  rw [← mul_sn,← mul_sn]
  apply sn_le
  intro b hb
  rw [← return_power C F.w xs nd all hp ((F.mem _ _).mp ha)]
  have q : s.u a * s.u b ≤ StageZero.energy (F.nbr s.v) s.u := by
    have u := EuclidNat.young (s.u a) (s.u b)
    have x := sn_one ha (fun i => s.u i * s.u i)
    have y := sn_one hb (fun i => s.u i * s.u i)
    unfold StageZero.energy
    omega
  rw [Nat.mul_comm (ret C F.w s.v p a b), ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ q

theorem orbit_start_step (C : Catalog E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (s : Test F) (i : Nat) :
    2 * OrbitGraph.energy F xs (incoming s) (i+1) ≤
      F.D^2 * OrbitGraph.energy F xs (incoming s) i +
      F.D * (StageZero.energy (F.nbr s.v) s.u *
        sumN (C.words s.v (2*i+2)) (fun x => Survival.paid F x (2*i+2))) := by
  have h := (OrbitGraph.equation_two F nd all (incoming s) i).1
  rw [← num_even nd all s i,Int.natAbs_ofNat] at h
  exact Nat.le_trans h (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (num_paid C nd all s (by omega : 0 < 2*i+2))) _)

end
end StageZero.Exit

end


/-! ## ExitLowerScalar -/
section

/-!
Comparison of an inhomogeneous energy recurrence with two rational rates.
No limiting argument is needed. The explicit witness time can depend on
the graph and the constant prefactor of the closed-walk estimate.
-/
namespace StageZero.Exit
variable {d c n m a b r i : Nat}

def intercept (d c : Nat) : Nat := 1 + 2*d*c

def witnessTime (n d c : Nat) : Nat := 999510 * (n * intercept d c)

private theorem coeff_margin (d c : Nat) :
    1000000^2*intercept d c + 999510^2*(d*c) ≤ 2*999510^2*intercept d c := by
  unfold intercept
  rw [Nat.mul_assoc 2]
  omega

private theorem scalar_step
    (rec : 2*b ≤ d^2*a+d*(m*r))
    (ih : 1000000^(2*i)*a ≤ intercept d c*(999510*d)^(2*i)*m)
    (cost : 1000000^(2*i+2)*r ≤ c*(999510*d)^(2*i+2)) :
    1000000^(2*i+2)*b ≤ intercept d c*(999510*d)^(2*i+2)*m := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  have e : (999510*d)^(2*i+2) = (999510*d)^(2*i)*(999510^2*d^2) := by
    rw [Nat.pow_add, Nat.mul_pow 999510 d 2]
  let w := d^2*(999510*d)^(2*i)*m
  calc
    _ = 1000000^(2*i+2)*(2*b) := by ac_rfl
    _ ≤ 1000000^(2*i+2)*(d^2*a+d*(m*r)) := Nat.mul_le_mul_left _ rec
    _ = 1000000^2*d^2*(1000000^(2*i)*a) + d*m*(1000000^(2*i+2)*r) := by
      rw [Nat.mul_add,Nat.pow_add 1000000 (2*i) 2]
      ac_rfl
    _ ≤ 1000000^2*d^2*(intercept d c*(999510*d)^(2*i)*m) +
        d*m*(c*(999510*d)^(2*i+2)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.mul_le_mul_left _ cost)
    _ = (1000000^2*intercept d c + 999510^2*(d*c))*w := by
      rw [e,Nat.add_mul]
      unfold w
      ac_rfl
    _ ≤ (2*999510^2*intercept d c)*w := Nat.mul_le_mul_right _ (coeff_margin d c)
    _ = _ := by rw [e]; unfold w; ac_rfl

theorem bounded_orbit {f u : Nat → Nat}
    (init : f 0 = m)
    (rec : ∀ j, 2*f (j+1) ≤ d^2*f j+d*(m*u j))
    (cost : ∀ j, j < i → 1000000^(2*j+2)*u j ≤ c*(999510*d)^(2*j+2)) :
    1000000^(2*i)*f i ≤ intercept d c*(999510*d)^(2*i)*m := by
  induction i with
  | zero =>
    simp only [Nat.mul_zero,Nat.pow_zero,Nat.one_mul,Nat.mul_one,init]
    exact Nat.le_mul_of_pos_left _ (by unfold intercept; omega)
  | succ i ih =>
    rw [Nat.mul_succ]
    exact scalar_step (rec i) (ih (fun j hj => cost j (by omega))) (cost i (Nat.lt_succ_self _))

theorem linear_separation (j : Nat) :
    999510^j * (999510 + 27*j) ≤ 999537^j * 999510 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h := Nat.mul_le_mul_left 999537 ih
    rw [Nat.pow_succ,Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc (999537^j)]
    rw [Nat.mul_left_comm 999537, Nat.mul_left_comm 999537 _ 999510] at h
    apply Nat.le_trans _ h
    apply Nat.mul_le_mul_left
    omega

theorem exponential_separation (n d c : Nat) :
    n*intercept d c * 999510^(2*witnessTime n d c) <
      999537^(2*witnessTime n d c) := by
  let j := 2*witnessTime n d c
  apply Nat.lt_of_mul_lt_mul_right (a := 999510)
  apply Nat.lt_of_lt_of_le _ (linear_separation j)
  rw [Nat.mul_comm (n*intercept d c),Nat.mul_assoc]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos (by decide))
  unfold j witnessTime
  rw [Nat.mul_comm (n*intercept d c)]
  omega

theorem orbit_contradiction (hd : 0 < d) (hm : 0 < m)
    (hi : i = witnessTime n d c)
    (upper : 1000000^(2*i)*a ≤ intercept d c*(999510*d)^(2*i)*m)
    (lower : (d*999537)^(2*i)*m ≤ n*1000000^(2*i)*a) : False := by
  subst i
  rw [Nat.mul_assoc n] at lower
  have h := Nat.le_trans lower (Nat.mul_le_mul_left _ upper)
  have g := Nat.mul_lt_mul_of_pos_right (exponential_separation n d c)
    (Nat.mul_pos (Nat.pow_pos (n := 2*witnessTime n d c) hd) hm)
  simp only [Nat.mul_pow,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at h g
  exact Nat.not_lt_of_ge h g

end StageZero.Exit

end


/-! ## ExitLower -/
section

/-!
A finite terminal obstruction for a core with minimum degree two and
small total deficit. At some positive even length in the explicit finite
range the paid rooted nonbacktracking return mass must beat any chosen
constant times (.999510 D)^p. No uniform choice of heavy vertex is needed.
-/
namespace StageZero.Exit
open Embed
noncomputable section
variable {V : Type} {E : V → V → Prop} {xs : List V}

theorem no_finite_bound (C : Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (hn : 0 < xs.length) (minimum : ∀ v, 2 ≤ degree F v)
    (small : 1000 * sumN xs (fun v => 3 - degree F v) ≤ xs.length)
    (c : Nat)
    (cost : ∀ v j, j < witnessTime xs.length F.D c →
      1000000^(2*j+2) * sumN (C.words v (2*j+2))
        (fun x => Survival.paid F x (2*j+2)) ≤ c * (999510*F.D)^(2*j+2)) : False := by
  let i := witnessTime xs.length F.D c
  obtain ⟨s,lower⟩ := Deficit.heavy F nd all hn minimum small i
  have upper := bounded_orbit (d := F.D) (i := i) (c := c)
    (f := OrbitGraph.energy F xs (incoming s))
    (u := fun j => sumN (C.words s.v (2*j+2)) (fun x => Survival.paid F x (2*j+2)))
    (incoming_energy nd all s) (orbit_start_step C nd all s) (cost s.v)
  exact orbit_contradiction F.pos s.nz (n := xs.length) (c := c) (i := i) rfl upper lower

theorem heavy_return (C : Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (hn : 0 < xs.length) (minimum : ∀ v, 2 ≤ degree F v)
    (small : 1000 * sumN xs (fun v => 3 - degree F v) ≤ xs.length) (c : Nat) :
    ∃ v j, j < witnessTime xs.length F.D c ∧
      c * (999510*F.D)^(2*j+2) < 1000000^(2*j+2) * sumN (C.words v (2*j+2))
        (fun x => Survival.paid F x (2*j+2)) := by
  apply Classical.byContradiction
  intro no
  exact no_finite_bound C F nd all hn minimum small c
    (fun v j hj => Nat.le_of_not_lt (fun h => no ⟨v,j,hj,h⟩))

theorem terminal_lower (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (hn : 0 < xs.length) (minimum : ∀ v, 2 ≤ degree F v)
    (small : 1000 * sumN xs (fun v => 3 - degree F v) ≤ xs.length)
    (cost : ∀ v p, 1000000^p * sumN ((catalog E xs all).words v p)
        (fun x => Survival.paid F x p) ≤ 2 * (999510*F.D)^p) : False :=
  no_finite_bound (catalog E xs all) F nd all hn minimum small 2
    (fun v j _ => cost v (2*j+2))

end
end StageZero.Exit

end


/-! ## ExitLowerSafe -/
section

/-!
A single finite truncation already suffices for the contradiction.
Only the positive part of the closed-walk series is used here.
-/
namespace StageZero.Exit
noncomputable section
variable {V : Type} {E : V → V → Prop} {xs : List V} {p m : Nat}

theorem paid_of_safe (C : Catalog E) (F : Frame E) (safe : Safe C F m)
    (v : V) (hp : 0 < p) (hm : p ≤ m) :
    1000000^p * sumN (C.words v p) (fun x => Survival.paid F x p) ≤ (999510*F.D)^p := by
  have pay_le : sumN (C.words v p) (fun x => unit F m (appendAt p x)) ≤ nonempty C F m v := by
    have h := charge (C.nd v p) (positive C v m) (fun _ => [()])
      (fun x => unit F m (appendAt p x)) (fun u _ => unit F m u)
      (appendAt p) (fun _ => ()) (by
        intro x hx _
        refine ⟨List.mem_filter.mpr ⟨?_,decide_eq_true hp⟩,by simp,Nat.le_refl _⟩
        exact List.mem_flatMap.mpr ⟨p,List.mem_range.mpr (by omega),
          List.mem_map.mpr ⟨x,hx,rfl⟩⟩)
      (fun _ _ _ _ he _ => (Prod.mk.inj he).2)
    simpa only [sn_cons,sn_nil,Nat.add_zero] using h
  have pos : 0 < D F := Nat.mul_pos (by decide) F.pos
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := m-p) pos)
  change U^p * _ * D F^(m-p) ≤ D F^p * D F^(m-p)
  rw [← Nat.pow_add,Nat.add_sub_of_le hm,← mul_sn,← sn_mul]
  exact Nat.le_trans pay_le (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 100000))
    (safe v))

theorem no_safe_end (C : Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (hn : 0 < xs.length) (minimum : ∀ v, 2 ≤ degree F v)
    (small : 1000 * sumN xs (fun v => 3 - degree F v) ≤ xs.length)
    (safe : Safe C F (2*witnessTime xs.length F.D 1)) : False := by
  apply no_finite_bound C F nd all hn minimum small 1
  intro v j hj
  rw [Nat.one_mul]
  exact paid_of_safe C F safe v (by omega) (by omega)

theorem no_safe (C : Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (hn : 0 < xs.length) (minimum : ∀ v, 2 ≤ degree F v)
    (small : 1000 * sumN xs (fun v => 3 - degree F v) ≤ xs.length)
    (safe : ∀ m, Safe C F m) : False :=
  no_safe_end C F nd all hn minimum small (safe _)

end
end StageZero.Exit

end


/-! ## ExitScale -/
section

/-!
Exact conversion of a coded word to an integer product. The powers
of D are cleared before summation. Even the constituents of length
zero receive their own common denominator. Dropping the total length
constraint for other codes only increases the upper sum.
-/
namespace StageZero.Exit
open Classical
noncomputable section
variable {V : Type} {E : V → V → Prop} {C : Catalog E} {v : V}
    {m n i p : Nat} {u y : Part V} {ds : List (Part V)}

theorem loops_cap (h : u ∈ loops C v m) : u.1 ≤ m := by
  obtain ⟨p,hp,hs⟩ := List.mem_flatMap.mp h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hs
  exact Nat.le_of_lt_succ (List.mem_range.mp hp)

theorem decos_cap (h : ds ∈ decos C m y i p) :
    ds.length = p ∧ ∀ d, d ∈ ds → d.1 ≤ m := by
  induction p generalizing i ds with
  | zero =>
    simp only [decos_zero,List.mem_singleton] at h
    subst ds
    simp
  | succ p ih =>
    rw [decos_succ] at h
    obtain ⟨d,hd,hs⟩ := List.mem_flatMap.mp h
    obtain ⟨zs,hz,rfl⟩ := List.mem_map.mp hs
    obtain ⟨he,ha⟩ := ih hz
    refine ⟨by simp only [List.length_cons,he],?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with e|mem
    · subst q
      unfold choices at hd
      split at hd
      · exact loops_cap (List.mem_filter.mp hd).1
      · exact loops_cap hd
    · exact ha _ mem

theorem unit_exact (F : Frame E) (h : u.1 ≤ m) :
    D F^u.1 * unit F m u = (U^u.1 * pay F u) * D F^m := by
  rw [unit, Nat.mul_left_comm, ← Nat.pow_add, Nat.add_sub_of_le h]

theorem prod_exact (F : Frame E) (h : ∀ d, d ∈ ds → d.1 ≤ m) :
    D F^len ds * prod (unit F m) ds =
      U^len ds * prod (pay F) ds * (D F^m)^ds.length := by
  induction ds with
  | nil => simp [len, prod_nil]
  | cons d ds ih =>
    have e : len (d::ds) = d.1 + len ds := by simp [len]
    rw [e,Nat.pow_add,Nat.pow_add,List.length_cons,Nat.pow_succ,prod_cons,prod_cons]
    rw [show D F^d.1*D F^len ds*(unit F m d*prod (unit F m) ds) =
        (D F^d.1*unit F m d)*(D F^len ds*prod (unit F m) ds) by ac_rfl,
        unit_exact F (h d List.mem_cons_self),
        ih (fun q hq => h _ (List.mem_cons_of_mem d hq))]
    ac_rfl

theorem block_exact (F : Frame E) (hy : y.1 ≤ n) (hd : ds.length = y.1)
    (small : ∀ d, d ∈ ds → d.1 ≤ m)
    (length : u.1=y.1+len ds) (weight : pay F u=pay F y * prod (pay F) ds) :
    D F^u.1 * block F m n y ds = (U^u.1 * pay F u) * (base F*D F^m)^n := by
  rw [length,weight,block,Nat.pow_add,Nat.pow_add]
  have aux := prod_exact F small
  rw [hd] at aux
  calc
    _ = U^y.1 * pay F y * ((100000:Nat)^y.1*D F^y.1) *
        (D F^len ds*prod (unit F m) ds) * (base F*D F^m)^(n-y.1) := by ac_rfl
    _ = _ := by
      rw [aux, ← Nat.mul_pow]
      change _ * base F^y.1 * _ * _ = _
      rw [show (base F*D F^m)^n =
        (base F*D F^m)^y.1 * (base F*D F^m)^(n-y.1) by
          rw [← Nat.pow_add,Nat.add_sub_of_le hy],Nat.mul_pow _ _ y.1]
      ac_rfl

theorem code_scale (F : Frame E) (hu : u ∈ positive C v (m+1))
    (hy : y.1 ≤ n) (hd : ds ∈ decos C m y 1 y.1)
    (length : u.1=y.1+len ds) (weight : pay F u=pay F y * prod (pay F) ds) :
    (base F*D F^m)^n * unit F (m+1) u = D F^(m+1) * block F m n y ds := by
  obtain ⟨num,small⟩ := decos_cap hd
  apply Nat.eq_of_mul_eq_mul_left (show 0 < D F^u.1 from
    Nat.pow_pos (Nat.mul_pos (by decide) F.pos))
  rw [Nat.mul_left_comm,unit_exact F (loops_cap (List.mem_filter.mp hu).1),
    Nat.mul_left_comm (D F^u.1),block_exact F hy num small length weight]
  ac_rfl


theorem charge_code (C : Catalog E) (F : Frame E) (v : V) (m n : Nat)
    (nd : (positive C v (m+1)).Nodup)
    (cap : ∀ y, y ∈ skeletons C F v n → y.1 ≤ n)
    (code : ∃ f : Part V → Code V,
      (∀ u, u ∈ positive C v (m+1) →
        (f u).1 ∈ skeletons C F v n ∧
        (f u).2 ∈ decos C m (f u).1 1 (f u).1.1 ∧
        u.1=(f u).1.1+len (f u).2 ∧
        pay F u=pay F (f u).1 * prod (pay F) (f u).2) ∧
      (∀ u, u ∈ positive C v (m+1) → ∀ y, y ∈ positive C v (m+1) → f u=f y → u=y)) :
    (base F*D F^m)^n * nonempty C F (m+1) v ≤ D F^(m+1) *
      sumN (skeletons C F v n) (fun y => sumN (decos C m y 1 y.1) (block F m n y)) := by
  obtain ⟨f,ok,inj⟩ := code
  unfold nonempty
  simp only [← mul_sn]
  apply charge nd (skeletons C F v n) (fun y => decos C m y 1 y.1)
    _ (fun y ds => D F^(m+1) * block F m n y ds) (fun u => (f u).1) (fun u => (f u).2)
  · intro u hu _
    obtain ⟨hy,hd,hl,hp⟩ := ok u hu
    exact ⟨hy,hd,Nat.le_of_eq (code_scale F hu (cap _ hy) hd hl hp)⟩
  · intro u hu y hy h1 h2
    exact inj u hu y hy (Prod.ext h1 h2)

end
end StageZero.Exit

end


/-! ## ExitPair -/
section

/-!
A two-edge skeleton carries one factor 100001, accounting for
a nonempty interior return and an unrestricted final remainder.
The graph part of its mass is at most three quarters after dividing
by F.D squared, regardless of the vertex degrees.
-/
namespace StageZero.Exit
noncomputable section
variable {V : Type} {E : V → V → Prop}

theorem pair_degree (F : Frame E) (v : V) :
    2 * ((F.nbr v).length * F.w v) ≤ 3 * F.D := by
  have h := Nat.mul_le_mul_right (F.w v)
    (show (F.nbr v).length ≤ (F.nbr v).length - 1 + 1 by omega)
  rw [Nat.add_mul,Nat.one_mul] at h
  have a := F.degree_le v
  have b := F.two_le v
  omega

theorem pair_mass (F : Frame E) (v : V) :
    4 * sumN (F.nbr v) (fun a => F.w v * F.w a) ≤ 3 * F.D^2 := by
  have b : 2 * sumN (F.nbr v) F.w ≤ (F.nbr v).length * F.D := by
    rw [← mul_sn, ← sn_const]
    exact sn_le (fun a _ => F.two_le a)
  rw [mul_sn,Nat.pow_two]
  calc
    _ = 2*F.w v * (2*sumN (F.nbr v) F.w) := by rw [show 4=2*2 by decide]; ac_rfl
    _ ≤ 2*F.w v*((F.nbr v).length*F.D) := Nat.mul_le_mul_left _ b
    _ = 2*((F.nbr v).length*F.w v)*F.D := by ac_rfl
    _ ≤ 3*F.D*F.D := Nat.mul_le_mul_right _ (pair_degree F v)
    _ = _ := by ac_rfl

theorem pair_sum (F : Frame E) (v : V) {n : Nat} (hn : 2 ≤ n) :
    10000000 * sumN ((F.nbr v).map (pair v)) (weight F n) ≤ 76*base F^n := by
  have e : sumN ((F.nbr v).map (pair v)) (weight F n) =
      U^2 * sumN (F.nbr v) (fun a => F.w v * F.w a) * 100001 * base F^(n-2) := by
    rw [← mul_sn,← sn_mul,← sn_mul]
    simp [sumN,List.map_map,Function.comp_def,pair,weight,pay,Survival.paid,wt_two]
  have cap : 10000000 * U^2 * 100001 * 3 ≤ 4*76*(100000*999510)^2 := by decide
  rw [e]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  calc
    _ = 10000000*U^2*100001 * (4*sumN (F.nbr v) (fun a => F.w v*F.w a)) *
        base F^(n-2) := by ac_rfl
    _ ≤ 10000000*U^2*100001 * (3*F.D^2) * base F^(n-2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pair_mass F v))
    _ = (10000000 * U^2 * 100001 * 3)*F.D^2*base F^(n-2) := by ac_rfl
    _ ≤ (4*76*(100000*999510)^2)*F.D^2*base F^(n-2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cap)
    _ = 4*(76*base F^n) := by
      rw [Nat.mul_assoc (4*76),← Nat.mul_pow, Nat.mul_assoc 100000 999510]
      change 4*76*base F^2*base F^(n-2) = _
      rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le hn,Nat.mul_assoc]

theorem skeletons_cap (C : Catalog E) (F : Frame E) (v : V) {n : Nat} (hn : 2 ≤ n) :
    ∀ y, y ∈ skeletons C F v n → y.1 ≤ n := by
  intro y hy
  rcases List.mem_append.mp hy with l|r
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp l
    exact hn
  · obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp r
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mp hi

end
end StageZero.Exit

end


/-! ## ExitSimple -/
section

/-!
The simple skeleton charge includes the factor at every skeleton
vertex, including the final remainder. The exceptional pair is in a
separate list and never contributes here.
-/
namespace StageZero.Exit
open Classical
noncomputable section
variable {V : Type} {E : V → V → Prop}

private theorem flatten_sum {X Y : Type} (xs : List X) (f : X → List Y) (g : Y → Nat) :
    sumN (xs.flatMap f) g = sumN xs (fun x => sumN (f x) g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,sn_append,ih,sn_cons]

theorem simple_mass (C : Catalog E) (F : Frame E) (v : V) (n p : Nat) (hp : 0 < p) :
    sumN (simple C v p) (weight F n) =
      U^p * 100001^p * base F^(n-p) * Escape.loops C F p v := by
  let test (x : Nat → V) := decide (3 ≤ p ∧ ∀ i j, i < j → j < p → x i ≠ x j)
  have h : sumN (simple C v p) (weight F n) =
      sumN ((C.words v p).filter test) (fun x => weight F n (appendAt p x)) := by
    simp only [simple, test, sumN, List.map_map, Function.comp_def]
  rw [h,sn_filter,Escape.loops,← Nat.mul_assoc,← mul_sn]
  apply sn_congr
  intro x hx
  have first : x 0 = v := ((C.mem _ _ _).mp hx).1.2.2.1
  unfold test
  simp only [decide_eq_true_eq]
  split
  · rename_i h
    have ne : p ≠ 2 := by omega
    simp only [weight,appendAt,pay,Survival.paid,if_neg ne,if_neg (Nat.ne_of_gt hp),first]
    ac_rfl
  · rw [Nat.mul_zero]

private theorem scale {A B L M r D : Nat} (i : Nat)
    (hb : 0 < B) (cap : 1000000*A ≤ 999491*B)
    (h : M*B^i*L ≤ 2*(r*A^i)*D^(i+1)) :
    10*M*(U^(i+1)*100001^(i+1)*L) ≤
      21*(100000*(999510*D))^(i+1)*r := by
  have a : U*100001*A ≤ 100000*999510*B := by
    have t := Nat.mul_le_mul_left 100001 cap
    rw [U, Nat.mul_assoc, Nat.mul_left_comm 1000000]
    omega
  have small := Nat.pow_le_pow_left a i
  have c : 10*U*100001*2 ≤ 21*(100000*999510) := by decide
  have g := Nat.mul_le_mul c small
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hb : 0 < B^i)
  calc
    _ = (10*U^(i+1)*100001^(i+1))*(M*B^i*L) := by ac_rfl
    _ ≤ (10*U^(i+1)*100001^(i+1))*(2*(r*A^i)*D^(i+1)) :=
      Nat.mul_le_mul_left _ h
    _ ≤ _ := by
      have e := Nat.mul_le_mul_right (D^(i+1)*r) g
      simp only [Nat.mul_pow, Nat.pow_succ, Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at e ⊢
      exact e

theorem simple_term (F : Frame E) (xs : List V) (all : ∀ v, v ∈ xs) (v : V)
    {A B M r i : Nat} (hb : 0 < B) (cap : 1000000*A ≤ 999491*B)
    (hi : i < xs.length)
    (h : (Path.simpleRadius F xs all (i+1)).upper (M*B^i) (r*A^i)) :
    10*M*sumN (simple (catalog E xs all) v (i+1)) (weight F xs.length)
      ≤ 21*base F^xs.length*r := by
  have b := scale i hb cap (Escape.local_bound F all (Nat.succ_pos i) h v)
  rw [simple_mass _ _ _ _ _ (Nat.succ_pos i)]
  have e := Nat.mul_le_mul_right (base F^(xs.length-(i+1))) b
  change _ ≤ 21*base F^xs.length*r
  rw [show base F^xs.length=base F^(i+1)*base F^(xs.length-(i+1)) by
    rw [← Nat.pow_add,Nat.add_sub_of_le hi]]
  simpa only [base,D,Nat.succ_eq_add_one,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using e

theorem simple_sum (F : Frame E) (xs : List V) (all : ∀ v, v ∈ xs) (v : V)
    {A B M : Nat} {w : Nat → Nat} (ha : 0 < A) (hb : 0 < B) (hm : 0 < M)
    (cap : 1000000*A ≤ 999491*B)
    (bound : ∀ i, i < xs.length →
      (Path.simpleRadius F xs all (i+1)).upper (M*B^i) (w i*A^i))
    (budget : 1000000 * sumN (List.range xs.length) w ≤ M) :
    10000000 * sumN ((List.range xs.length).flatMap
      (fun i => simple (catalog E xs all) v (i+1))) (weight F xs.length)
      ≤ 21*base F^xs.length := by
  have _ := ha
  have b := sn_le (xs := List.range xs.length) (fun i hi =>
    simple_term F xs all v hb cap (List.mem_range.mp hi) (bound i (List.mem_range.mp hi)))
  rw [mul_sn,mul_sn] at b
  rw [flatten_sum]
  apply Nat.le_of_mul_le_mul_right _ hm
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ budget)
  rw [Nat.mul_left_comm (21*base F^xs.length)]
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ b)
  rw [show 10000000=1000000*10 by decide]
  exact Nat.le_of_eq (by ac_rfl)

end
end StageZero.Exit

end


/-! ## ExitDeco -/
section

/-!
Every positive-length loop has one explicit length label. There is
at most one zero-length word, and the distinction is essential at
the interior vertex of a length-two skeleton.
-/
namespace StageZero.Exit
open Classical
noncomputable section
variable {V : Type} {E : V → V → Prop} {m n : Nat}

private theorem flat_nd (C : Catalog E) (v : V) (ps : List Nat) (nd : ps.Nodup) :
    (ps.flatMap (fun p => (C.words v p).map (appendAt p))).Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.flatMap_cons]
    obtain ⟨notin,tail⟩ := List.nodup_cons.mp nd
    refine List.pairwise_append.mpr ⟨?_,ih tail,?_⟩
    · exact List.Pairwise.map _ (fun _ _ ne e => ne (Prod.mk.inj e).2) (C.nd v p)
    · intro a ha b hb e
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨q,hq,mem⟩ := List.mem_flatMap.mp hb
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp mem
      exact notin ((Prod.mk.inj e).1.symm ▸ hq)

theorem loops_nd (C : Catalog E) (v : V) (m : Nat) :
    (loops C v m).Nodup := flat_nd C v _ List.nodup_range

theorem positive_nd (C : Catalog E) (v : V) (m : Nat) :
    (positive C v m).Nodup := List.Pairwise.filter _ (loops_nd C v m)

private theorem loop_member (C : Catalog E) (v : V) (m : Nat) {u : Part V}
    (hu : u ∈ loops C v m) : u.1 ≤ m ∧ u.2 ∈ C.words v u.1 := by
  obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp hu
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  exact ⟨Nat.le_of_lt_succ (List.mem_range.mp hp),hx⟩

theorem safe_zero (C : Catalog E) (F : Frame E) : Safe C F 0 := by
  intro v
  have h : positive C v 0 = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro u hu
    have hm := (loop_member C v 0 hu).1
    simp only [decide_eq_true_eq]
    omega
  simp [nonempty,h]

theorem empty_bound (C : Catalog E) (F : Frame E) (m : Nat) (v : V) :
    sumN (loops C v m) (fun u => if 0 < u.1 then 0 else unit F m u) ≤ D F^m := by
  apply sn_single (loops_nd C v m)
  · intro u _
    split
    · exact Nat.zero_le _
    · next h => simp [unit,pay,Survival.paid,show u.1=0 by omega]
  · intro a ha live b hb live'
    have ea : a.1=0 := Nat.eq_zero_of_not_pos fun hp => live (if_pos hp)
    have eb : b.1=0 := Nat.eq_zero_of_not_pos fun hp => live' (if_pos hp)
    have ma := (loop_member C v m ha).2
    have mb := (loop_member C v m hb).2
    rw [ea] at ma
    rw [eb] at mb
    refine Prod.ext (ea.trans eb.symm) (word_ext C ma mb ?_)
    intro i hi
    rw [show i=0 by omega]
    exact (((C.mem _ _ _).mp ma).1.2.2.1).trans (((C.mem _ _ _).mp mb).1.2.2.1).symm

theorem total_bound (C : Catalog E) (F : Frame E) (safe : Safe C F m) (v : V) :
    100000 * total C F m v ≤ 100001 * D F^m := by
  have eq : total C F m v = nonempty C F m v +
      sumN (loops C v m) (fun u => if 0 < u.1 then 0 else unit F m u) := by
    unfold total nonempty positive
    rw [sn_filter,← sn_add]
    apply sn_congr
    intro u _
    by_cases h : 0 < u.1 <;> simp [h]
  have g := safe v
  have e := empty_bound C F m v
  omega

private theorem sum_flat {A B : Type} (xs : List A) (f : A → List B) (g : B → Nat) :
    sumN (xs.flatMap f) g = sumN xs (fun x => sumN (f x) g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,sn_append,ih,sn_cons]

private theorem sum_map {A B : Type} (xs : List A) (f : A → B) (g : B → Nat) :
    sumN (xs.map f) g = sumN xs (fun x => g (f x)) := by
  simp [sumN,Function.comp_def]

theorem deco_step (C : Catalog E) (F : Frame E) (m : Nat) (u : Part V) (i p : Nat) :
    sumN (decos C m u i (p+1)) (prod (unit F m)) =
    sumN (choices C m u i) (unit F m) *
      sumN (decos C m u (i+1) p) (prod (unit F m)) := by
  rw [decos_succ,sum_flat,← sn_mul]
  apply sn_congr
  intro y _
  rw [sum_map,← mul_sn]
  rfl

theorem choice_bound (C : Catalog E) (F : Frame E) (safe : Safe C F m)
    (u : Part V) (i : Nat) :
    100000 * sumN (choices C m u i) (unit F m) ≤ 100001 * D F^m := by
  unfold choices
  split
  · exact Nat.le_trans (safe _) (Nat.le_mul_of_pos_left _ (by decide))
  · exact total_bound C F safe _

theorem deco_bound (C : Catalog E) (F : Frame E) (safe : Safe C F m)
    (u : Part V) (i p : Nat) :
    100000^p * sumN (decos C m u i p) (prod (unit F m)) ≤ 100001^p * D F^(m*p) := by
  induction p generalizing i with
  | zero => simp [decos_zero,prod_nil]
  | succ p ih =>
    rw [deco_step, Nat.pow_succ', Nat.pow_succ', Nat.mul_succ m p,
      Nat.add_comm (m*p), Nat.pow_add]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans (Nat.mul_le_mul (choice_bound C F safe u i) (ih (i+1))) (Nat.le_of_eq (by ac_rfl)))

theorem mandatory_bound (C : Catalog E) (F : Frame E) (safe : Safe C F m) (u : Part V) :
    100000^u.1 * sumN (decos C m u 1 u.1) (prod (unit F m)) ≤
      (if u.1 = 2 then 100001 else 100001^u.1) * D F^(m*u.1) := by
  by_cases h : u.1 = 2
  · rw [if_pos h,h,deco_step,Nat.pow_two,Nat.mul_two,Nat.pow_add]
    have hp : 100000 * sumN (choices C m u 1) (unit F m) ≤ D F^m := by
      rw [choices,if_pos ⟨h,rfl⟩]
      exact safe _
    have tail := deco_bound C F safe u 2 1
    rw [Nat.pow_one,Nat.pow_one,Nat.mul_one] at tail
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans (Nat.mul_le_mul hp tail) (Nat.le_of_eq (by ac_rfl)))
  · rw [if_neg h]
    exact deco_bound C F safe u 1 u.1

theorem block_sum (C : Catalog E) (F : Frame E) (safe : Safe C F m)
    (u : Part V) (le : u.1 ≤ n) :
    sumN (decos C m u 1 u.1) (block F m n u) ≤ D F^(m*n)*weight F n u := by
  let a := U^u.1 * pay F u
  let b := (base F * D F^m)^(n-u.1)
  let l := sumN (decos C m u 1 u.1) (prod (unit F m))
  let r := if u.1 = 2 then 100001 else 100001^u.1
  calc
    _ = a * (100000^u.1*l) * b := by
      unfold a l b block
      rw [sn_mul,mul_sn,Nat.mul_assoc (U^u.1 * pay F u)]
    _ ≤ a * (r * D F^(m*u.1)) * b :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left a (mandatory_bound C F safe u))
    _ = _ := by
      unfold a r b weight
      rw [Nat.mul_pow, ← Nat.pow_mul, show m*n=m*u.1+m*(n-u.1) by
        rw [← Nat.mul_add,Nat.add_sub_of_le le], Nat.pow_add]
      ac_rfl

end
end StageZero.Exit

end


/-! ## ExitEnd -/
section

/-! Finite last-exit summation. In particular no convergence assumption on a
series of closed walks, and no lower bound on the number of long open paths,
is needed. -/
namespace StageZero.Exit
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} {E : V → V → Prop} {xs : List V}

theorem skeleton_sum (F : Frame E) (all : ∀ v, v ∈ xs) (hn : 2 ≤ xs.length)
    {A B M : Nat} {w : Nat → Nat} (ha : 0 < A) (hb : 0 < B) (hm : 0 < M)
    (cap : 1000000*A ≤ 999491*B)
    (bound : ∀ i, i < xs.length →
      (Path.simpleRadius F xs all (i+1)).upper (M*B^i) (w i*A^i))
    (budget : 1000000 * sumN (List.range xs.length) w ≤ M) (v : V) :
    100000 * sumN (skeletons (catalog E xs all) F v xs.length) (weight F xs.length)
      ≤ base F^xs.length := by
  have h := simple_sum F xs all v ha hb hm cap bound budget
  have k := pair_sum F v hn
  unfold skeletons
  rw [sn_append,Nat.mul_add]
  omega

theorem safe_step (C : Catalog E) (F : Frame E) (all : ∀ v, v ∈ xs)
    (hn : 2 ≤ xs.length)
    (bd : ∀ v, 100000 * sumN (skeletons C F v xs.length) (weight F xs.length)
      ≤ base F^xs.length) {m : Nat} (safe : Safe C F m) : Safe C F (m+1) := by
  intro v
  let n := xs.length
  have cap := skeletons_cap C F v hn
  have pay := charge_code C F v m n (positive_nd C v _) cap (codes C F xs all v m)
  have b := sn_le (xs := skeletons C F v n) (fun y hy => block_sum C F safe y (cap y hy))
  rw [mul_sn] at b
  have pd : 0 < D F := Nat.mul_pos (by decide) F.pos
  have pb : 0 < base F := Nat.mul_pos (by decide) pd
  apply Nat.le_of_mul_le_mul_left (c := (base F*D F^m)^n) _
    (Nat.pow_pos (Nat.mul_pos pb (Nat.pow_pos pd)))
  calc
    _ = 100000 * ((base F*D F^m)^n * nonempty C F (m+1) v) := by ac_rfl
    _ ≤ 100000 * (D F^(m+1) * (D F^(m*n) *
        sumN (skeletons C F v n) (weight F n))) :=
      Nat.mul_le_mul_left _ (Nat.le_trans pay (Nat.mul_le_mul_left _ b))
    _ = D F^(m+1) * (D F^(m*n) *
          (100000*sumN (skeletons C F v n) (weight F n))) := by ac_rfl
    _ ≤ D F^(m+1) * (D F^(m*n) * base F^n) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (bd v))
    _ = _ := by rw [Nat.mul_pow, ← Nat.pow_mul]; ac_rfl

theorem no_small_cycles (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (hn : 0 < xs.length) (minimum : ∀ v, 2 ≤ degree F v)
    (small : 1000 * sumN xs (fun v => 3-degree F v) ≤ xs.length)
    {A B M : Nat} {w : Nat → Nat} (ha : 0 < A) (hb : 0 < B) (hm : 0 < M)
    (cap : 1000000*A ≤ 999491*B)
    (bound : ∀ i, i < xs.length →
      (Path.simpleRadius F xs all (i+1)).upper (M*B^i) (w i*A^i))
    (budget : 1000000 * sumN (List.range xs.length) w ≤ M) : False := by
  let v := xs[0]'hn
  have siz : 2 ≤ xs.length := by
    apply Nat.le_trans (minimum v)
    have q := charge (F.nd v) xs (fun _ => [()]) (fun _ => 1) (fun _ _ => 1) id
      (fun _ => ()) (fun _ _ _ => ⟨all _,by simp,Nat.le_refl _⟩)
      (fun _ _ _ _ e _ => e)
    simpa only [degree,sn_cons,sn_nil,Nat.add_zero,sn_const,Nat.mul_one,List.length_cons,List.length_nil,Nat.zero_add] using q
  apply no_safe (catalog E xs all) F nd all hn minimum small
  intro m
  induction m with
  | zero => exact safe_zero _ _
  | succ m ih =>
    exact safe_step _ F all siz (skeleton_sum F all siz ha hb hm cap bound budget) ih

end
end StageZero.Exit

end


/-! ## SmallExit -/
section

/-! A second numerical choice in the last-exit estimate for short girth.
Use the same codes and the same finite obstruction as ExitEnd.
The allowance for positive returns is 1/10000 and the total normalized
cycle budget is 1/100000 at a rate bounded by .9994. -/
namespace StageZero.SmallExit
open Classical
open Exit (Part Code appendAt positive skeletons decos choices pair simple pay prod len
  decos_zero prod_nil D U unit nonempty total loops positive_nd empty_bound deco_step prod_exact
  unit_exact decos_cap loops_cap codes pair_mass skeletons_cap no_finite_bound witnessTime)
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} {E : V → V → Prop} {xs : List V} {C : Catalog E} {v : V}
    {m n i p : Nat} {u y : Part V} {ds : List (Part V)}

def Safe (C : Catalog E) (F : Frame E) (m : Nat) :=
  ∀ v, 10000*nonempty C F m v ≤ D F^m
def base (F : Frame E) := 10000*D F
def weight (F : Frame E) (n : Nat) (u : Part V) :=
  U^u.1 * pay F u * (if u.1 = 2 then 10001 else 10001^u.1) * base F^(n-u.1)
def block (F : Frame E) (m n : Nat) (u : Part V) (ds : List (Part V)) :=
  U^u.1 * pay F u * (10000^u.1) * prod (unit F m) ds *
    (base F * D F^m)^(n-u.1)

theorem block_exact (F : Frame E) (hy : y.1 ≤ n) (hd : ds.length = y.1)
    (small : ∀ d, d ∈ ds → d.1 ≤ m)
    (length : u.1=y.1+len ds) (weight : pay F u=pay F y * prod (pay F) ds) :
    D F^u.1 * block F m n y ds = (U^u.1 * pay F u) * (base F*D F^m)^n := by
  rw [length,weight,block,Nat.pow_add,Nat.pow_add]
  have aux := prod_exact F small
  rw [hd] at aux
  calc
    _ = U^y.1 * pay F y * ((10000:Nat)^y.1*D F^y.1) *
        (D F^len ds*prod (unit F m) ds) * (base F*D F^m)^(n-y.1) := by ac_rfl
    _ = _ := by
      rw [aux, ← Nat.mul_pow]
      change _ * base F^y.1 * _ * _ = _
      rw [show (base F*D F^m)^n =
        (base F*D F^m)^y.1 * (base F*D F^m)^(n-y.1) by
          rw [← Nat.pow_add,Nat.add_sub_of_le hy],Nat.mul_pow _ _ y.1]
      ac_rfl

theorem code_scale (F : Frame E) (hu : u ∈ positive C v (m+1))
    (hy : y.1 ≤ n) (hd : ds ∈ decos C m y 1 y.1)
    (length : u.1=y.1+len ds) (weight : pay F u=pay F y * prod (pay F) ds) :
    (base F*D F^m)^n * unit F (m+1) u = D F^(m+1) * block F m n y ds := by
  obtain ⟨num,small⟩ := decos_cap hd
  apply Nat.eq_of_mul_eq_mul_left (show 0 < D F^u.1 from
    Nat.pow_pos (Nat.mul_pos (by decide) F.pos))
  rw [Nat.mul_left_comm,unit_exact F (loops_cap (List.mem_filter.mp hu).1),
    Nat.mul_left_comm (D F^u.1),block_exact F hy num small length weight]
  ac_rfl


theorem charge_code (C : Catalog E) (F : Frame E) (v : V) (m n : Nat)
    (nd : (positive C v (m+1)).Nodup)
    (cap : ∀ y, y ∈ skeletons C F v n → y.1 ≤ n)
    (code : ∃ f : Part V → Code V,
      (∀ u, u ∈ positive C v (m+1) →
        (f u).1 ∈ skeletons C F v n ∧
        (f u).2 ∈ decos C m (f u).1 1 (f u).1.1 ∧
        u.1=(f u).1.1+len (f u).2 ∧
        pay F u=pay F (f u).1 * prod (pay F) (f u).2) ∧
      (∀ u, u ∈ positive C v (m+1) → ∀ y, y ∈ positive C v (m+1) → f u=f y → u=y)) :
    (base F*D F^m)^n * nonempty C F (m+1) v ≤ D F^(m+1) *
      sumN (skeletons C F v n) (fun y => sumN (decos C m y 1 y.1) (block F m n y)) := by
  obtain ⟨f,ok,inj⟩ := code
  unfold nonempty
  simp only [← mul_sn]
  apply charge nd (skeletons C F v n) (fun y => decos C m y 1 y.1)
    _ (fun y ds => D F^(m+1) * block F m n y ds) (fun u => (f u).1) (fun u => (f u).2)
  · intro u hu _
    obtain ⟨hy,hd,hl,hp⟩ := ok u hu
    exact ⟨hy,hd,Nat.le_of_eq (code_scale F hu (cap _ hy) hd hl hp)⟩
  · intro u hu y hy h1 h2
    exact inj u hu y hy (Prod.ext h1 h2)

theorem safe_zero (C : Catalog E) (F : Frame E) : Safe C F 0 := by
  intro v
  have := Exit.safe_zero C F v
  omega

theorem total_bound (C : Catalog E) (F : Frame E) (safe : Safe C F m) (v : V) :
    10000 * total C F m v ≤ 10001 * D F^m := by
  have eq : total C F m v = nonempty C F m v +
      sumN (loops C v m) (fun u => if 0 < u.1 then 0 else unit F m u) := by
    unfold total nonempty positive
    rw [sn_filter,← sn_add]
    apply sn_congr
    intro u _
    by_cases h : 0 < u.1 <;> simp [h]
  have g := safe v
  have e := empty_bound C F m v
  omega

theorem choice_bound (C : Catalog E) (F : Frame E) (safe : Safe C F m)
    (u : Part V) (i : Nat) :
    10000 * sumN (choices C m u i) (unit F m) ≤ 10001 * D F^m := by
  unfold choices
  split
  · exact Nat.le_trans (safe _) (Nat.le_mul_of_pos_left _ (by decide))
  · exact total_bound C F safe _

theorem deco_bound (C : Catalog E) (F : Frame E) (safe : Safe C F m)
    (u : Part V) (i p : Nat) :
    10000^p * sumN (decos C m u i p) (prod (unit F m)) ≤ 10001^p * D F^(m*p) := by
  induction p generalizing i with
  | zero => simp [decos_zero,prod_nil]
  | succ p ih =>
    rw [deco_step, Nat.pow_succ', Nat.pow_succ', Nat.mul_succ m p,
      Nat.add_comm (m*p), Nat.pow_add]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans (Nat.mul_le_mul (choice_bound C F safe u i) (ih (i+1))) (Nat.le_of_eq (by ac_rfl)))

theorem mandatory_bound (C : Catalog E) (F : Frame E) (safe : Safe C F m) (u : Part V) :
    10000^u.1 * sumN (decos C m u 1 u.1) (prod (unit F m)) ≤
      (if u.1 = 2 then 10001 else 10001^u.1) * D F^(m*u.1) := by
  by_cases h : u.1 = 2
  · rw [if_pos h,h,deco_step,Nat.pow_two,Nat.mul_two,Nat.pow_add]
    have hp : 10000 * sumN (choices C m u 1) (unit F m) ≤ D F^m := by
      rw [choices,if_pos ⟨h,rfl⟩]
      exact safe _
    have tail := deco_bound C F safe u 2 1
    rw [Nat.pow_one,Nat.pow_one,Nat.mul_one] at tail
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans (Nat.mul_le_mul hp tail) (Nat.le_of_eq (by ac_rfl)))
  · rw [if_neg h]
    exact deco_bound C F safe u 1 u.1

theorem block_sum (C : Catalog E) (F : Frame E) (safe : Safe C F m)
    (u : Part V) (le : u.1 ≤ n) :
    sumN (decos C m u 1 u.1) (block F m n u) ≤ D F^(m*n)*weight F n u := by
  let a := U^u.1 * pay F u
  let b := (base F * D F^m)^(n-u.1)
  let l := sumN (decos C m u 1 u.1) (prod (unit F m))
  let r := if u.1 = 2 then 10001 else 10001^u.1
  calc
    _ = a * (10000^u.1*l) * b := by
      unfold a l b block
      rw [sn_mul,mul_sn,Nat.mul_assoc (U^u.1 * pay F u)]
    _ ≤ a * (r * D F^(m*u.1)) * b :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left a (mandatory_bound C F safe u))
    _ = _ := by
      unfold a r b weight
      rw [Nat.mul_pow, ← Nat.pow_mul, show m*n=m*u.1+m*(n-u.1) by
        rw [← Nat.mul_add,Nat.add_sub_of_le le], Nat.pow_add]
      ac_rfl

theorem pair_sum (F : Frame E) (v : V) {n : Nat} (hn : 2 ≤ n) :
    1000000 * sumN ((F.nbr v).map (pair v)) (weight F n) ≤ 76*base F^n := by
  have e : sumN ((F.nbr v).map (pair v)) (weight F n) =
      U^2 * sumN (F.nbr v) (fun a => F.w v * F.w a) * 10001 * base F^(n-2) := by
    rw [← mul_sn,← sn_mul,← sn_mul]
    simp [sumN,List.map_map,Function.comp_def,pair,weight,pay,Survival.paid,wt_two]
  have cap : 1000000 * U^2 * 10001 * 3 ≤ 4*76*(10000*999510)^2 := by decide
  rw [e]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  calc
    _ = 1000000*U^2*10001 * (4*sumN (F.nbr v) (fun a => F.w v*F.w a)) *
        base F^(n-2) := by ac_rfl
    _ ≤ 1000000*U^2*10001 * (3*F.D^2) * base F^(n-2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pair_mass F v))
    _ = (1000000 * U^2 * 10001 * 3)*F.D^2*base F^(n-2) := by ac_rfl
    _ ≤ (4*76*(10000*999510)^2)*F.D^2*base F^(n-2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cap)
    _ = 4*(76*base F^n) := by
      rw [Nat.mul_assoc (4*76),← Nat.mul_pow, Nat.mul_assoc 10000 999510]
      change 4*76*base F^2*base F^(n-2) = _
      rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le hn,Nat.mul_assoc]

private theorem flatten_sum {X Y : Type} (xs : List X) (f : X → List Y) (g : Y → Nat) :
    sumN (xs.flatMap f) g = sumN xs (fun x => sumN (f x) g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,sn_append,ih,sn_cons]

theorem simple_mass (C : Catalog E) (F : Frame E) (v : V) (n p : Nat) (hp : 0 < p) :
    sumN (simple C v p) (weight F n) =
      U^p * 10001^p * base F^(n-p) * Escape.loops C F p v := by
  let test (x : Nat → V) := decide (3 ≤ p ∧ ∀ i j, i < j → j < p → x i ≠ x j)
  have h : sumN (simple C v p) (weight F n) =
      sumN ((C.words v p).filter test) (fun x => weight F n (appendAt p x)) := by
    simp only [simple, test, sumN, List.map_map, Function.comp_def]
  rw [h,sn_filter,Escape.loops,← Nat.mul_assoc,← mul_sn]
  apply sn_congr
  intro x hx
  have first : x 0 = v := ((C.mem _ _ _).mp hx).1.2.2.1
  unfold test
  simp only [decide_eq_true_eq]
  split
  · rename_i h
    have ne : p ≠ 2 := by omega
    simp only [weight,appendAt,pay,Survival.paid,if_neg ne,if_neg (Nat.ne_of_gt hp),first]
    ac_rfl
  · rw [Nat.mul_zero]

private theorem scale {A B L M r D : Nat} (i : Nat)
    (hb : 0 < B) (cap : 1000000*A ≤ 999400*B)
    (h : M*B^i*L ≤ 2*(r*A^i)*D^(i+1)) :
    10*M*(U^(i+1)*10001^(i+1)*L) ≤
      21*(10000*(999510*D))^(i+1)*r := by
  have a : U*10001*A ≤ 10000*999510*B := by
    have t := Nat.mul_le_mul_left 10001 cap
    rw [U, Nat.mul_assoc, Nat.mul_left_comm 1000000]
    omega
  have small := Nat.pow_le_pow_left a i
  have c : 10*U*10001*2 ≤ 21*(10000*999510) := by decide
  have g := Nat.mul_le_mul c small
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hb : 0 < B^i)
  calc
    _ = (10*U^(i+1)*10001^(i+1))*(M*B^i*L) := by ac_rfl
    _ ≤ (10*U^(i+1)*10001^(i+1))*(2*(r*A^i)*D^(i+1)) :=
      Nat.mul_le_mul_left _ h
    _ ≤ _ := by
      have e := Nat.mul_le_mul_right (D^(i+1)*r) g
      simp only [Nat.mul_pow, Nat.pow_succ, Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at e ⊢
      exact e

theorem simple_term (F : Frame E) (xs : List V) (all : ∀ v, v ∈ xs) (v : V)
    {A B M r i : Nat} (hb : 0 < B) (cap : 1000000*A ≤ 999400*B)
    (hi : i < xs.length)
    (h : (Path.simpleRadius F xs all (i+1)).upper (M*B^i) (r*A^i)) :
    10*M*sumN (simple (catalog E xs all) v (i+1)) (weight F xs.length)
      ≤ 21*base F^xs.length*r := by
  have b := scale i hb cap (Escape.local_bound F all (Nat.succ_pos i) h v)
  rw [simple_mass _ _ _ _ _ (Nat.succ_pos i)]
  have e := Nat.mul_le_mul_right (base F^(xs.length-(i+1))) b
  change _ ≤ 21*base F^xs.length*r
  rw [show base F^xs.length=base F^(i+1)*base F^(xs.length-(i+1)) by
    rw [← Nat.pow_add,Nat.add_sub_of_le hi]]
  simpa only [base,D,Nat.succ_eq_add_one,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using e

theorem simple_sum (F : Frame E) (xs : List V) (all : ∀ v, v ∈ xs) (v : V)
    {A B M : Nat} {w : Nat → Nat} (ha : 0 < A) (hb : 0 < B) (hm : 0 < M)
    (cap : 1000000*A ≤ 999400*B)
    (bound : ∀ i, i < xs.length →
      (Path.simpleRadius F xs all (i+1)).upper (M*B^i) (w i*A^i))
    (budget : 100000 * sumN (List.range xs.length) w ≤ M) :
    1000000 * sumN ((List.range xs.length).flatMap
      (fun i => simple (catalog E xs all) v (i+1))) (weight F xs.length)
      ≤ 21*base F^xs.length := by
  have _ := ha
  have b := sn_le (xs := List.range xs.length) (fun i hi =>
    simple_term F xs all v hb cap (List.mem_range.mp hi) (bound i (List.mem_range.mp hi)))
  rw [mul_sn,mul_sn] at b
  rw [flatten_sum]
  apply Nat.le_of_mul_le_mul_right _ hm
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ budget)
  rw [Nat.mul_left_comm (21*base F^xs.length)]
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ b)
  rw [show 1000000=100000*10 by decide]
  exact Nat.le_of_eq (by ac_rfl)

theorem paid_of_safe (C : Catalog E) (F : Frame E) (safe : Safe C F m)
    (v : V) (hp : 0 < p) (hm : p ≤ m) :
    1000000^p * sumN (C.words v p) (fun x => Survival.paid F x p) ≤ (999510*F.D)^p := by
  have pay_le : sumN (C.words v p) (fun x => unit F m (appendAt p x)) ≤ nonempty C F m v := by
    have h := charge (C.nd v p) (positive C v m) (fun _ => [()])
      (fun x => unit F m (appendAt p x)) (fun u _ => unit F m u)
      (appendAt p) (fun _ => ()) (by
        intro x hx _
        refine ⟨List.mem_filter.mpr ⟨?_,decide_eq_true hp⟩,by simp,Nat.le_refl _⟩
        exact List.mem_flatMap.mpr ⟨p,List.mem_range.mpr (by omega),
          List.mem_map.mpr ⟨x,hx,rfl⟩⟩)
      (fun _ _ _ _ he _ => (Prod.mk.inj he).2)
    simpa only [sn_cons,sn_nil,Nat.add_zero] using h
  have pos : 0 < D F := Nat.mul_pos (by decide) F.pos
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := m-p) pos)
  change U^p * _ * D F^(m-p) ≤ D F^p * D F^(m-p)
  rw [← Nat.pow_add,Nat.add_sub_of_le hm,← mul_sn,← sn_mul]
  exact Nat.le_trans pay_le (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 10000))
    (safe v))

theorem no_safe_end (C : Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (hn : 0 < xs.length) (minimum : ∀ v, 2 ≤ degree F v)
    (small : 1000 * sumN xs (fun v => 3 - degree F v) ≤ xs.length)
    (safe : Safe C F (2*witnessTime xs.length F.D 1)) : False := by
  apply no_finite_bound C F nd all hn minimum small 1
  intro v j hj
  rw [Nat.one_mul]
  exact paid_of_safe C F safe v (by omega) (by omega)

theorem no_safe (C : Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (hn : 0 < xs.length) (minimum : ∀ v, 2 ≤ degree F v)
    (small : 1000 * sumN xs (fun v => 3 - degree F v) ≤ xs.length)
    (safe : ∀ m, Safe C F m) : False :=
  no_safe_end C F nd all hn minimum small (safe _)

theorem skeleton_sum (F : Frame E) (all : ∀ v, v ∈ xs) (hn : 2 ≤ xs.length)
    {A B M : Nat} {w : Nat → Nat} (ha : 0 < A) (hb : 0 < B) (hm : 0 < M)
    (cap : 1000000*A ≤ 999400*B)
    (bound : ∀ i, i < xs.length →
      (Path.simpleRadius F xs all (i+1)).upper (M*B^i) (w i*A^i))
    (budget : 100000 * sumN (List.range xs.length) w ≤ M) (v : V) :
    10000 * sumN (skeletons (catalog E xs all) F v xs.length) (weight F xs.length)
      ≤ base F^xs.length := by
  have h := simple_sum F xs all v ha hb hm cap bound budget
  have k := pair_sum F v hn
  unfold skeletons
  rw [sn_append,Nat.mul_add]
  omega

theorem safe_step (C : Catalog E) (F : Frame E) (all : ∀ v, v ∈ xs)
    (hn : 2 ≤ xs.length)
    (bd : ∀ v, 10000 * sumN (skeletons C F v xs.length) (weight F xs.length)
      ≤ base F^xs.length) {m : Nat} (safe : Safe C F m) : Safe C F (m+1) := by
  intro v
  let n := xs.length
  have cap := skeletons_cap C F v hn
  have pay := charge_code C F v m n (positive_nd C v _) cap (codes C F xs all v m)
  have b := sn_le (xs := skeletons C F v n) (fun y hy => block_sum C F safe y (cap y hy))
  rw [mul_sn] at b
  have pd : 0 < D F := Nat.mul_pos (by decide) F.pos
  have pb : 0 < base F := Nat.mul_pos (by decide) pd
  apply Nat.le_of_mul_le_mul_left (c := (base F*D F^m)^n) _
    (Nat.pow_pos (Nat.mul_pos pb (Nat.pow_pos pd)))
  calc
    _ = 10000 * ((base F*D F^m)^n * nonempty C F (m+1) v) := by ac_rfl
    _ ≤ 10000 * (D F^(m+1) * (D F^(m*n) *
        sumN (skeletons C F v n) (weight F n))) :=
      Nat.mul_le_mul_left _ (Nat.le_trans pay (Nat.mul_le_mul_left _ b))
    _ = D F^(m+1) * (D F^(m*n) *
          (10000*sumN (skeletons C F v n) (weight F n))) := by ac_rfl
    _ ≤ D F^(m+1) * (D F^(m*n) * base F^n) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (bd v))
    _ = _ := by rw [Nat.mul_pow, ← Nat.pow_mul]; ac_rfl

theorem no_small_cycles (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (hn : 0 < xs.length) (minimum : ∀ v, 2 ≤ degree F v)
    (small : 1000 * sumN xs (fun v => 3-degree F v) ≤ xs.length)
    {A B M : Nat} {w : Nat → Nat} (ha : 0 < A) (hb : 0 < B) (hm : 0 < M)
    (cap : 1000000*A ≤ 999400*B)
    (bound : ∀ i, i < xs.length →
      (Path.simpleRadius F xs all (i+1)).upper (M*B^i) (w i*A^i))
    (budget : 100000 * sumN (List.range xs.length) w ≤ M) : False := by
  let v := xs[0]'hn
  have siz : 2 ≤ xs.length := by
    apply Nat.le_trans (minimum v)
    have q := charge (F.nd v) xs (fun _ => [()]) (fun _ => 1) (fun _ _ => 1) id
      (fun _ => ()) (fun _ _ _ => ⟨all _,by simp,Nat.le_refl _⟩)
      (fun _ _ _ _ e _ => e)
    simpa only [degree,sn_cons,sn_nil,Nat.add_zero,sn_const,Nat.mul_one,List.length_cons,List.length_nil,Nat.zero_add] using q
  apply no_safe (catalog E xs all) F nd all hn minimum small
  intro m
  induction m with
  | zero => exact safe_zero _ _
  | succ m ih =>
    exact safe_step _ F all siz (skeleton_sum F all siz ha hb hm cap bound budget) ih


end
end StageZero.SmallExit

end


/-! ## SmallRate -/
section

/-! Rates for the smaller opening window. From index three onward
the rates differ from the old ones by exactly 250 parts per million.
The old gain inequality transfers because this common decrease
increases the ratio between successive rates. -/
namespace StageZero.Small
open Low (T M den)
set_option exponentiation.threshold 70000
set_option maxHeartbeats 3000000

def num : Nat → Nat
  | 0 => 707200 * T 0
  | 1 => 986000 * T 1
  | 2 => 997000 * T 2
  | 3 => 999100 * T 3
  | i+4 => 16 * (num (i+3) + 1000000*(61+12*i))

theorem shift (i : Nat) :
    num (i+3) + 250*T (i+3) = Low.num (i+3) := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [show num (i+1+3)=16*(num (i+3)+1000000*(61+12*i)) from rfl,
        show Low.num (i+1+3)=16*(Low.num (i+3)+1000000*(61+12*i)) from rfl,
        show T (i+1+3) = 16*T (i+3) from Low.T_step (i+3) (by omega)]
    omega

private theorem rate (i : Nat) (hi : 2 ≤ i) :
    986*den i ≤ 1000*num i ∧ 1000000*num i ≤ 999400*den i := by
  match i with
  | 0 | 1 => omega
  | 2 => decide
  | i+3 =>
    have := Low.reserves i
    have := shift i
    unfold den
    omega

theorem bounds (i : Nat) (hi : 2 ≤ i) :
    0 < num i ∧ 1000000*num i ≤ 999400*den i := by
  have := Low.dpos i
  have := rate i hi
  omega

theorem lower (i : Nat) (hi : 2 ≤ i) : 986*den i ≤ 1000*num i := (rate i hi).1

theorem comparison (i : Nat) (hi : 2 ≤ i) :
    num i*den (i+1) < num (i+1)*den i := by
  match i with
  | 0 | 1 => omega
  | 2 => decide
  | i+3 =>
    rw [Low.den_step _ (by omega),
      show num (i+3+1)=16*(num (i+3)+1000000*(61+12*i)) from rfl, Nat.mul_left_comm]
    rw [← Nat.mul_assoc]
    apply Nat.mul_lt_mul_of_pos_right _ (Low.dpos _)
    omega

private theorem ratio (i : Nat) (hi : 3 ≤ i) :
    Low.num (i+1) * num i ≤ num (i+1) * Low.num i := by
  obtain ⟨j,rfl⟩ : ∃ j, i=j+3 := ⟨i-3, by omega⟩
  have smaller : num (j+3) ≤ Low.num (j+3) := by have := shift j; omega
  rw [show num (j+3+1)=16*(num (j+3)+1000000*(61+12*j)) from rfl,
      show Low.num (j+3+1)=16*(Low.num (j+3)+1000000*(61+12*j)) from rfl,
      Nat.mul_assoc, Nat.mul_assoc 16, Nat.add_mul, Nat.add_mul, Nat.mul_comm (Low.num (j+3))]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ smaller) _)

theorem gain (i : Nat) (hi : 2 ≤ i) :
    4*M (i+1)*(num i*den (i+1))^(T i) ≤ (num (i+1)*den i)^(T i) := by
  by_cases h : i=2
  · subst i
    decide +kernel
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=T i) (Low.npos i))
  rw [Nat.mul_assoc, ← Nat.mul_pow, ← Nat.mul_pow]
  have old := Nat.mul_le_mul_right ((num i)^(T i)) (Low.gain i)
  rw [Nat.mul_assoc, ← Nat.mul_pow, ← Nat.mul_pow] at old
  rw [show num i * den (i+1) * Low.num i = Low.num i * den (i+1) * num i by ac_rfl]
  apply Nat.le_trans old
  apply Nat.pow_le_pow_left
  rw [Nat.mul_right_comm, Nat.mul_right_comm (num (i+1))]
  exact Nat.mul_le_mul_right _ (ratio i (by omega))

end StageZero.Small

end


/-! ## SmallAdvance -/
section

/-! At index two we pay for a band of size 2^38 and reserve
16 billion units. The subsequent transitions use the original
budgets, with the uniformly lower rates of SmallRate. -/
namespace StageZero.Small
noncomputable section
open Path
open Low (T M den reserve chargeBound)
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 70000
variable {V : Type} {E : V → V → Prop} {xs : List V} {q : Nat}

def Ready (r : Nat → NNcut) (i : Nat) : Prop :=
  Micro.Wallet r (T i) (num i) (den i) (if i=2 then 2^38 else M i)
    (if i=2 then 16000000000 else reserve i)

private theorem pos (i : Nat) (_hi : 2 ≤ i) : 0 < (if i=2 then 2^38 else M i) := by
  split
  · decide
  · exact Low.M_pos i

theorem short {r : Nat → NNcut} {i : Nat} (hi : 2 ≤ i) (h : Ready r i) :
    Low.Short r (T i) (num i) (den i) := Micro.Wallet.short h (pos i hi)

theorem second (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (g : High E 52) (missing : ¬ Cycle E 2048)
    (lower : 2*2048 < q) (next : T 2 ≤ q) (size : 16*q*q ≤ 2^38)
    (even : q%2=0) (absent : ¬ Cycle E q) :
    Ready (simpleRadius F xs all) 2 :=
  Micro.advance F nd all (Micro.seed F nd all g missing)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Low.dpos 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide) lower next size even absent

private theorem reserve_step (i : Nat) (hi : 2 ≤ i) :
    (40*chargeBound (T (i+1))+reserve (i+1))*(if i=2 then 2^38 else M i)
      ≤ M (i+1)*(if i=2 then 16000000000 else reserve i) := by
  by_cases h : i=2
  · subst i
    decide
  rw [if_neg h,if_neg h,Low.factor_scale,Nat.mul_right_comm (Low.factor i)]
  exact Nat.mul_le_mul_right _ (Low.reserve_step i)

theorem later (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    {i : Nat} (hi : 2 ≤ i) (h : Ready (simpleRadius F xs all) i)
    (lower : 2*T i < q) (next : T (i+1) ≤ q) (size : 16*q*q ≤ M (i+1))
    (even : q%2=0) (absent : ¬ Cycle E q) :
    Ready (simpleRadius F xs all) (i+1) := by
  have old := Small.lower i hi
  have ha := bounds i hi
  have ne : i+1 ≠ 2 := by omega
  unfold Ready
  rw [if_neg ne,if_neg ne]
  exact Micro.advance F nd all h (pos i hi) (Low.M_pos (i+1)) ha.1 (Low.dpos i) (by omega)
    (bounds (i+1) (by omega)).1 (Low.dpos (i+1)) (Low.size_step i)
    (Nat.le_of_lt (comparison i hi)) (reserve_step i hi) (by omega)
    (Small.lower (i+1) (by omega)) (gain i hi) (Low.T_pos i) (Low.T_even i)
    lower next size even absent

end
end StageZero.Small

end


/-! ## Growth -/
section

namespace StageZero
open Finite Prune
set_option exponentiation.threshold 70000
set_option maxHeartbeats 3000000
variable {V : Type} {T r e k : Nat}

/-- Add ten to the girth cutoff and two to the exponent. -/
theorem grow (w : Plan T r (2^(2*e+2)))
    (step : 2^4*1000000^10 ≤ 2^5*r^10) :
    Plan (T+5) r (2^(2*(e+2)+2)) := by
  refine ⟨by omega,w.pos,w.tilt,w.top,Nat.pow_pos (by decide),?_⟩
  rw [show 2*(e+2)+2=2*e+2+4 by omega,
      show 2*(T+5+1)=2*(T+1)+10 by omega,
      Nat.pow_add, Nat.pow_add 1000000, Nat.pow_add 2 T,Nat.pow_add r]
  calc
    _ = 4*2^(2*e+2)*32*1000000^(2*(T+1)) * (2^4*1000000^10) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul w.cap step
    _ = _ := by ac_rfl

theorem grow_iter (w : Plan T r (2^(2*e+2))) (step : 2^4*1000000^10 ≤ 2^5*r^10) (j : Nat) :
    Plan (T+5*j) r (2^(2*(e+2*j)+2)) := by
  induction j with
  | zero => exact w
  | succ j ih =>
    rw [Nat.mul_succ, Nat.mul_succ,← Nat.add_assoc T,← Nat.add_assoc e]
    exact grow ih step

theorem plan_series : Plan 64 937000 (2^(2*21+2)) :=
  ⟨by decide,by decide,by decide,by decide,Nat.pow_pos (by decide),by decide +kernel⟩

theorem series (j : Nat) (E : V → V → Prop) (xs : List V) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (cost : 1000*deficit E xs ≤ xs.length) (g : High E (128+10*j))
    (hk : 2*(128+10*j) < k) (upper : k ≤ 2^(21+2*j)) (even : k%2=0)
    (order : (LogOrder.log xs.length).upper 16 (k-1)) : Cycle E k := by
  rw [show 128+10*j=2*(64+5*j) by omega] at g hk
  have w := grow_iter (e := 21) plan_series (by decide +kernel) j
  exact window_deficit (e := 21+2*j) w (C := 16) (by decide)
    E xs nd all hn (fun {_ _} => sym) ir cost g hk upper even order

theorem dyadic_base (j : Nat) : 2*(65536+10*j) < 2^(54+2*j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.mul_succ 2 j,← Nat.add_assoc, Nat.pow_add 2 (54+2*j)]
    omega

/-- The order restriction is explicit, even for j = 0. -/
theorem consecutive (j : Nat) (E : V → V → Prop) (xs : List V) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (cost : 1000*deficit E xs ≤ xs.length) (g : High E (65536+10*j))
    (order : (LogOrder.log xs.length).upper 15866 (2^(54+2*j)-1)) :
    ∀ i : Nat, i < 16301 → Cycle E (2^(54+2*j+i)) := by
  intro i hi
  have w := grow_iter (e := 16354) plan_long (by decide +kernel) j
  have lo : 2^(54+2*j) ≤ 2^(54+2*j+i) := Nat.pow_le_pow_right (by decide) (by omega)
  have high : 2^(54+2*j+i) ≤ 2^(16354+2*j) := Nat.pow_le_pow_right (by decide) (by omega)
  have ev : 2^(54+2*j+i)%2 = 0 := by
    rw [show 54+2*j+i=53+2*j+i+1 by omega,Nat.pow_succ]
    omega
  have test : (LogOrder.log xs.length).upper 15866 (2^(54+2*j+i)-1) :=
    fun D L m hd hl a => Nat.le_trans (order D L m hd hl a)
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right lo _))
  have lower := Nat.lt_of_lt_of_le (dyadic_base j) lo
  rw [show 65536+10*j = 2*(32768+5*j) by omega] at g lower
  exact window_deficit (e := 16354+2*j) w (C := 15866) (by decide)
    E xs nd all hn (fun {_ _} => sym) ir cost g lower high ev test

theorem no_deficit (E : V → V → Prop) (xs : List V)
    (minimum : ∀ v, 3 ≤ localDegree E xs v) : 1000*deficit E xs ≤ xs.length := by
  have z : deficit E xs = 0 := by
    refine Eq.trans ?_ (sn_zero xs)
    apply sn_congr
    intro v _
    exact Nat.sub_eq_zero_of_le (minimum v)
  rw [z,Nat.mul_zero]
  exact Nat.zero_le _

theorem consecutive_three (j : Nat) (E : V → V → Prop) (xs : List V) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ localDegree E xs v) (g : High E (65536+10*j))
    (order : (LogOrder.log xs.length).upper 1902 (2^(54+2*j)-1)) :
    ∀ i : Nat, i < 16301 → Cycle E (2^(54+2*j+i)) := by
  intro i hi
  have w := grow_iter (e := 16354) plan_long (by decide +kernel) j
  have lo : 2^(54+2*j) ≤ 2^(54+2*j+i) := Nat.pow_le_pow_right (by decide) (by omega)
  have high : 2^(54+2*j+i) ≤ 2^(16354+2*j) := Nat.pow_le_pow_right (by decide) (by omega)
  have ev : 2^(54+2*j+i)%2 = 0 := by
    rw [show 54+2*j+i=53+2*j+i+1 by omega,Nat.pow_succ]
    omega
  have test : (LogOrder.log xs.length).upper 1902 (2^(54+2*j+i)-1) :=
    fun D L m hd hl a => Nat.le_trans (order D L m hd hl a)
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right lo _))
  have lower := Nat.lt_of_lt_of_le (dyadic_base j) lo
  rw [show 65536+10*j = 2*(32768+5*j) by omega] at g lower
  exact window (e := 16354+2*j) w (C := 1902) (by decide)
    E xs nd all hn (fun {_ _} => sym) ir minimum g lower high ev test


end StageZero

end


/-! ## Statement -/
section

/-!
An independent statement using Boolean adjacency matrices, cyclic indexing,
injective maps and list filter lengths. No frame or normalizing data appear.
-/
namespace StageZero.MatrixGraph
set_option exponentiation.threshold 70000
variable {n k : Nat} (A : Fin n → Fin n → Bool)

def next (i : Fin k) : Fin k := ⟨(i.val+1)%k,Nat.mod_lt _ (by have := i.isLt; omega)⟩

def Polygon (d : Nat) : Prop :=
  ∃ f : Fin d → Fin n, (∀ a b, f a = f b → a=b) ∧ ∀ i, A (f i) (f (next i)) = true

theorem wrap (i : Fin k) (h : i.val+1=k) : (next i).val = 0 := by
  change (i.val+1)%k=0
  rw [h,Nat.mod_self]

theorem polygon_iff (hk : 3 ≤ k) :
    Polygon A k ↔ Cycle (fun i j => A i j = true) k := by
  constructor
  · rintro ⟨f,hf,he⟩
    let x (i : Nat) := f ⟨i%k,Nat.mod_lt _ (by omega)⟩
    refine ⟨hk,x,?_,?_,?_⟩
    · intro i hi
      have b := he ⟨i,hi⟩
      simpa only [x,next,Nat.mod_eq_of_lt hi] using b
    · simp only [x,Nat.mod_self,Nat.zero_mod]
    · intro i j hij hj heq
      have u := congrArg Fin.val (hf _ _ heq)
      change i%k=j%k at u
      rw [Nat.mod_eq_of_lt (by omega : i < k),Nat.mod_eq_of_lt hj] at u
      omega

  · rintro ⟨_,x,w,hx,d⟩
    refine ⟨fun i => x i.val,?_,?_⟩
    · intro a b eq
      apply Fin.ext
      rcases Nat.lt_trichotomy a.val b.val with lt|same|gt
      · exact False.elim (d _ _ lt b.isLt eq)
      · exact same
      · exact False.elim (d _ _ gt a.isLt eq.symm)
    · intro i
      have b : A (x i.val) (x (i.val+1)) = true := w i.val i.isLt
      change A (x i.val) (x (next i).val) = true
      by_cases h : i.val+1=k
      · rw [h] at b
        rwa [wrap i h,hx]
      change A (x i.val) (x ((i.val+1)%k)) = true
      rwa [Nat.mod_eq_of_lt (by omega)]

theorem nodup (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj h e
  rw [List.getElem_finRange,List.getElem_finRange] at e
  exact Nat.ne_of_lt h (congrArg Fin.val e)

theorem cover (v : Fin n) : v ∈ List.finRange n := by
  apply List.mem_iff_getElem.mpr
  refine ⟨v.val,by rw [List.length_finRange]; exact v.isLt,?_⟩
  rw [List.getElem_finRange]
  rfl

theorem count (xs : List (Fin n)) (v : Fin n) :
    Prune.localDegree (fun i j => A i j = true) xs v = (xs.filter (A v)).length := by
  classical
  change sumN xs (fun j => @ite Nat (A v j = true) (Classical.propDecidable _) 1 0) = _
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    rw [sn_cons,ih]
    cases h : A v j <;> simp [h,Nat.add_comm]

/-- Two statements packaged with an explicit "or" at the order hypothesis.
In both cases the size n is read from the adjacency matrix. -/
theorem verify (hn : 0 < n) (sym : ∀ u v, A u v = A v u)
    (ir : ∀ v, A v v = false) (g : ∀ d, 3 ≤ d → d ≤ 65536 → ¬ Polygon A d)
    (hk : 131072 < k) (upper : k ≤ 2^16333) (even : k%2=0)
    (hyp :
      ((∀ v, 3 ≤ ((List.finRange n).filter (A v)).length) ∧
        LogOrder.LogLE n 1905 (k-1)) ∨
      (1000*((List.finRange n).map (fun v =>
          3 - ((List.finRange n).filter (A v)).length)).sum ≤ n ∧
        LogOrder.LogLE n 16100 (k-1))) : Polygon A k := by
  let E (i j : Fin n) := A i j = true
  let xs := List.finRange n
  have len : xs.length = n := List.length_finRange
  have irr (v) : ¬ E v v := by simp [E,ir]
  have s {u v} (h : E u v) : E v u := (sym v u).trans h
  have high : High E 65536 := fun d hd c => g d c.1 hd ((polygon_iff A c.1).mpr c)
  apply (polygon_iff A (by omega : 3 ≤ k)).mpr
  rcases hyp with ⟨m,h⟩|⟨b,h⟩
  · apply finite_window E xs (nodup n) cover (by omega) (fun {_ _} => s) irr _ high hk upper even
    · rw [len]; exact h
    · intro v; unfold E; rw [count A]; exact m v

  · apply deficit_window E xs (nodup n) cover (by omega) (fun {_ _} => s) irr _ high hk upper even
    · rw [len]; exact h
    · unfold Prune.deficit sumN E
      simp only [count A, len]
      exact b

end StageZero.MatrixGraph

end


/-! ## LowWindow -/
section

namespace StageZero.Low
variable {V : Type} {E : V → V → Prop} {xs : List V}
set_option maxHeartbeats 1800000

/-- One entire band is realized. The bound T i < n follows from the
failure of the small-radius estimate, it is never an input. -/
theorem window (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v) (g : High E 64) :
    ∃ i, T i < xs.length ∧
      ∀ q, 2*T i < q → T (i+1) ≤ q → 16*q*q ≤ M (i+1) → q%2=0 → Cycle E q := by
  let F := Frame.ofList (E := E) xs all (fun {_ _} => sym) ir
  have deg : ∀ v, 3 ≤ (F.nbr v).length := by
    intro v
    change 3 ≤ degree F v
    rw [Prune.degree_eq F nd all v]
    exact minimum v
  have miss : ∃ i, (∀ j, j < i → AtStage (Path.simpleRadius F xs all) j) ∧
      ¬ AtStage (Path.simpleRadius F xs all) i := by
    apply Classical.byContradiction
    intro h
    have done (i : Nat) : AtStage (Path.simpleRadius F xs all) i := by
      induction i using Nat.strongRecOn with
      | ind i ih => exact Classical.byContradiction fun fail => h ⟨i,ih,fail⟩
    have enough : xs.length ≤ T (xs.length+2) := by
      change xs.length ≤ 2^(14+4*xs.length)
      exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
        (Nat.pow_le_pow_right (by decide) (by omega))
    exact finish F nd all g hn deg enough (fun j _ => done j)
  obtain ⟨i,done,fail⟩ := miss
  refine ⟨i,Nat.lt_of_not_ge (fun h => finish F nd all g hn deg h done),?_⟩
  intro q lo hi slots even
  exact Classical.byContradiction fun absent =>
    fail (stage F nd all g lo hi slots even absent done)

theorem target (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v) (g : High E 64) :
    ∃ i, T i < xs.length ∧ Cycle E (k i) := by
  obtain ⟨i,h,w⟩ := window E xs nd all hn (fun {_ _} => sym) ir minimum g
  exact ⟨i,h,w (k i) (k_gt i) (k_next i) (slots i) (k_even i)⟩

theorem power (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v) (g : High E 64) :
    ∃ e, 12 ≤ e ∧ Cycle E (2^e) := by
  obtain ⟨i,_,c⟩ := target E xs nd all hn (fun {_ _} => sym) ir minimum g
  obtain ⟨e,h,eq⟩ := k_power i
  exact ⟨e,h,eq ▸ c⟩

def Range (E : V → V → Prop) (l r : Nat) :=
  ∀ q, l ≤ q → q ≤ r → q%2=0 → Cycle E q

theorem explicit_windows (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v) (g : High E 64) :
    Range E 2500 4096 ∨ Range E (2^14) (2^17) ∨
    ∃ j, Range E (2^(18+4*j)) (2^(21+6*j)) := by
  obtain ⟨i,_,w⟩ := window E xs nd all hn (fun {_ _} => sym) ir minimum g
  match i with
  | 0 =>
    left; intro q lo hi even
    apply w q (Nat.lt_of_lt_of_le (by decide) lo) lo _ even
    exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) hi) (by decide)
  | 1 =>
    right; left; intro q lo hi even
    apply w q (Nat.lt_of_lt_of_le (by decide) lo) lo _ even
    exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) hi) (by decide)
  | j+2 =>
    right; right; refine ⟨j,?_⟩
    intro q lo hi even
    apply w q (Nat.lt_of_lt_of_le (k_gt (j+2)) lo) (Nat.le_trans (k_next (j+2)) lo) _ even
    refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) hi) ?_
    change 2^4*2^(21+6*j)*2^(21+6*j) ≤ 2^(46+12*j)
    rw [← Nat.pow_add,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end StageZero.Low

end


/-! ## SmallWindow -/
section

namespace StageZero.Small
open Low (T Range k_gt k_next dpos)
variable {V : Type} {E : V → V → Prop} {xs : List V}
set_option maxHeartbeats 2400000

theorem core (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (minimum : ∀ v, 2 ≤ degree F v) (cost : 1000*sumN xs (fun v => 3 - degree F v) ≤ xs.length)
    (g : High E 52) :
    Cycle E 2048 ∨ Range E (2^14) (2^17) ∨
    ∃ j, Range E (2^(18+4*j)) (2^(21+6*j)) := by
  apply Classical.byContradiction
  intro no
  have base : Ready (Path.simpleRadius F xs all) 2 := by
    apply Classical.byContradiction
    intro fail
    apply no
    right; left
    intro q lo hi even
    apply Classical.byContradiction
    intro absent
    apply fail
    apply second F nd all g (fun c => no (Or.inl c)) (Nat.lt_of_lt_of_le (by decide) lo) lo _ even absent
    exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) hi) (by decide)
  have done (j : Nat) : Ready (Path.simpleRadius F xs all) (j+2) := by
    induction j with
    | zero => exact base
    | succ j ih =>
      apply Classical.byContradiction
      intro fail
      apply no
      right; right; refine ⟨j,?_⟩
      intro q lo hi even
      apply Classical.byContradiction
      intro absent
      apply fail
      apply later F nd all (by omega) ih (Nat.lt_of_lt_of_le (k_gt (j+2)) lo)
        (Nat.le_trans (k_next (j+2)) lo) _ even absent
      refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) hi) ?_
      change 2^4*2^(21+6*j)*2^(21+6*j) ≤ 2^(46+12*j)
      rw [← Nat.pow_add,← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  have enough : xs.length ≤ T (xs.length+2) := by
    change xs.length ≤ 2^(14+4*xs.length)
    exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨hp,hr⟩ := bounds (xs.length+2) (by omega)
  obtain ⟨M,w,p,b,s⟩ := terminal_cost hp (dpos _) hr enough
    (Micro.first F nd all g (fun h => no (Or.inl h))) (short (by omega) (done xs.length))
  exact SmallExit.no_small_cycles F nd all hn minimum cost (by decide) (by decide) p
    (by decide : 1000000*999400 ≤ 999400*1000000) b s

theorem explicit_windows (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (cost : 1000*Prune.deficit E xs ≤ xs.length) (g : High E 52) :
    Cycle E 2048 ∨ Range E (2^14) (2^17) ∨
    ∃ j, Range E (2^(18+4*j)) (2^(21+6*j)) := by
  let F := Frame.ofList (E := E) xs all (fun {_ _} => sym) ir
  have he : sumN xs (fun v => 3-degree F v) = Prune.deficit E xs := by
    apply sn_congr
    intro x _
    rw [Prune.degree_eq F nd all x]
  obtain ⟨W,G,B,ys,d,f,p,_,_,m,t,y,lift⟩ := Prune.prune_at F xs nd all hn g
    (c := 1000) (by decide) (by rw [he]; exact cost)
  rcases core B d f p m t y with c | w | ⟨j,w⟩
  · exact Or.inl (lift _ c)
  · exact Or.inr (Or.inl (fun k a b e => lift k (w k a b e)))
  · exact Or.inr (Or.inr ⟨j,fun k a b e => lift k (w k a b e)⟩)

theorem power (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (cost : 1000*Prune.deficit E xs ≤ xs.length) (g : High E 52) :
    ∃ e, 11 ≤ e ∧ Cycle E (2^e) := by
  rcases explicit_windows E xs nd all hn (fun {_ _} => sym) ir cost g with h|h|⟨j,h⟩
  · exact ⟨11,by decide,h⟩
  · exact ⟨14,by decide,h _ (Nat.le_refl _) (by decide) (by decide)⟩
  · refine ⟨18+4*j,by omega,h _ (Nat.le_refl _) (Nat.pow_le_pow_right (by decide) (by omega)) ?_⟩
    rw [show 18+4*j=17+4*j+1 by omega,Nat.pow_succ',Nat.mul_mod_right]

end StageZero.Small

end


/-! ## ScaleRatesBase -/
section

namespace StageZero.Scale
def T (h i : Nat) := h*2^(11+15*i)
def growth : Nat → Nat
  | 0 => 1
  | i+1 => 2^(1+14*i)
def H (h i : Nat) := 511*h*growth i - 3
def M (h i : Nat) := 2^(2*H h i+4)
def den (i : Nat) := 1000000*2^i
def num : Nat → Nat
  | 0 => 707107
  | i+1 => 999480*2^(i+1)-160
end StageZero.Scale

end


/-! ## ScaleRates -/
section

/-!
Rational rates for arbitrary positive multiples h of the initial cutoff
2048. The first comparison at h = 1 is a closed kernel calculation.
Beyond the first comparison each group of 25000*2^i transitions suffices
to double the relative contribution. No root or logarithm is needed.
-/
namespace StageZero.Scale
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 70000

theorem dpos (i : Nat) : 0 < den i := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

theorem tpos (h i : Nat) (hh : 0 < h) : 0 < T h i := Nat.mul_pos hh (Nat.pow_pos (by decide))

theorem T_even (h i : Nat) : T h i % 2 = 0 := by
  rw [T,show 11+15*i=10+15*i+1 by omega,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_mod_left]

theorem T_step (h i : Nat) : T h (i+1) = 32768*T h i := by
  rw [T,T,show 11+15*(i+1)=15+(11+15*i) by omega,Nat.pow_add,Nat.mul_left_comm]

theorem M_pos (h i : Nat) : 0 < M h i := Nat.pow_pos (by decide)

theorem bounds (i : Nat) :
    0 < num i ∧ 1000000*num i ≤ 999491*den i ∧ num i ≤ den i ∧
    (0 < i → 986000*den i ≤ 1000000*num i) := by
  cases i with
  | zero => decide
  | succ i =>
    have p : 0 < 2^(i+1) := Nat.pow_pos (by decide)
    rw [num,den]
    omega

theorem den_step (i : Nat) : den (i+1) = 2*den i := by
  rw [den,den,Nat.pow_succ',Nat.mul_left_comm]

theorem num_step (i : Nat) : num (i+1+1) = 2*num (i+1) + 160 := by
  have p : 0 < 2^(i+1) := Nat.pow_pos (by decide)
  rw [num,num,Nat.pow_succ']
  omega

theorem comparison (i : Nat) : num i*den (i+1) < num (i+1)*den i := by
  cases i with
  | zero => decide
  | succ i =>
    rw [den_step (i+1),num_step i,Nat.mul_left_comm,← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (dpos _)

theorem growth_pos (i : Nat) : 0 < growth i := by
  cases i with
  | zero => decide
  | succ i => exact Nat.pow_pos (by decide)

theorem budget_power (h i : Nat) (hh : 0 < h) : 4*M h i = 2^(1022*h*growth i) := by
  have e := Nat.mul_pos hh (growth_pos i)
  rw [M,H,show 4=2^2 by decide,← Nat.pow_add,Nat.mul_assoc 511,Nat.mul_assoc 1022]
  exact congrArg (fun n => 2^n) (by omega)

theorem first : 2^1022*(num 0*den 1)^2048 ≤ (num 1*den 0)^2048 := by decide +kernel

theorem fit (h i : Nat) :
    (25000*2^i)*(1022*h*growth (i+1)) ≤ T h (i+1) := by
  rw [growth,T]
  calc
    _ = (25000*1022*2) * (h*(2^i*2^(14*i))) := by rw [Nat.pow_add 2 1, Nat.pow_one]; ac_rfl
    _ ≤ 2^26 * (h*(2^i*2^(14*i))) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by
      rw [Nat.mul_left_comm,← Nat.pow_add,← Nat.pow_add,show 26+(i+14*i)=11+15*(i+1) by omega]

theorem group (i : Nat) : 2*num (i+1) ≤ (25000*2^i)*160 := by
  have e := (bounds (i+1)).2.2.1
  rw [den,Nat.pow_succ'] at e
  rw [Nat.mul_comm _ 160]
  omega

theorem scaleBernoulli (p q m : Nat) : p^m * (p+m*q) ≤ p*(p+q)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : p * (p+m.succ*q) ≤ (p+m*q)*(p+q) := by
      rw [Nat.succ_mul,Nat.mul_add p,Nat.mul_add p,Nat.mul_add _ p,
        Nat.add_mul, Nat.add_mul p, Nat.mul_comm (m*q) p]
      omega
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ h)
    rw [← Nat.mul_assoc, ← Nat.mul_assoc p]
    exact Nat.mul_le_mul_right _ ih

theorem scaleDouble {p q m : Nat} (hp : 0 < p) (h : p ≤ m*q) :
    2*p^m ≤ (p+q)^m := by
  apply Nat.le_of_mul_le_mul_left _ hp
  apply Nat.le_trans _ (scaleBernoulli _ _ m)
  rw [Nat.mul_comm _ (2*p^m),Nat.mul_comm 2, Nat.mul_assoc,Nat.two_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left h _)

theorem scaleGrowth {p q m t n : Nat} (hp : 0 < p) (h : p ≤ m*q) (fit : m*n ≤ t) :
    2^n*p^t ≤ (p+q)^t := by
  have l := Nat.pow_le_pow_left (scaleDouble hp h) n
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at l
  have r := Nat.pow_le_pow_left (Nat.le_add_right p q) (t-m*n)
  have z := Nat.mul_le_mul l r
  rwa [Nat.mul_assoc,← Nat.pow_add,← Nat.pow_add, Nat.add_sub_of_le fit] at z


theorem gain (h i : Nat) (hh : 0 < h) :
    4*M h i*(num i*den (i+1))^(T h i) ≤ (num (i+1)*den i)^(T h i) := by
  rw [budget_power h i hh]
  cases i with
  | zero =>
    have a := Nat.pow_le_pow_left first h
    rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm 2048] at a
    rw [growth,Nat.mul_one]
    exact a
  | succ i =>
    have a := scaleGrowth (Nat.mul_pos (by decide) (bounds (i+1)).1) (group i) (fit h i)
    rw [den_step (i+1),num_step i,Nat.mul_left_comm (num (i+1)),← Nat.mul_assoc 2 (num (i+1)),
      Nat.mul_pow (2*num (i+1)),Nat.mul_pow (_ + _),← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ a




















end StageZero.Scale

end


/-! ## LogGain -/
section

/-! The Small schedule leaves forty parts per million available for
the final jump. Every full block of 25000 steps pays for one doubling. -/
namespace StageZero.Last

theorem sharpen (i : Nat) :
    Small.num (i+3)+1000000*(68+13*i) ≤ 999360*Low.T (i+3) := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [show Small.num (i+1+3)=16*(Small.num (i+3)+1000000*(61+12*i)) from rfl,
        show Low.T (i+1+3)=16*Low.T (i+3) from Low.T_step (i+3) (by omega)]
    omega

theorem step (i : Nat) :
    Small.num (i+3)*1000000 ≤ 999400*Low.den (i+3) := by
  have := sharpen i
  unfold Low.den
  omega

theorem gain (i b : Nat) (big : 25000*(3*b+10) ≤ Low.T (i+3)) :
    4*2^(3*b+8)*(Small.num (i+3)*1000000)^(Low.T (i+3)) ≤
      (999400*Low.den (i+3))^(Low.T (i+3)) := by
  have r := sharpen i
  have hp : 0 < Small.num (i+3)*1000000 := by
    cases i with
    | zero => decide
    | succ j =>
      rw [show Small.num (j+1+3)=16*(Small.num (j+3)+1000000*(61+12*j)) from rfl]
      omega
  have h : Small.num (i+3)*1000000 ≤ 25000*(40*Low.T (i+3)*1000000) := by omega
  have s : Small.num (i+3)*1000000+40*Low.T (i+3)*1000000 ≤
      999400*Low.den (i+3) := by
    unfold Low.den
    omega
  rw [show 4=2^2 by decide,← Nat.pow_add,show 2+(3*b+8)=3*b+10 by omega]
  exact Nat.le_trans (Scale.scaleGrowth hp h big) (Nat.pow_le_pow_left s _)

end StageZero.Last

end


/-! ## LogBill -/
section

/-!
The final cutoff is free within the interval between the previous
cutoff and 2^b. The unused reserve buys a factor of 2^b, leaving
two factors of 2^b for the last quadratic charge.
-/
namespace StageZero.Last

theorem bill {i b n : Nat} (lo : Low.T (i+3) < n) (hi : n < 2^b) :
    (40*Low.chargeBound n+0)*Low.M (i+3) ≤ 2^(3*b+8)*Low.reserve (i+3) := by
  have cutoff : Low.T (i+3) = 2^(14+4*(i+1)) := rfl
  have large : 15500 ≤ n := by
    apply Nat.le_trans _ (Nat.le_of_lt lo)
    rw [cutoff]
    exact Nat.le_trans (by decide : 15500 ≤ 2^18)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have charged : 40*Low.chargeBound n+0 ≤ 2^8*(2^b*2^b) := by
    have sq : n ≤ n*n := Nat.le_mul_of_pos_right _ (by omega)
    have sq' := Nat.mul_le_mul (Nat.le_of_lt hi) (Nat.le_of_lt hi)
    rw [Low.chargeBound, Nat.mul_add n, Nat.mul_one]
    omega
  have saved : Low.M (i+3) ≤ 2^b * Low.reserve (i+3) := by
    calc
      _ ≤ Low.T (i+3)*2^(36+8*i) := by
        rw [Low.M, cutoff, ← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt lo) (Nat.le_of_lt hi))
        (Nat.le_mul_of_pos_left _ (by decide : 0 < 7))
  calc
    _ ≤ 2^8*(2^b*2^b)*(2^b*Low.reserve (i+3)) := Nat.mul_le_mul charged saved
    _ = _ := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
      rw [show 8+(b+b)+b = 3*b+8 by omega]

theorem spend (b : Nat) : 16*2^(b+1)*2^(b+1) ≤ 2^(3*b+8) := by
  change 2^4*2^(b+1)*2^(b+1) ≤ _
  rw [← Nat.pow_add, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end StageZero.Last

end


/-! ## ScaleBudgetBase -/
section

/-!
The reserve M h i belongs to the new band i. Its reciprocal pays for
the square of the next cutoff with a summable factor 2^(-(i+1)).
-/
namespace StageZero.Scale

private theorem growth_succ (i : Nat) : growth (i+1) = 2^(1+14*i) := rfl

private theorem growth_linear (i : Nat) : i+1 ≤ growth i := by
  cases i with
  | zero => decide
  | succ i =>
    rw [growth_succ]
    exact Nat.le_trans (Nat.lt_two_pow_self (n := i+1))
      (Nat.pow_le_pow_right (by decide) (by omega))

private theorem growth_monotone (i : Nat) : growth i ≤ growth (i+1) := by
  cases i with
  | zero => decide
  | succ i =>
    rw [growth_succ,growth_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem linear_room (h i : Nat) (hh : 0 < h) : 511*(h+i) ≤ H h i + 3 := by
  have u := Nat.mul_le_mul_left h (growth_linear i)
  rw [Nat.mul_succ] at u
  have v := Nat.le_mul_of_pos_left i hh
  rw [H,Nat.mul_assoc]
  omega

theorem H_large (h i : Nat) (hh : 0 < h) :
    26+15*i+(h-1) ≤ H h i := by
  have := linear_room h i hh
  omega

theorem M_step (h i : Nat) : M h i ∣ M h (i+1) := by
  have le := Nat.mul_le_mul_left (511*h) (growth_monotone i)
  rw [M,M,H,H]
  exact Nat.pow_dvd_pow _ (by omega)

theorem pay (h i : Nat) (hh : 0 < h) :
    1000000*T h (i+1)^2 * 2^(i+1) ≤ M h i := by
  have lim : T h (i+1) ≤ 2^(h+(11+15*(i+1))) := by
    rw [T,Nat.pow_add 2 h]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_two_pow_self (n := h)))
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (by decide : 1000000 ≤ 2^20) (Nat.pow_le_pow_left lim 2))) ?_
  rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add,M]
  have := linear_room h i hh
  exact Nat.pow_le_pow_right (by decide) (by omega)

end StageZero.Scale

end


/-! ## ScaleCollect -/
section

/-!
The new denominator is the product of the old denominator and M h i.
Consequently a new band has numerator L, the preceding denominator,
whereas every old numerator is multiplied by M h i. At step i we
retain a fraction 1/2^i of the total first-moment allowance.
-/
namespace StageZero.Scale
set_option maxHeartbeats 1500000
variable {h i : Nat} {r : Nat → NNcut}

def AtStage (h : Nat) (r : Nat → NNcut) (i : Nat) : Prop :=
  ∀ d, T h i ≤ d → d < T h (i+1) →
    (r (d+1)).upper (M h i*den (i+1)^d) (num (i+1)^d)

def mergeWeight (m P L : Nat) (w : Nat → Nat) (d : Nat) :=
  if d < m then P*w d else L

def spent (m : Nat) (w : Nat → Nat) := sumN (List.range m) (fun d => (d+1)*w d)

theorem spent_step {m n : Nat} (le : m ≤ n) (P L : Nat) (w : Nat → Nat) :
    spent n (mergeWeight m P L w) ≤ P * spent m w + L*n^2 := by
  let s := List.range m
  let u := (List.range (n-m)).map (fun d => m+d)
  have split : List.range n = s ++ u := by
    unfold s u
    rw [← List.range_add,Nat.add_sub_of_le le]
  unfold spent
  rw [split,sn_append]
  apply Nat.add_le_add
  · rw [← mul_sn]
    apply sn_le
    intro d hd
    rw [mergeWeight,if_pos (List.mem_range.mp hd),Nat.mul_left_comm]
    exact Nat.le_refl _
  · have bound : sumN u (fun d => (d+1)*mergeWeight m P L w d) ≤
        sumN u (fun _ => n*L) := by
      apply sn_le
      intro d hd
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
      have := List.mem_range.mp he
      rw [mergeWeight,if_neg (by omega)]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [sn_const] at bound
    have l : u.length ≤ n := by
      simp only [u,List.length_map,List.length_range]
      exact Nat.sub_le _ _
    refine Nat.le_trans bound (Nat.le_trans (Nat.mul_le_mul_right _ l) ?_)
    exact Nat.le_of_eq (by rw [Nat.pow_two]; ac_rfl)

theorem reserve_step {m n P L : Nat} {w : Nat → Nat}
    (le : m ≤ n) (cost : 1000000*spent m w * 2^i + L ≤ L*2^i)
    (room : 1000000*n^2 * 2^(i+1) ≤ P) :
    1000000*spent n (mergeWeight m P L w)*2^(i+1)+ L*P ≤ L*P*2^(i+1) := by
  calc
    _ ≤ 1000000*(P*spent m w + L*n^2)*2^(i+1)+L*P :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (spent_step le P L w))) _
    _ = 2*P*(1000000*spent m w*2^i) + L*(1000000*n^2*2^(i+1)) + L*P := by
      rw [Nat.mul_add,Nat.add_mul,Nat.pow_succ]
      ac_rfl
    _ ≤ 2*P*(1000000*spent m w*2^i) + L*P + L*P :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left L room) _) _
    _ = 2*P*(1000000*spent m w*2^i + L) := by
      rw [Nat.mul_add,Nat.add_assoc,← Nat.two_mul]; ac_rfl
    _ ≤ 2*P*(L*2^i) := Nat.mul_le_mul_left _ cost
    _ = _ := by rw [Nat.pow_succ]; ac_rfl

theorem merge_upper {L : Nat} {w : Nat → Nat}
    (comp : num i*den (i+1) < num (i+1)*den i)
    (hdi : 0 < den i) (hds : 0 < den (i+1)) (hM : 0 < M h i) (hL : 0 < L)
    (old : ∀ d, d < T h i → (r (d+1)).upper (L*den i^d) (w d*num i^d))
    (next : AtStage h r i) :
    ∀ d, d < T h (i+1) → (r (d+1)).upper (L*M h i*den (i+1)^d)
      (mergeWeight (T h i) (M h i) L w d*num (i+1)^d) := by
  intro d hd
  by_cases x : d < T h i
  · rw [mergeWeight,if_pos x]
    apply (r (d+1)).mono (Nat.mul_pos hL (Nat.pow_pos hdi))
      (Nat.mul_pos (Nat.mul_pos hL hM) (Nat.pow_pos hds)) _ (old d x)
    have a := Nat.pow_le_pow_left (Nat.le_of_lt comp) d
    rw [Nat.mul_pow,Nat.mul_pow] at a
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
      Nat.mul_le_mul_left (L*M h i*w d) a
  · rw [mergeWeight,if_neg x]
    apply (r (d+1)).mono (Nat.mul_pos hM (Nat.pow_pos hds))
      (Nat.mul_pos (Nat.mul_pos hL hM) (Nat.pow_pos hds)) _ (next d (Nat.le_of_not_lt x) hd)
    exact Nat.le_of_eq (by ac_rfl)

end StageZero.Scale

end


/-! ## ScaleBudget -/
section

/-!
Common rational upper bounds assembled from the completed bands.
The first band starts at T(h,0) = 2048 h. Girth makes the earlier
simple-cycle terms vanish. The remaining allowance at stage i is
at least the fraction 2^(-i) of the initial allowance.
-/
namespace StageZero.Scale
set_option maxHeartbeats 1500000
variable {V : Type} {E : V → V → Prop} {xs : List V}

theorem T_initial (h : Nat) : T h 0 = 2048*h := by
  rw [T,Nat.mul_comm]

theorem collect {h i : Nat} (hh : 0 < h) (r : Nat → NNcut)
    (base : ∀ d, d < 2048*h → (r (d+1)).upper 1 0)
    (done : ∀ j, j < i → AtStage h r j) :
    ∃ (L : Nat) (w : Nat → Nat), 0 < L ∧
      1000000*spent (T h i) w * 2^i + L ≤ L*2^i ∧
      ∀ d, d < T h i → (r (d+1)).upper (L*den i^d) (w d*num i^d) := by
  induction i with
  | zero =>
    refine ⟨1,fun _ => 0,by decide,?_,?_⟩
    · simp [spent]
    · intro d hd
      rw [T_initial] at hd
      exact (r (d+1)).mono (by decide)
        (Nat.mul_pos (by decide) (Nat.pow_pos (dpos 0)))
        (by rw [Nat.zero_mul]; exact Nat.zero_le _) (base d hd)
  | succ i ih =>
    obtain ⟨L,w,hL,cost,old⟩ := ih (fun j hj => done j (by omega))
    have mono : T h i ≤ T h (i+1) := by rw [T_step]; omega
    refine ⟨L*M h i,mergeWeight (T h i) (M h i) L w,Nat.mul_pos hL (M_pos h i),
      reserve_step mono cost (pay h i hh),?_⟩
    exact merge_upper (comparison i) (dpos i) (dpos (i+1)) (M_pos h i) hL old
      (done i (Nat.lt_succ_self i))

theorem cycle_budget {h i : Nat} (hh : 0 < h) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (g : High E (2048*h))
    (done : ∀ j, j < i → AtStage h (Path.simpleRadius F xs all) j) :
    ∃ (L : Nat) (w : Nat → Nat), 0 < L ∧
      1000000*sumN (List.range (T h i)) (fun d => (d+1)*w d) ≤ L ∧
      ∀ d, d < T h i → (Path.simpleRadius F xs all (d+1)).upper
        (L*den i^d) (w d*num i^d) := by
  have base (d : Nat) (hd : d < 2048*h) : (Path.simpleRadius F xs all (d+1)).upper 1 0 :=
    Path.simpleRadius_le F nd all (Nat.succ_pos d) (by decide : 0 < 1)
      (short_radius F xs nd all g (Nat.succ_pos d) hd)
  obtain ⟨L,w,hL,cost,upper⟩ := collect hh _ base done
  refine ⟨L,w,hL,?_,upper⟩
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_add_right _ _) cost)
    (Nat.pow_pos (by decide))

end StageZero.Scale

end


/-! ## ScaleStep -/
section

/-! The first column bound uses high girth. After that, only the earlier bands are used. -/
namespace StageZero.Scale
open Path
set_option maxHeartbeats 3000000
variable {V : Type} {E : V → V → Prop} {xs : List V} {i h q : Nat}

theorem payment (hq : q ≤ 2^H h i) : 16*q*q ≤ M h i := by
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq) hq)
  rw [M,Nat.pow_add,Nat.mul_comm 2 (H h i),Nat.pow_mul,Nat.pow_two]
  change 16 * 2^H h i * 2^H h i ≤ 2^H h i * 2^H h i * 16
  exact Nat.le_of_eq (by ac_rfl)

theorem stage (hh : 0 < h) (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (g : High E (2048*h)) (lower : T h (i+1) ≤ q) (upper : q ≤ 2^H h i)
    (even : q%2=0) (absent : ¬ Cycle E q)
    (done : ∀ j, j < i → AtStage h (simpleRadius F xs all) j) :
    AtStage h (simpleRadius F xs all) i := by
  obtain ⟨N,rfl⟩ : ∃ N, q = 2*N := ⟨q/2,by omega⟩
  obtain ⟨t,eq⟩ : ∃ t, T h i = 2*t := ⟨T h i/2,by have := T_even h i; omega⟩
  have ht : 1 ≤ t := by have := tpos h i hh; omega
  have hn : 2*t < N := by have := T_step h i; omega
  obtain ⟨L,w,p,b,s⟩ := cycle_budget hh F nd all g done
  have short : Low.Short (simpleRadius F xs all) (2*t) (num i) (den i) := by
    rw [← eq]
    exact ⟨L,w,p,by omega,s⟩
  obtain ⟨ha,_,hab,hlarge⟩ := bounds i
  have big := (bounds (i+1)).2.2.2 (by omega)
  let C := Path.catalog E xs all
  have start : ∀ j, j ≤ t → ColumnBound F xs (legal C F (2*t) (j+1)) j
      (den i^j) (num i^j) := by
    by_cases zero : i=0
    · subst i
      have he : 2048*h = 2*t := (Nat.mul_comm 2048 h).trans eq
      exact Low.tiny C F nd all (he ▸ g : High E (2*t))
        (show den 0*den 0 ≤ 2*(num 0*num 0) by decide)
    · have high := hlarge (by omega)
      exact Low.early C nd all ha (dpos i) hab (by omega) short
  have cols := Low.propagate C nd all ht hn ha (dpos i) hab
    (by omega : 986*den (i+1) ≤ 1000*num (i+1)) ((bounds (i+1)).1) (dpos (i+1))
    (Nat.le_of_lt (comparison i))
    (fun _ _ _ _ rate => Low.placement eq (dpos (i+1)) (gain h i hh) (payment upper)
      (by rw [Nat.mul_comm (den (i+1))]; exact rate)) start short absent
  rw [← eq] at cols
  intro j hj hu
  exact Low.next_band nd all eq (dpos i) ((bounds (i+1)).1) (dpos (i+1)) (M_pos h i)
    (gain h i hh) cols j hj (Nat.lt_of_lt_of_le hu lower)


theorem end_cost {w : Nat → Nat} {n L : Nat} (fit : n ≤ T h i)
    (b : 1000000*sumN (List.range (T h i)) (fun d => (d+1)*w d) ≤ L) :
    1000000*sumN (List.range n) w ≤ L := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) b
  refine Nat.le_trans (Survival.upto _ fit) ?_
  exact sn_le (fun _ _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem finish (hh : 0 < h) (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (hn : 0 < xs.length) (g : High E (2048*h))
    (minimum : ∀ v, 2 ≤ degree F v)
    (small : 1000*sumN xs (fun v => 3-degree F v) ≤ xs.length)
    (fit : xs.length ≤ T h i)
    (done : ∀ j, j < i → AtStage h (simpleRadius F xs all) j) : False := by
  obtain ⟨L,w,p,b,s⟩ := cycle_budget hh F nd all g done
  exact Exit.no_small_cycles F nd all hn minimum small (bounds i).1 (dpos i) p (bounds i).2.1
    (fun d hd => s _ (Nat.lt_of_lt_of_le hd fit)) (end_cost fit b)

end StageZero.Scale

end


/-! ## ScaleWindow -/
section

namespace StageZero.Scale
set_option maxHeartbeats 2200000
variable {V : Type} {E : V → V → Prop} {xs : List V} {h i : Nat}

/-- A terminal implication common to both graph hypotheses. -/
def Terminal (h : Nat) (F : Frame E) (xs : List V) (all : ∀ v, v ∈ xs) :=
  ∀ i, xs.length ≤ T h i →
    (∀ j, j < i → AtStage h (Path.simpleRadius F xs all) j) → False

theorem outcome (hh : 0 < h) (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (g : High E (2048*h)) (stop : Terminal h F xs all) :
    ∃ i, T h i < xs.length ∧
      ∀ k, T h (i+1) ≤ k → k ≤ 2^H h i → k%2=0 → Cycle E k := by
  have some : ∃ i, (∀ j, j < i → AtStage h (Path.simpleRadius F xs all) j) ∧
      ¬ AtStage h (Path.simpleRadius F xs all) i := by
    apply Classical.byContradiction
    intro none
    have ok (i : Nat) : AtStage h (Path.simpleRadius F xs all) i := by
      induction i using Nat.strongRecOn with
      | ind i ih => exact Classical.byContradiction fun fail => none ⟨i,ih,fail⟩
    have enough : xs.length ≤ T h xs.length := by
      apply Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : xs.length ≤ 11+15*xs.length))
        (Nat.le_mul_of_pos_left _ hh)
    exact stop _ enough (fun j _ => ok j)
  obtain ⟨i,done,fail⟩ := some
  refine ⟨i,Nat.lt_of_not_ge (fun fit => stop _ fit done),?_⟩
  intro k lo hi even
  exact Classical.byContradiction (fun absent => fail (stage hh F nd all g lo hi even absent done))

/-- In the minimum-degree case termination needs only finite simple path mass. -/
theorem terminal_min (hh : 0 < h) (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (hn : 0 < xs.length) (g : High E (2048*h)) (minimum : ∀ v, 3 ≤ (F.nbr v).length) :
    Terminal h F xs all := by
  intro i fit done
  obtain ⟨L,w,p,b,s⟩ := cycle_budget hh F nd all g done
  apply Survival.no_small_cycles F xs all hn minimum (bounds i).1 (dpos i) p
    (fun d hd => s _ (Nat.lt_of_lt_of_le hd fit))
  have a := Nat.mul_le_mul_right L (bounds i).2.1
  have e := Nat.mul_le_mul_left (den i) (end_cost fit b)
  rw [Nat.mul_assoc,Nat.mul_assoc] at a
  rw [Nat.mul_left_comm] at e
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1000000)
  rw [Nat.mul_add,Nat.mul_assoc 2,Nat.mul_left_comm 1000000 2]
  omega

theorem window (hh : 0 < h) (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v) (g : High E (2048*h)) :
    ∃ i, T h i < xs.length ∧
      ∀ k, T h (i+1) ≤ k → k ≤ 2^H h i → k%2=0 → Cycle E k := by
  let F := Frame.ofList (E := E) xs all (fun {_ _} => sym) ir
  apply outcome hh F nd all g
  apply terminal_min hh F nd all hn g
  intro v
  change 3 ≤ degree F v
  rw [Prune.degree_eq F nd all v]
  exact minimum v

theorem window_deficit (hh : 0 < h) (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (cost : 1000 * Prune.deficit E xs ≤ xs.length) (g : High E (2048*h)) :
    ∃ i, T h i < xs.length ∧
      ∀ k, T h (i+1) ≤ k → k ≤ 2^H h i → k%2=0 → Cycle E k := by
  let F := Frame.ofList (E := E) xs all (fun {_ _} => sym) ir
  have he : sumN xs (fun v => 3-degree F v) = Prune.deficit E xs := by
    apply sn_congr
    intro x _
    rw [Prune.degree_eq F nd all x]
  obtain ⟨W,G,B,ys,d,f,p,le,_,m,t,y,lift⟩ := Prune.prune_at F xs nd all hn g
    (c := 1000) (by decide) (by rw [he]; exact cost)
  obtain ⟨i,lt,w⟩ := outcome hh B d f y (fun _ => finish hh B d f p y m t)
  exact ⟨i,Nat.lt_of_lt_of_le lt le,fun k lo hi ev => lift k (w k lo hi ev)⟩

end StageZero.Scale

end


/-! ## ScalePowers -/
section

namespace StageZero.Scale
set_option maxHeartbeats 240000
variable {V : Type} {E : V → V → Prop} {h b i : Nat}

theorem linear (i : Nat) : i+1 ≤ growth i := by
  cases i with
  | zero => decide
  | succ j =>
    rw [growth]
    exact Nat.le_trans (Nat.lt_two_pow_self (n := j+1))
      (Nat.pow_le_pow_right (by decide) (by omega))

theorem lower (i : Nat) (hb : h ≤ 2^b) : T h (i+1) ≤ 2^(26+15*i+b) := by
  rw [T,show 26+15*i+b=b+(11+15*(i+1)) by omega,Nat.pow_add 2 b]
  exact Nat.mul_le_mul_right _ hb

theorem fits (hh : 0 < h) (i : Nat) : T h (i+1) ≤ 2^H h i := by
  have hb : h ≤ 2^(h-1) := by
    have := Nat.lt_two_pow_self (n := h-1)
    omega
  exact Nat.le_trans (lower i hb) (Nat.pow_le_pow_right (by decide) (H_large h i hh))

theorem large (hh : 0 < h) (i : Nat) : 2 ≤ H h i := by
  have := H_large h i hh
  omega

theorem cycles (hh : 0 < h) (hb : h ≤ 2^b)
    (w : ∀ k, T h (i+1) ≤ k → k ≤ 2^H h i → k%2=0 → Cycle E k) :
    ∀ j, j < 511*h-28-b → Cycle E (2^(26+15*i+b+j)) := by
  intro j hj
  have s := Nat.mul_le_mul_left h (linear i)
  have p := Nat.le_mul_of_pos_left i hh
  rw [Nat.mul_succ] at s
  apply w
  · exact Nat.le_trans (lower i hb) (Nat.pow_le_pow_right (by decide) (by omega))
  · apply Nat.pow_le_pow_right (by decide)
    rw [H,Nat.mul_assoc]
    omega
  · rw [show 26+15*i+b+j=25+15*i+b+j+1 by omega,Nat.pow_succ',Nat.mul_mod_right]

theorem strengthen (w : ∀ k, T 32 (i+1) ≤ k → k ≤ 2^H 32 i → k%2=0 → Cycle E k) :
    ∀ k, 2^(31+15*i) ≤ k → k ≤ 2^(16352*(i+1)-3) → k%2=0 → Cycle E k := by
  intro k lo hi
  apply w k
  · exact Nat.le_trans (lower (b := 5) i (by decide))
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) lo)
  · apply Nat.le_trans hi
    apply Nat.pow_le_pow_right (by decide)
    have := linear i
    unfold H
    omega

theorem successive (w : ∀ k, T 32 (i+1) ≤ k → k ≤ 2^H 32 i → k%2=0 → Cycle E k) :
    ∀ j, j < 16319+16337*i → Cycle E (2^(31+15*i+j)) := by
  intro j hj
  apply strengthen w _ (Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [show 31+15*i+j=30+15*i+j+1 by omega,Nat.pow_succ',Nat.mul_mod_right]

theorem powers (hh : 0 < h) (hb : h ≤ 2^b) (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v) (g : High E (2048*h)) :
    ∃ i, T h i < xs.length ∧
      ∀ j, j < 511*h-28-b → Cycle E (2^(26+15*i+b+j)) := by
  obtain ⟨i,p,c⟩ := window hh E xs nd all hn (fun {_ _} => sym) ir minimum g
  exact ⟨i,p,cycles hh hb c⟩

theorem improved (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v) (g : High E 65536) :
    ∃ i, 2^(16+15*i) < xs.length ∧
      (∀ k, 2^(31+15*i) ≤ k → k ≤ 2^(16352*(i+1)-3) → k%2=0 → Cycle E k) ∧
      ∀ j, j < 16319+16337*i → Cycle E (2^(31+15*i+j)) := by
  obtain ⟨i,p,c⟩ := window (h := 32) (by decide) E xs nd all hn (fun {_ _} => sym) ir minimum g
  have eq : 2^(16+15*i) = T 32 i := by
    rw [T,show 16+15*i=5+(11+15*i) by omega,Nat.pow_add]
  rw [← eq] at p
  exact ⟨i,p,strengthen c,successive c⟩

theorem powers_deficit (hh : 0 < h) (hb : h ≤ 2^b) (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (cost : 1000 * Prune.deficit E xs ≤ xs.length) (g : High E (2048*h)) :
    ∃ i, T h i < xs.length ∧
      ∀ j, j < 511*h-28-b → Cycle E (2^(26+15*i+b+j)) := by
  obtain ⟨i,p,c⟩ := window_deficit hh E xs nd all hn (fun {_ _} => sym) ir cost g
  exact ⟨i,p,cycles hh hb c⟩

theorem improved_deficit (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (cost : 1000 * Prune.deficit E xs ≤ xs.length) (g : High E 65536) :
    ∃ i, 2^(16+15*i) < xs.length ∧
      (∀ k, 2^(31+15*i) ≤ k → k ≤ 2^(16352*(i+1)-3) → k%2=0 → Cycle E k) ∧
      ∀ j, j < 16319+16337*i → Cycle E (2^(31+15*i+j)) := by
  obtain ⟨i,p,c⟩ := window_deficit (h := 32) (by decide) E xs nd all hn (fun {_ _} => sym) ir cost g
  have eq : 2^(16+15*i) = T 32 i := by
    rw [T,show 16+15*i=5+(11+15*i) by omega,Nat.pow_add]
  rw [← eq] at p
  exact ⟨i,p,strengthen c,successive c⟩

end StageZero.Scale

end


/-! ## PackUnion -/
section

/-!
A finite union for monotone list predicates. Each stage contributes
at most n/(2000*2^(i+1)) list entries. Concatenation can retain duplicates,
so the estimate requires neither decidable equality nor disjointness.
-/
namespace StageZero.Pack

theorem choose_reserve {X : Type} {P : Nat → List X → Prop} {n : Nat}
    (mono : ∀ i L M, L ⊆ M → P i L → P i M)
    (localCost : ∀ i, ∃ L, 2000*2^(i+1)*L.length ≤ n ∧ P i L) (m : Nat) :
    ∃ L, 2000*2^m*L.length+n ≤ 2^m*n ∧ ∀ i, i < m → P i L := by
  induction m with
  | zero => exact ⟨[], by simp, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ m ih =>
    obtain ⟨L,hl,hp⟩ := ih
    obtain ⟨M,hm,hq⟩ := localCost m
    refine ⟨L ++ M, ?_, ?_⟩
    · rw [List.length_append,Nat.mul_add]
      have step : 2000*2^(m+1)*L.length = 2*(2000*2^m*L.length) := by
        rw [Nat.pow_succ]
        ac_rfl
      rw [step, Nat.pow_succ' (n := m), Nat.mul_assoc 2]
      rw [Nat.pow_succ'] at hm
      omega
    · intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|lt
      · subst i
        exact mono m M _ (fun _ hx => List.mem_append.mpr (Or.inr hx)) hq
      · exact mono i L _ (fun _ hx => List.mem_append.mpr (Or.inl hx)) (hp i lt)

theorem choose {X : Type} {P : Nat → List X → Prop} {n : Nat}
    (mono : ∀ i L M, L ⊆ M → P i L → P i M)
    (localCost : ∀ i, ∃ L, 2000*2^(i+1)*L.length ≤ n ∧ P i L) (m : Nat) :
    ∃ L, 2000*L.length ≤ n ∧ ∀ i, i < m → P i L := by
  obtain ⟨L,hl,hp⟩ := choose_reserve mono localCost m
  refine ⟨L,?_,hp⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^m from Nat.pow_pos (by decide))
  rw [Nat.mul_left_comm,← Nat.mul_assoc]
  omega

end StageZero.Pack

end


/-! ## PackEraseBase -/
section

namespace StageZero.Pack
variable {V : Type}

def erase (E : V → V → Prop) (L : List (V × V)) (a b : V) : Prop :=
  E a b ∧ (a,b) ∉ L ∧ (b,a) ∉ L

end StageZero.Pack

end


/-! ## PackErase -/
section

/-!
Erasing both orientations of one ordered pair raises the total
degree deficit by at most two. The input list of pairs need not be
irredundant, and the proof even works for nonsymmetric relations.
-/
namespace StageZero.Pack
open Classical
noncomputable section
variable {V : Type}

private def hit (a b : V) : Nat := if a=b then 1 else 0

private theorem hit_sum (xs : List V) (nd : xs.Nodup) (a : V) :
    sumN xs (fun x => hit x a) ≤ 1 := by
  apply sn_single nd
  · intro x _
    unfold hit
    split <;> omega
  · intro x _ hx y _ hy
    have u : x=a := Classical.byContradiction (fun e => hx (if_neg e))
    have v : y=a := Classical.byContradiction (fun e => hy (if_neg e))
    exact u.trans v.symm

private theorem cost (E : V → V → Prop) (L : List (V × V)) (x y a b : V) :
    (if erase E L x y then 1 else 0) ≤
    (if erase E ((a,b)::L) x y then 1 else 0) + hit x a*hit y b + hit x b*hit y a := by
  by_cases h : erase E L x y
  · rw [if_pos h]
    by_cases ab : (x,y) = (a,b)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ab
      simp [hit]
      omega
    by_cases ba : (y,x) = (a,b)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ba
      simp [hit]
    have keep : erase E ((a,b)::L) x y := by
      exact ⟨h.1,fun e => h.2.1 ((List.mem_cons.mp e).resolve_left ab),
        fun e => h.2.2 ((List.mem_cons.mp e).resolve_left ba)⟩
    rw [if_pos keep]
    omega
  · rw [if_neg h]
    exact Nat.zero_le _

theorem degree_drop (E : V → V → Prop) (xs : List V) (nd : xs.Nodup)
    (L : List (V × V)) (x a b : V) :
    Prune.localDegree (erase E L) xs x ≤ Prune.localDegree (erase E ((a,b)::L)) xs x +
      (if x=a then 1 else 0) + (if x=b then 1 else 0) := by
  change sumN xs (fun y => if erase E L x y then 1 else 0) ≤
    sumN xs (fun y => if erase E ((a,b)::L) x y then 1 else 0) + hit x a + hit x b
  have h := sn_le (xs := xs) (fun y _ => cost E L x y a b)
  rw [sn_add,sn_add,mul_sn,mul_sn] at h
  have aux (i k : V) : hit x i * sumN xs (fun y => hit y k) ≤ hit x i :=
    Nat.le_trans (Nat.mul_le_mul_left _ (hit_sum xs nd k)) (Nat.le_of_eq (Nat.mul_one _))
  exact Nat.le_trans h (Nat.add_le_add (Nat.add_le_add_left (aux a b) _) (aux b a))

theorem deficit_step (E : V → V → Prop) (xs : List V) (nd : xs.Nodup)
    (L : List (V × V)) (a b : V) :
    Prune.deficit (erase E ((a,b)::L)) xs ≤ Prune.deficit (erase E L) xs + 2 := by
  calc
    _ ≤ sumN xs (fun x => 3 - Prune.localDegree (erase E L) xs x + hit x a + hit x b) := by
      apply sn_le
      intro x _
      have h := degree_drop E xs nd L x a b
      unfold hit
      omega
    _ ≤ _ := by
      rw [sn_add,sn_add]
      unfold Prune.deficit
      have s := hit_sum xs nd a
      have t := hit_sum xs nd b
      omega

theorem deficit (E : V → V → Prop) (xs : List V) (nd : xs.Nodup)
    (L : List (V × V)) :
    Prune.deficit (erase E L) xs ≤ Prune.deficit E xs + 2*L.length := by
  induction L with
  | nil =>
    have eq : erase E [] = E := by
      funext x y
      simp [erase]
    simp [eq]
  | cons u L ih =>
    obtain ⟨a,b⟩ := u
    have h := deficit_step E xs nd L a b
    rw [List.length_cons]
    omega

end
end StageZero.Pack

end


/-! ## PackRobust -/
section

/-! The single interval below is selected before the edge deletion list.
Even an adversary can use an arbitrary fraction 1/(2000*2^(i+1))
of the order in edge deletions at the selected scale. -/
namespace StageZero.Pack
set_option exponentiation.threshold 70000
set_option maxHeartbeats 1800000
variable {V : Type} {E : V → V → Prop} {xs : List V} {k i n : Nat}

def Complete (E : V → V → Prop) (n i : Nat) :=
  2^(16+15*i) < n ∧ 2^(16352*(i+1)-3) ≤ n ∧
    ∀ k, 2^(31+15*i) ≤ k → k ≤ 2^(16352*(i+1)-3) → k%2=0 → Cycle E k

theorem lift_cycle {G : V → V → Prop} (sub : ∀ a b, G a b → E a b)
    (c : Cycle G k) : Cycle E k := by
  obtain ⟨hk,x,w,e,d⟩ := c
  exact ⟨hk,x,fun r hr => sub _ _ (w r hr),e,d⟩

theorem contained (xs : List V) (all : ∀ v, v ∈ xs)
    (c : Cycle E k) : k ≤ xs.length := by
  obtain ⟨hk,x,_,_,diff⟩ := c
  have bound := Survival.vertex_count xs all (x := x) (k := k-1)
    (fun i j ij hj => diff i j ij (by omega))
  omega

theorem erased (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v) (g : High E 65536)
    (L : List (V × V)) (limit : 2000*L.length ≤ xs.length) :
    ∃ i, Complete (erase E L) xs.length i := by
  have empty : Prune.deficit E xs = 0 := by
    refine Eq.trans ?_ (sn_zero xs)
    apply sn_congr
    exact fun v _ => Nat.sub_eq_zero_of_le (minimum v)
  have cost : 1000*Prune.deficit (erase E L) xs ≤ xs.length := by
    have := deficit E xs nd L
    omega
  have high : High (erase E L) 65536 := fun d hd c => g d hd
    (lift_cycle (fun _ _ h => h.1) c)
  obtain ⟨i,p,w,_⟩ := Scale.improved_deficit (erase E L) xs nd all hn
    (fun {_ _} a => ⟨sym a.1,a.2.2,a.2.1⟩) (fun v a => ir v a.1) cost high
  refine ⟨i,p,?_,w⟩
  apply contained xs all (E := erase E L)
  apply w _ (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.le_refl _)
  rw [show 16352*(i+1)-3=16352*(i+1)-4+1 by omega,Nat.pow_succ',Nat.mul_mod_right]

theorem robust (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v) (g : High E 65536) :
    ∃ i, ∀ L : List (V × V), 2000*2^(i+1)*L.length ≤ xs.length →
      Complete (erase E L) xs.length i := by
  apply Classical.byContradiction
  intro bad
  let P (i : Nat) (L : List (V × V)) := ¬ Complete (erase E L) xs.length i
  have mono : ∀ i L M, L ⊆ M → P i L → P i M := by
    rintro i L M sub fail ⟨lo,hi,w⟩
    apply fail
    refine ⟨lo,hi,?_⟩
    intro k l r e
    apply lift_cycle _ (w k l r e)
    exact fun a b h => ⟨h.1,fun h' => h.2.1 (sub h'),fun h' => h.2.2 (sub h')⟩
  have localCost : ∀ i, ∃ L, 2000*2^(i+1)*L.length ≤ xs.length ∧ P i L := by
    intro i
    apply Classical.byContradiction
    intro no
    exact bad ⟨i,fun L hl => Classical.byContradiction (fun fail => no ⟨L,hl,fail⟩)⟩
  obtain ⟨L,limit,fails⟩ := choose mono localCost xs.length
  obtain ⟨i,c⟩ := erased E xs nd all hn (fun {_ _} => sym) ir minimum g L limit
  have lt : i < xs.length := Nat.lt_trans
    (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))) c.1
  exact fails i lt c

end StageZero.Pack

end


/-! ## LogStage -/
section

/-! One absent length above the order pays for all remaining durations.
The excess slope is used only at this last comparison. -/
namespace StageZero.Last
open Low (T M den reserve)
set_option maxHeartbeats 3000000
variable {V : Type} {E : V → V → Prop} {xs : List V}

theorem jump (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (i b : Nat) (r : Small.Ready (Path.simpleRadius F xs all) (i+3))
    (lo : T (i+3) < xs.length) (hi : xs.length < 2^b)
    (big : 25000*(3*b+10) ≤ T (i+3)) :
    Micro.Wallet (Path.simpleRadius F xs all) xs.length 999400 1000000 (2^(3*b+8)) 0 := by
  unfold Small.Ready at r
  rw [if_neg (by omega : i+3 ≠ 2),if_neg (by omega : i+3 ≠ 2)] at r
  have p := (Small.bounds (i+3) (by omega)).1
  have u := (Small.bounds (i+3) (by omega)).2
  have l := Small.lower (i+3) (by omega)
  have gt : 2*T (i+3) < 2^(b+1) := by rw [Nat.pow_succ']; omega
  have fit : xs.length ≤ 2^(b+1) := by rw [Nat.pow_succ']; omega
  have absent : ¬Cycle E (2^(b+1)) := by
    intro c
    have h := Pack.contained xs all c
    rw [Nat.pow_succ'] at h
    omega
  exact Micro.advance F nd all r (Low.M_pos _) (Nat.pow_pos (by decide)) p
    (Low.dpos _) (by omega) (by decide) (by decide) (Nat.le_of_lt lo)
    (step i) (bill lo hi) (by omega) (by decide) (gain i b big)
    (Low.T_pos _) (Low.T_even _) gt fit (spend b) (by rw [Nat.pow_succ',Nat.mul_mod_right]) absent

theorem impossible (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (minimum : ∀ v, 2 ≤ degree F v) (cost : 1000*sumN xs (fun v => 3 - degree F v) ≤ xs.length)
    (g : High E 52) (absent : ¬Cycle E 2048)
    (i b : Nat) (r : Small.Ready (Path.simpleRadius F xs all) (i+3))
    (hi : xs.length < 2^b) (big : 25000*(3*b+10) ≤ T (i+3)) : False := by
  have first := Micro.first F nd all g absent
  have endgame {t A B : Nat} (p : 0 < A) (q : 0 < B)
      (upper : 1000000*A ≤ 999400*B) (enough : xs.length ≤ t)
      (s : Low.Short (Path.simpleRadius F xs all) t A B) : False := by
    obtain ⟨_,_,hp,bd,sm⟩ := Small.terminal_cost p q upper enough first s
    exact SmallExit.no_small_cycles F nd all hn minimum cost (by decide) (by decide) hp
      (by decide : 1000000*999400 ≤ 999400*1000000) bd sm
  rcases Nat.lt_or_ge (T (i+3)) xs.length with lo|enough
  · have nxt := jump F nd all i b r lo hi big
    exact endgame (by decide : 0 < 999400) (by decide : 0 < 1000000)
      (by decide) (Nat.le_refl _) (nxt.short (Nat.pow_pos (by decide)))
  obtain ⟨p,u⟩ := Small.bounds (i+3) (by omega)
  exact endgame p (Low.dpos _) u enough (Small.short (by omega) r)

end StageZero.Last

end


/-! ## LogSelect -/
section

/-!
Choosing a cutoff above the required linear threshold. The first
eligible cutoff overshoots by a factor below sixteen. Treating two
early scales separately gives an optimal integer multiplier for b ≥ 4.
-/
namespace StageZero.Last
open Low (T)

theorem select_above (r : Nat) (hr : 16384 < r) :
    ∃ i : Nat, T (i+3) < 16*r ∧ r ≤ T (i+3) := by
  have large : r ≤ T (r+3) := by
    change r ≤ 2^(14+4*(r+1))
    exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have extract (j : Nat) (h : r ≤ T (j+3)) :
      ∃ i : Nat, T (i+3) < 16*r ∧ r ≤ T (i+3) := by
    induction j with
    | zero =>
      refine ⟨0,?_,h⟩
      change 262144 < 16*r
      omega
    | succ j ih =>
      by_cases prev : r ≤ T (j+3)
      · exact ih prev
      refine ⟨j+1,?_,h⟩
      rw [show T (j+1+3)=16*T (j+3) from Low.T_step (j+3) (by omega)]
      omega
  exact extract r large

theorem select_ratio (b : Nat) :
    ∃ i : Nat, T (i+3) < 16*(25000*(3*b+10)) ∧ 25000*(3*b+10) ≤ T (i+3) :=
  select_above _ (by omega)

theorem select_sharp (b : Nat) (hb : 4 ≤ b) :
    ∃ i : Nat, T (i+3) ≤ 1266205*b ∧ 25000*(3*b+10) ≤ T (i+3) := by
  by_cases h : b ≤ 52
  · refine ⟨1,?_⟩
    change 4194304 ≤ 1266205*b ∧ 25000*(3*b+10) ≤ 4194304
    omega
  by_cases h' : b ≤ 60
  · refine ⟨2,?_⟩
    change 67108864 ≤ 1266205*b ∧ 25000*(3*b+10) ≤ 67108864
    omega
  obtain ⟨i,hi,lo⟩ := select_ratio b
  exact ⟨i,by omega,lo⟩

theorem select_tight (b : Nat) (hb : 10 ≤ b) :
    ∃ i : Nat, T (i+3) ≤ 1600000*b ∧ 25000*(3*b+10) ≤ T (i+3) := by
  obtain ⟨i,hi,lo⟩ := select_sharp b (by omega)
  exact ⟨i,by omega,lo⟩

/-- The sharp coefficient is forced by b=53 for this threshold and lattice. -/
theorem sharp_at_53 (i c : Nat) (hi : T (i+3) ≤ c*53)
    (lo : 25000*(3*53+10) ≤ T (i+3)) : 1266205 ≤ c := by
  match i with
  | 0 => exact False.elim ((by decide : ¬25000*(3*53+10) ≤ T (0+3)) lo)
  | 1 => exact False.elim ((by decide : ¬25000*(3*53+10) ≤ T (1+3)) lo)
  | j+2 =>
    have lower : 2^26 ≤ T (j+2+3) := by
      change 2^26 ≤ 2^(14+4*(j+3))
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem select_all (b : Nat) (hb : 0 < b) :
    ∃ i : Nat, T (i+3) ≤ 4194304*b ∧ 25000*(3*b+10) ≤ T (i+3) := by
  by_cases h : 4 ≤ b
  · obtain ⟨i,hi,lo⟩ := select_sharp b h
    exact ⟨i,by omega,lo⟩
  refine ⟨1,?_⟩
  change 4194304 ≤ 4194304*b ∧ 25000*(3*b+10) ≤ 4194304
  omega

theorem select (b : Nat) (hb : 0 < b) :
    ∃ i : Nat, T (i+3) ≤ 5200000*b ∧ 25000*(3*b+10) ≤ T (i+3) := by
  obtain ⟨i,hi,lo⟩ := select_all b hb
  exact ⟨i,by omega,lo⟩

end StageZero.Last

end


/-! ## CountSmall -/
section

/-!
The left endpoint of any of the three Small bands has cube at most
4096 times the square of the right endpoint. The latter is itself
a simple cycle length and so cannot exceed the order of the graph.
-/
namespace StageZero.Pack
variable {V : Type} {E : V → V → Prop} {e f : Nat}

theorem small_of_range (xs : List V) (all : ∀ v, v ∈ xs)
    (he : 11 ≤ e) (lef : e ≤ f) (fit : 3*e ≤ 12+2*f)
    (band : Low.Range E (2^e) (2^f)) :
    ∃ a : Nat, 11 ≤ a ∧ (2^a)^3 ≤ 4096*xs.length^2 ∧ Cycle E (2^a) := by
  have even {d : Nat} (h : 11 ≤ d) : 2^d%2=0 := by
    rw [show d=d-1+1 by omega,Nat.pow_succ',Nat.mul_mod_right]
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) lef
  have hi := contained xs all (band _ le (Nat.le_refl _) (even (by omega)))
  refine ⟨e,he,?_,band _ (Nat.le_refl _) le (even he)⟩
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left 4096 (Nat.pow_le_pow_left hi 2))
  rw [show 4096=2^12 by decide,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem small_after (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v) (g : High E 52)
    (L : List (V × V)) (limit : 2000*L.length ≤ xs.length) :
    ∃ e : Nat, 11 ≤ e ∧ (2^e)^3 ≤ 4096*xs.length^2 ∧ Cycle (erase E L) (2^e) := by
  have empty : Prune.deficit E xs = 0 := by
    refine Eq.trans ?_ (sn_zero xs)
    apply sn_congr
    exact fun v _ => Nat.sub_eq_zero_of_le (minimum v)
  have cost : 1000*Prune.deficit (erase E L) xs ≤ xs.length := by
    have := deficit E xs nd L
    omega
  have high : High (erase E L) 52 := fun d hd c => g d hd
    (lift_cycle (fun _ _ h => h.1) c)
  rcases Small.explicit_windows (erase E L) xs nd all hn
      (fun {_ _} a => ⟨sym a.1,a.2.2,a.2.1⟩) (fun v a => ir v a.1) cost high with
    c | w | ⟨j,w⟩
  · apply small_of_range (e := 11) (f := 11) xs all (by decide) (by decide) (by decide)
    intro k lo hi _
    rw [Nat.le_antisymm hi lo]
    exact c
  · exact small_of_range (e := 14) (f := 17) xs all (by decide) (by decide) (by decide) w
  · exact small_of_range (e := 18+4*j) (f := 21+6*j) xs all (by omega) (by omega) (by omega) w

end StageZero.Pack

end


/-! ## CountScale -/
section

/-!
The lower endpoint of the scale window is small relative to the bit
length of the graph order. The argument continues to hold after a
list of at most one edge deletion per 2000 vertices.
-/
namespace StageZero.Pack
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
variable {V : Type}

theorem scale_endpoint (i : Nat) : 2^(14*i-5) ≤ Scale.H 1 i := by
  cases i with
  | zero => decide
  | succ j =>
    rw [Scale.H,Scale.growth,show 14*(j+1)-5 = 8+(1+14*j) by omega,Nat.pow_add]
    have hp : 0 < 2^(1+14*j) := Nat.pow_pos (by decide)
    omega

theorem scale_power {i b : Nat} (lt : Scale.H 1 i < b) :
    (2^(26+15*i))^14 ≤ (2^32)^14*b^15 := by
  have h : 2^(14*i-5) ≤ b := Nat.le_trans (scale_endpoint i) (Nat.le_of_lt lt)
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 15))
  rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem scale_after (E : V → V → Prop) (xs : List V) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v) (g : High E 2048)
    (L : List (V × V)) (limit : 2000*L.length ≤ xs.length) (b : Nat)
    (larger : xs.length < 2^b) :
    ∃ e : Nat, 26 ≤ e ∧ (2^e)^14 ≤ (2^32)^14*b^15 ∧ Cycle (erase E L) (2^e) := by
  have empty : Prune.deficit E xs = 0 := by
    refine Eq.trans ?_ (sn_zero xs)
    apply sn_congr
    exact fun v _ => Nat.sub_eq_zero_of_le (minimum v)
  have cost : 1000*Prune.deficit (erase E L) xs ≤ xs.length := by
    have := deficit E xs nd L
    omega
  have high : High (erase E L) (2048*1) := fun d hd c => g d hd
    (lift_cycle (fun _ _ h => h.1) c)
  obtain ⟨i,_,window⟩ := Scale.window_deficit (h := 1) (by decide) (erase E L) xs nd all hn
    (fun {_ _} a => ⟨sym a.1,a.2.2,a.2.1⟩) (fun v a => ir v a.1) cost high
  have lo : Scale.T 1 (i+1) = 2^(26+15*i) := by
    rw [Scale.T,Nat.one_mul,show 11+15*(i+1)=26+15*i by omega]
  rw [lo] at window
  have room : 26+15*i ≤ Scale.H 1 i := by
    have := Scale.H_large 1 i (by decide)
    omega
  have ev (a : Nat) (h : 0 < a) : 2^a%2=0 := by
    obtain ⟨d,rfl⟩ : ∃ d, a=d+1 := ⟨a-1,by omega⟩
    rw [Nat.pow_succ',Nat.mul_mod_right]
  have fit := contained xs all (window _ (Nat.pow_le_pow_right (by decide) room)
    (Nat.le_refl _) (ev _ (by omega)))
  have lim : Scale.H 1 i < b := Nat.lt_of_not_ge (fun h =>
    Nat.not_le_of_lt larger (Nat.le_trans (Nat.pow_le_pow_right (by decide) h) fit))
  exact ⟨26+15*i,by omega,scale_power lim,
    window _ (Nat.le_refl _) (Nat.pow_le_pow_right (by decide) room) (ev _ (by omega))⟩

end StageZero.Pack

end


/-! ## PackDefs -/
section

namespace StageZero.Pack
variable {V : Type}

/-- A specified cyclic word with no repeated vertex before its closing step. -/
def Realizes (E : V → V → Prop) (k : Nat) (x : Nat → V) : Prop :=
  3 ≤ k ∧ Walk E x k ∧ x 0 = x k ∧ ∀ a b, a < b → b < k → x a ≠ x b

/-- Every edge, including the closing edge, differs in both orientations. -/
def Separate (k l : Nat) (x y : Nat → V) : Prop :=
  ∀ a b, a < k → b < l →
    ¬ ((x a = y b ∧ x (a+1) = y (b+1)) ∨ (x a = y (b+1) ∧ x (a+1) = y b))

end StageZero.Pack

end


/-! ## PackGreedy -/
section

/-!
Packing by list position allows repetitions of a requested length.
We erase both orientations by recording just one ordered pair per edge.
The available budget at each recursive call is the sum of the tail.
-/
namespace StageZero.Pack
variable {V : Type} {E : V → V → Prop} {k l : Nat} {x y : Nat → V}

def usedEdges (x : Nat → V) (k : Nat) : List (V × V) :=
  (List.range k).map fun a => (x a, x (a+1))

theorem used_length (x : Nat → V) (k : Nat) : (usedEdges x k).length = k := by
  rw [usedEdges, List.length_map, List.length_range]

theorem Separate.symm (h : Separate k l x y) : Separate l k y x := by
  intro b a hb ha bad
  apply h a b ha hb
  rcases bad with ⟨u,v⟩ | ⟨u,v⟩
  · exact Or.inl ⟨u.symm,v.symm⟩
  · exact Or.inr ⟨v.symm,u.symm⟩

theorem Realizes.restore {L : List (V × V)} (h : Realizes (erase E L) l y) :
    Realizes E l y :=
  ⟨h.1,fun b hb => (h.2.1 b hb).1,h.2.2⟩

theorem Realizes.separate (h : Realizes (erase E (usedEdges x k)) l y) :
    Separate k l x y := by
  intro a b ha hb bad
  have mem : (x a,x (a+1)) ∈ usedEdges x k :=
    List.mem_map.mpr ⟨a,List.mem_range.mpr ha,rfl⟩
  have no := (h.2.1 b hb).2
  rcases bad with ⟨u,v⟩ | ⟨u,v⟩
  · rw [u,v] at mem
    exact no.1 mem
  · rw [u,v] at mem
    exact no.2 mem

theorem cycle_erase_append {L R : List (V × V)}
    (h : Cycle (erase E (L ++ R)) k) : Cycle (erase (erase E L) R) k := by
  obtain ⟨hk,u,w,rest⟩ := h
  refine ⟨hk,u,?_,rest⟩
  intro a ha
  obtain ⟨adj,e,f⟩ := w a ha
  exact ⟨⟨adj, fun m => e (List.mem_append.mpr (Or.inl m)),
      fun m => f (List.mem_append.mpr (Or.inl m))⟩,
    fun m => e (List.mem_append.mpr (Or.inr m)),fun m => f (List.mem_append.mpr (Or.inr m))⟩

theorem greedy {V : Type} [Inhabited V] (E : V → V → Prop) (ks : List Nat)
    (available : ∀ L : List (V × V), L.length ≤ ks.sum → ∀ k, k ∈ ks → Cycle (erase E L) k) :
    ∃ F : Nat → Nat → V, (∀ i k, ks[i]? = some k → Realizes E k (F i)) ∧
      (∀ i j k l, i ≠ j → ks[i]? = some k → ks[j]? = some l → Separate k l (F i) (F j)) := by
  induction ks generalizing E with
  | nil =>
    refine ⟨fun _ _ => default,?_,?_⟩
    · intro i k h
      simp at h
    · intro i j k l _ h
      simp at h
  | cons p ks ih =>
    obtain ⟨hp,x,hx⟩ := available [] (Nat.zero_le _) p List.mem_cons_self
    have first : Realizes E p x :=
      Realizes.restore (L := []) ⟨hp,hx⟩
    have rest (L : List (V × V)) (hl : L.length ≤ ks.sum) (k : Nat) (hk : k ∈ ks) :
        Cycle (erase (erase E (usedEdges x p)) L) k := by
      apply cycle_erase_append
      apply available _ _ _ (List.mem_cons_of_mem p hk)
      rw [List.length_append,used_length,List.sum_cons]
      exact Nat.add_le_add_left hl _
    obtain ⟨G,real,sep⟩ := ih (erase E (usedEdges x p)) rest
    let F : Nat → Nat → V := fun i => match i with
      | 0 => x
      | j+1 => G j
    refine ⟨F,?_,?_⟩
    · intro i k h
      cases i with
      | zero =>
        obtain rfl := Option.some.inj h
        exact first
      | succ i => exact (real i k h).restore
    · intro i j k l diff h g
      cases i with
      | zero =>
        obtain rfl := Option.some.inj h
        cases j with
        | zero => exact False.elim (diff rfl)
        | succ j => exact (real j l g).separate
      | succ i =>
        cases j with
        | zero =>
          obtain rfl := Option.some.inj g
          exact (real i k h).separate.symm
        | succ j => exact sep i j k l (fun e => diff (congrArg Nat.succ e)) h g

end StageZero.Pack

end


/-! ## PackCubic -/
section

namespace StageZero.Pack

variable {V : Type} {E : V → V → Prop} {k l : Nat} {x y : Nat → V}

/-- The incoming and outgoing edges of a simple cycle at any position
have distinct other endpoints, including at either side of the closing step. -/
private theorem incident (p : Realizes E k x) {a : Nat} (ha : a < k) :
    ∃ i, i < k ∧ x (i+1) = x a ∧ x i ≠ x (a+1) := by
  obtain ⟨hk,_,close,diff⟩ := p
  by_cases h : a = 0
  · subst a
    refine ⟨k-1,by omega,?_,Ne.symm (diff 1 (k-1) (by omega) (by omega))⟩
    rw [show k-1+1 = k by omega,close]
  refine ⟨a-1,by omega,by rw [show a-1+1 = a by omega],?_⟩
  by_cases last : a+1 = k
  · rw [last,← close]
    exact Ne.symm (diff 0 (a-1) (by omega) (by omega))
  exact diff (a-1) (a+1) (by omega) (by omega)

/-- A shared vertex of edge-disjoint simple cycles has at least four neighbours. -/
theorem common_degree (xs : List V) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (sym : ∀ {a b}, E a b → E b a) (ir : ∀ a, ¬ E a a)
    (p : Realizes E k x) (q : Realizes E l y) (s : Separate k l x y)
    {a b : Nat} (ha : a < k) (hb : b < l) (meet : x a = y b) :
    4 ≤ Prune.localDegree E xs (x a) := by
  obtain ⟨i,hi,ia,dx⟩ := incident p ha
  obtain ⟨j,hj,jb,dy⟩ := incident q hb
  have ij : x i ≠ y j :=
    fun eq => s i j hi hj (.inl ⟨eq,ia.trans (meet.trans jb.symm)⟩)
  have ib : x i ≠ y (b+1) :=
    fun eq => s i b hi hb (.inr ⟨eq,ia.trans meet⟩)
  have aj : x (a+1) ≠ y j :=
    fun eq => s a j ha hj (.inr ⟨meet.trans jb.symm,eq⟩)
  have ab : x (a+1) ≠ y (b+1) :=
    fun eq => s a b ha hb (.inl ⟨meet,eq⟩)
  let four := [x i,x (a+1),y j,y (b+1)]
  have nodup : four.Nodup := by
    simp [four,dx,dy,ij,ib,aj,ab]
  let F : Frame E := Frame.ofList xs all sym ir
  have nbr : ∀ v, v ∈ four → v ∈ F.nbr (x a) := by
    intro v hv
    apply (F.mem _ _).mpr
    simp only [four,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · rw [← ia]
      exact sym (p.2.1 i hi)
    · exact p.2.1 a ha
    · rw [meet,← jb]
      exact sym (q.2.1 j hj)
    · rw [meet]
      exact q.2.1 b hb
  have count := charge nodup (F.nbr (x a)) (fun _ => [()]) (fun _ => 1)
    (fun _ _ => 1) id (fun _ => ())
    (fun v hv _ => ⟨nbr v hv,by simp,Nat.le_refl _⟩) (fun _ _ _ _ eq _ => eq)
  rw [← Prune.degree_eq F nd all]
  simpa only [sn_const,Nat.mul_one,Nat.zero_add,List.length_cons,List.length_nil,degree,four] using count

theorem disjoint (xs : List V) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (sym : ∀ {a b}, E a b → E b a) (ir : ∀ a, ¬ E a a)
    (deg : ∀ v, Prune.localDegree E xs v ≤ 3)
    (p : Realizes E k x) (q : Realizes E l y) (s : Separate k l x y) :
    ∀ a b, a < k → b < l → x a ≠ y b := by
  intro a b ha hb meet
  have low := common_degree (E := E) xs nd all sym ir p q s ha hb meet
  have high := deg (x a)
  omega

end StageZero.Pack

end


/-! ## CountRepeat -/
section

/-!
If every deletion of at most k*m undirected edges leaves a simple
k-cycle, choose m+1 mutually edge-disjoint cycles of that exact length.
Only the first m cycles are deleted.
-/
namespace StageZero.Pack
variable {V : Type}

theorem repeat_cycle (E : V → V → Prop) (k m : Nat)
    (each : ∀ R : List (V × V), R.length ≤ k*m → Cycle (erase E R) k) :
    ∃ F : Nat → Nat → V,
      (∀ i, i ≤ m → Realizes E k (F i)) ∧
      (∀ i j, i ≠ j → i ≤ m → j ≤ m → Separate k k (F i) (F j)) := by
  induction m generalizing E with
  | zero =>
    obtain ⟨hk,x,hx⟩ := each [] (Nat.zero_le _)
    have first : Realizes E k x := Realizes.restore (L := []) ⟨hk,hx⟩
    exact ⟨fun _ => x,fun _ _ => first,
      fun i j diff hi hj => False.elim (diff (by omega))⟩
  | succ m ih =>
    obtain ⟨hk,x,hx⟩ := each [] (Nat.zero_le _)
    have first : Realizes E k x := Realizes.restore (L := []) ⟨hk,hx⟩
    have next (R : List (V × V)) (hr : R.length ≤ k*m) :
        Cycle (erase (erase E (usedEdges x k)) R) k := by
      apply cycle_erase_append
      apply each
      rw [List.length_append,used_length,Nat.mul_succ]
      omega
    obtain ⟨G,real,sep⟩ := ih (erase E (usedEdges x k)) next
    let F : Nat → Nat → V := fun i => match i with
      | 0 => x
      | j+1 => G j
    refine ⟨F,?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact first
      | succ i => exact (real i (Nat.le_of_succ_le_succ hi)).restore
    · intro i j diff hi hj
      cases i with
      | zero =>
        cases j with
        | zero => exact False.elim (diff rfl)
        | succ j => exact (real j (Nat.le_of_succ_le_succ hj)).separate
      | succ i =>
        cases j with
        | zero => exact (real i (Nat.le_of_succ_le_succ hi)).separate.symm
        | succ j =>
          exact sep i j (fun e => diff (congrArg Nat.succ e))
            (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj)

end StageZero.Pack

end


/-! ## CountUnion -/
section

/-!
When every admissible deletion leaves some permitted power, one exponent
can withstand many successive choices of cycles of that same length.
Use the geometric sum of lengths to bound the total deletion cost.
-/
namespace StageZero.Pack
variable {V : Type}

theorem largest {P : Nat → Prop} (n : Nat) (ex : ∃ e, e ≤ n ∧ P e) :
    ∃ q, P q ∧ ∀ e, e ≤ n → P e → e ≤ q := by
  induction n with
  | zero =>
    obtain ⟨e,_,p⟩ := ex
    exact ⟨e,p,fun _ _ _ => by omega⟩
  | succ n ih =>
    by_cases p : P (n+1)
    · exact ⟨n+1,p,fun _ h _ => h⟩
    obtain ⟨e,h,pe⟩ := ex
    have ne : e ≠ n+1 := fun eq => p (eq ▸ pe)
    obtain ⟨q,pq,maxq⟩ := ih ⟨e,by omega,pe⟩
    refine ⟨q,pq,?_⟩
    intro i hi pi
    have notLast : i ≠ n+1 := fun eq => p (eq ▸ pi)
    exact maxq i (by omega) pi

theorem combine_costs {X : Type} (m : Nat) (P : Nat → List X → Prop)
    (mono : ∀ e L R, L ⊆ R → P e L → P e R)
    (pick : ∀ e, ∃ L, L.length ≤ 2^e*m ∧ P e L) (q : Nat) :
    ∃ L, L.length + m ≤ 2^q*m ∧ ∀ e, e < q → P e L := by
  induction q with
  | zero => exact ⟨[],by simp,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ q ih =>
    obtain ⟨L,hl,hp⟩ := ih
    obtain ⟨M,hm,hq⟩ := pick q
    refine ⟨L++M,?_,?_⟩
    · rw [List.length_append,Nat.pow_succ',Nat.mul_assoc]
      omega
    · intro e he
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ he) with eq|lt
      · subst e
        exact mono q M _ (fun _ hx => List.mem_append.mpr (Or.inr hx)) hq
      exact mono e L _ (fun _ hx => List.mem_append.mpr (Or.inl hx)) (hp e lt)

/-- A bound on each allowed length to the power r translates to a
lower bound on the multiplicity. -/
theorem robust_same (E : V → V → Prop) (xs : List V) (all : ∀ v, v ∈ xs)
    (a r B : Nat) (hr : r ≠ 0)
    (each : ∀ L : List (V × V), 2000*L.length ≤ xs.length →
      ∃ e : Nat, a ≤ e ∧ (2^e)^r ≤ B ∧ Cycle (erase E L) (2^e)) :
    ∃ e m : Nat, a ≤ e ∧ (2^e)^r ≤ B ∧ xs.length^r < (4000*(m+1))^r*B ∧
      ∀ L : List (V × V), L.length ≤ 2^e*m → Cycle (erase E L) (2^e) := by
  let Good (e : Nat) := a ≤ e ∧ (2^e)^r ≤ B
  have inside (L : List (V × V)) (e : Nat) (c : Cycle (erase E L) (2^e)) :
      e ≤ xs.length := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (contained xs all c)
  obtain ⟨i,ai,bi,ci⟩ := each [] (by simp)
  obtain ⟨q,bq,top⟩ := largest (P := Good) xs.length ⟨i,inside [] i ci,ai,bi⟩
  let m := xs.length / (4000*2^q)
  have bill : 2000*(2^(q+1)*m) ≤ xs.length := by
    rw [Nat.pow_succ',← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  have big : xs.length^r < (4000*(m+1))^r*B := by
    have pos : 0 < 4000*2^q := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    have hi : xs.length < (m+1)*(4000*2^q) :=
      (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self m)
    rw [← Nat.mul_assoc,Nat.mul_comm (m+1) 4000] at hi
    have pow := Nat.pow_lt_pow_left hi hr
    rw [Nat.mul_pow] at pow
    exact Nat.lt_of_lt_of_le pow (Nat.mul_le_mul_left _ bq.2)
  apply Classical.byContradiction
  intro bad
  let P (e : Nat) (L : List (V × V)) := Good e → ¬ Cycle (erase E L) (2^e)
  have mono : ∀ e L R, L ⊆ R → P e L → P e R := by
    intro e L R sub no ok c
    apply no ok
    apply lift_cycle _ c
    exact fun _ _ h => ⟨h.1,fun h' => h.2.1 (sub h'),fun h' => h.2.2 (sub h')⟩
  have pick : ∀ e, ∃ L, L.length ≤ 2^e*m ∧ P e L := by
    intro e
    by_cases ok : Good e
    · apply Classical.byContradiction
      intro no
      apply bad
      refine ⟨e,m,ok.1,ok.2,big,?_⟩
      intro L le
      exact Classical.byContradiction (fun fail => no ⟨L,le,fun _ => fail⟩)
    exact ⟨[],Nat.zero_le _,fun h => False.elim (ok h)⟩
  obtain ⟨L,hl,no⟩ := combine_costs m P mono pick (q+1)
  obtain ⟨e,ae,be,c⟩ := each L
    (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_add_right _ _) hl)) bill)
  have le := top e (inside L e c) ⟨ae,be⟩
  exact no e (by omega) ⟨ae,be⟩ c

end StageZero.Pack

end


/-! ## CountFamily -/
section

/-! Different cycles of the same length are indexed separately. The
subcubic specialization gives vertex-disjointness for this very family. -/
namespace StageZero.Pack
variable {V : Type}

def Family (E : V → V → Prop) (xs : List V) (k m : Nat) : Prop :=
  ∃ F : Nat → Nat → V, (∀ i, i < m → Realizes E k (F i)) ∧
    (∀ i j, i ≠ j → i < m → j < m → Separate k k (F i) (F j)) ∧
    ((∀ v, Prune.localDegree E xs v ≤ 3) →
      ∀ i j, i ≠ j → i < m → j < m → ∀ a b, a < k → b < k → F i a ≠ F j b)

theorem family_of_each (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    {k m : Nat} (each : ∀ L : List (V × V), L.length ≤ k*m → Cycle (erase E L) k) :
    Family E xs k (m+1) := by
  obtain ⟨F,real,sep⟩ := repeat_cycle E k m each
  refine ⟨F,fun i hi => real i (by omega),fun i j d hi hj => sep i j d (by omega) (by omega),?_⟩
  intro deg i j diff hi hj
  exact disjoint (E:=E) xs nd all (fun {_ _} => sym) ir deg (real i (by omega)) (real j (by omega))
    (sep i j diff (by omega) (by omega))

theorem many_small (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v) (g : High E 52) :
    ∃ e m : Nat, 11 ≤ e ∧ (2^e)^3 ≤ 4096*xs.length^2 ∧
      xs.length < (64000*m)^3 ∧ Family E xs (2^e) m := by
  obtain ⟨e,m,a,small,count,each⟩ := robust_same E xs all 11 3 _ (by decide)
    (small_after E xs nd all hn (fun {_ _} => sym) ir minimum g)
  refine ⟨e,m+1,a,small,?_,family_of_each E xs nd all (fun {_ _} => sym) ir each⟩
  rw [show 64000*(m+1) = 4000*(m+1)*16 by omega, Nat.mul_pow]
  apply Nat.lt_of_mul_lt_mul_right (a := xs.length^2)
  rw [Nat.mul_comm xs.length,← Nat.pow_succ,Nat.mul_assoc]
  exact count

theorem many_scale (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v) (g : High E 2048)
    (b : Nat) (larger : xs.length < 2^b) :
    ∃ e m : Nat, 26 ≤ e ∧ (2^e)^14 ≤ (2^32)^14*b^15 ∧
      xs.length^14 < (4000*2^32*m)^14*b^15 ∧ Family E xs (2^e) m := by
  obtain ⟨e,m,a,small,count,each⟩ := robust_same E xs all 26 14 ((2^32)^14*b^15) (by decide)
    (fun L limit => scale_after E xs nd all hn (fun {_ _} => sym) ir minimum g L limit b larger)
  refine ⟨e,m+1,a,small,?_,family_of_each E xs nd all (fun {_ _} => sym) ir each⟩
  rw [Nat.mul_right_comm 4000, Nat.mul_pow (4000*_)]
  rwa [Nat.mul_assoc]

end StageZero.Pack

end


/-! ## LogWindow -/
section

/-! A logarithmic bound obtained by retaining a small rate increment
until the whole remaining graph can be covered at once. -/
namespace StageZero.Last
open Low (T Range k_gt k_next)
variable {V : Type} {E : V → V → Prop} {xs : List V}
set_option maxHeartbeats 2400000

def Band (E : V → V → Prop) (i : Nat) : Prop :=
  Cycle E 2048 ∨ Range E (2^14) (2^17) ∨
    ∃ j, j ≤ i ∧ Range E (2^(18+4*j)) (2^(21+6*j))

theorem core (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (minimum : ∀ v, 2 ≤ degree F v) (cost : 1000*sumN xs (fun v => 3 - degree F v) ≤ xs.length)
    (g : High E 52) (i b : Nat) (upper : xs.length < 2^b)
    (big : 25000*(3*b+10) ≤ T (i+3)) : Band E i := by
  apply Classical.byContradiction
  intro no
  have base : Small.Ready (Path.simpleRadius F xs all) 2 := by
    apply Classical.byContradiction
    intro fail
    apply no
    right; left
    intro q lo hi even
    apply Classical.byContradiction
    intro absent
    apply fail
    apply Small.second F nd all g (fun c => no (Or.inl c)) (Nat.lt_of_lt_of_le (by decide) lo) lo _ even absent
    exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) hi) (by decide)
  have done (j : Nat) (le : j ≤ i+1) : Small.Ready (Path.simpleRadius F xs all) (j+2) := by
    induction j with
    | zero => exact base
    | succ j ih =>
      apply Classical.byContradiction
      intro fail
      apply no
      right; right; refine ⟨j,by omega,?_⟩
      intro q lo hi even
      apply Classical.byContradiction
      intro absent
      apply fail
      apply Small.later F nd all (by omega) (ih (by omega)) (Nat.lt_of_lt_of_le (k_gt (j+2)) lo)
        (Nat.le_trans (k_next (j+2)) lo) _ even absent
      refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) hi) ?_
      change 2^4*2^(21+6*j)*2^(21+6*j) ≤ 2^(46+12*j)
      rw [← Nat.pow_add,← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  exact impossible F nd all hn minimum cost g (fun c => no (Or.inl c))
    i b (done (i+1) (Nat.le_refl _)) upper big

theorem explicit_windows (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (cost : 1000*Prune.deficit E xs ≤ xs.length) (g : High E 52)
    (i b : Nat) (upper : xs.length < 2^b)
    (big : 25000*(3*b+10) ≤ T (i+3)) : Band E i := by
  let F := Frame.ofList (E := E) xs all (fun {_ _} => sym) ir
  have he : sumN xs (fun v => 3-degree F v) = Prune.deficit E xs := by
    apply sn_congr
    intro x _
    rw [Prune.degree_eq F nd all x]
  obtain ⟨W,G,B,ys,d,f,p,len,_,m,t,y,lift⟩ := Prune.prune_at F xs nd all hn g
    (c := 1000) (by decide) (by rw [he]; exact cost)
  rcases core B d f p m t y i b (Nat.lt_of_le_of_lt len upper) big with c | w | ⟨j,le,w⟩
  · exact Or.inl (lift _ c)
  · exact Or.inr (Or.inl (fun k a b e => lift k (w k a b e)))
  · exact Or.inr (Or.inr ⟨j,le,fun k a b e => lift k (w k a b e)⟩)

theorem power (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (cost : 1000*Prune.deficit E xs ≤ xs.length) (g : High E 52)
    (b : Nat) (upper : xs.length < 2^b) :
    ∃ e : Nat, 11 ≤ e ∧ 2^e ≤ 1266205*b ∧ Cycle E (2^e) := by
  have hb : 4 ≤ b := by
    apply Nat.le_of_not_lt
    intro h
    obtain ⟨e,he,c⟩ := Small.power E xs nd all hn (fun {_ _} => sym) ir cost g
    have le := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show b ≤ e by omega))
      (Pack.contained xs all c)
    omega
  obtain ⟨i,fit,big⟩ := select_sharp b hb
  change 2^(14+4*(i+1)) ≤ 1266205*b at fit
  rw [show 14+4*(i+1) = 18+4*i by omega] at fit
  rcases explicit_windows E xs nd all hn (fun {_ _} => sym) ir cost g i b upper big with
    c | w | ⟨j,le,w⟩
  · exact ⟨11,by decide,by change 2048 ≤ _; omega,c⟩
  · exact ⟨14,by decide,by change 16384 ≤ _; omega,
      w _ (Nat.le_refl _) (by decide) (by decide)⟩
  · refine ⟨18+4*j,by omega,Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) fit,
      w _ (Nat.le_refl _) (Nat.pow_le_pow_right (by decide) (by omega)) ?_⟩
    rw [show 18+4*j=17+4*j+1 by omega,Nat.pow_succ',Nat.mul_mod_right]

end StageZero.Last

end


/-! ## LogPack -/
section

namespace StageZero.Pack
variable {V : Type}

/-- Equal-length edge-disjoint cycles. At maximum degree three they
are vertex-disjoint as well. Both length and count use the binary digit
count of the order, with no external order parameter. -/
theorem many_log (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v) (g : High E 52) :
    ∃ e m : Nat, 11 ≤ e ∧ 2^e ≤ 1266205*(xs.length.log2+1) ∧
      xs.length < 5064820000*(xs.length.log2+1)*m ∧ Family E xs (2^e) m := by
  let b := xs.length.log2+1
  have each (L : List (V × V)) (limit : 2000*L.length ≤ xs.length) :
      ∃ e : Nat, 11 ≤ e ∧ (2^e)^1 ≤ 1266205*b ∧ Cycle (erase E L) (2^e) := by
    have empty : Prune.deficit E xs = 0 := by
      refine Eq.trans ?_ (sn_zero xs)
      apply sn_congr
      exact fun v _ => Nat.sub_eq_zero_of_le (minimum v)
    have cost : 1000*Prune.deficit (erase E L) xs ≤ xs.length := by
      have := deficit E xs nd L
      omega
    have high : High (erase E L) 52 := fun d hd c => g d hd (lift_cycle (fun _ _ h => h.1) c)
    simp only [Nat.pow_one]
    exact Last.power (erase E L) xs nd all hn (fun {_ _} a => ⟨sym a.1,a.2.2,a.2.1⟩)
      (fun v a => ir v a.1) cost high b Nat.lt_log2_self
  obtain ⟨e,m,a,s,c,h⟩ := robust_same E xs all 11 1 _ (by decide) each
  simp only [Nat.pow_one] at s c
  refine ⟨e,m+1,a,s,?_,family_of_each E xs nd all (fun {_ _} => sym) ir h⟩
  rw [show 5064820000 = 4000*1266205 by decide]
  exact Nat.lt_of_lt_of_eq c (by unfold b; ac_rfl)

end StageZero.Pack

end


/-! ## RawLog -/
section

/-! The final two types use only standard Lean operations. -/
namespace RawLog
open StageZero
set_option exponentiation.threshold 70000
set_option maxHeartbeats 2500000

theorem power (n : Nat) (A : Fin n → Fin n → Bool)
    (nonempty : 0 < n)
    (symmetric : ∀ u v, A u v = A v u)
    (loopless : ∀ v, A v v = false)
    (cost : 1000*((List.finRange n).map (fun v =>
      3 - ((List.finRange n).filter (A v)).length)).sum ≤ n)
    (girth : ∀ d : Nat, 3 ≤ d → d ≤ 52 →
      ¬ ∃ f : Fin d → Fin n, (∀ a b, f a = f b → a = b) ∧
        ∀ a b : Fin d, b.val = (a.val+1)%d → A (f a) (f b) = true) :
    ∃ e : Nat, 11 ≤ e ∧ 2^e ≤ 1266205*(n.log2+1) ∧ ∃ f : Fin (2^e) → Fin n, (∀ a c, f a = f c → a = c) ∧
      ∀ a c : Fin (2^e), c.val = (a.val+1)%(2^e) → A (f a) (f c) = true := by
  have high : ∀ d, 3 ≤ d → d ≤ 52 → ¬StageZero.MatrixGraph.Polygon A d := by
    rintro d hd hu ⟨f,inj,adj⟩
    apply girth d hd hu
    refine ⟨f,inj,fun a b e => ?_⟩
    rw [show b = StageZero.MatrixGraph.next a from Fin.ext e]
    exact adj a
  let E (i j : Fin n) := A i j = true
  have irr (v) : ¬ E v v := by simp [E,loopless]
  have s {u v} (h : E u v) : E v u := (symmetric v u).trans h
  have g : High E 52 := fun d hd c => high d c.1 hd ((MatrixGraph.polygon_iff A c.1).mpr c)
  have budget : 1000 * Prune.deficit E (List.finRange n) ≤ (List.finRange n).length := by
    unfold E Prune.deficit
    simp only [MatrixGraph.count,List.length_finRange,sumN]
    exact cost
  obtain ⟨e,he,bound,cy⟩ := Last.power E (List.finRange n) (MatrixGraph.nodup n)
    MatrixGraph.cover (by simpa using nonempty) (fun {_ _} => s) irr budget g (n.log2+1) (by rw [List.length_finRange]; exact Nat.lt_log2_self)
  obtain ⟨f,inj,adj⟩ := (StageZero.MatrixGraph.polygon_iff A cy.1).mpr cy
  refine ⟨e,he,bound,f,inj,fun a b h => ?_⟩
  rw [show b = StageZero.MatrixGraph.next a from Fin.ext h]
  exact adj a

private theorem three {n : Nat} {a b c : Fin n} {l : List (Fin n)}
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) : 3 ≤ l.length := by
  match l with
  | [] => simp at ha
  | [x] =>
    simp only [List.mem_singleton] at ha hb
    exact False.elim (ab (ha.trans hb.symm))
  | [x,y] =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb hc
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      rcases hc with rfl|rfl <;> contradiction
  | _ :: _ :: _ :: _ => simp

theorem packing (n : Nat) (A : Fin n → Fin n → Bool)
    (nonempty : 0 < n)
    (symmetric : ∀ u v, A u v = A v u)
    (loopless : ∀ v, A v v = false)
    (degree : ∀ v, ∃ a b c, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      A v a = true ∧ A v b = true ∧ A v c = true)
    (girth : ∀ d : Nat, 3 ≤ d → d ≤ 52 →
      ¬ ∃ f : Fin d → Fin n, (∀ a b, f a = f b → a = b) ∧
        ∀ a b : Fin d, b.val = (a.val+1)%d → A (f a) (f b) = true) :
    ∃ e m : Nat, 11 ≤ e ∧ 2^e ≤ 1266205*(n.log2+1) ∧
      n < 5064820000*(n.log2+1)*m ∧
      ∃ F : Nat → Nat → Fin n,
        (∀ i, i < m →
          (∀ a, a < 2^e → A (F i a) (F i (a+1)) = true) ∧
          F i 0 = F i (2^e) ∧
          ∀ a b, a < b → b < 2^e → F i a ≠ F i b) ∧
        (∀ i j, i ≠ j → i < m → j < m → ∀ a b, a < 2^e → b < 2^e →
          ¬ ((F i a = F j b ∧ F i (a+1) = F j (b+1)) ∨
             (F i a = F j (b+1) ∧ F i (a+1) = F j b))) ∧
        ((∀ v, ((List.finRange n).filter (A v)).length ≤ 3) →
          ∀ i j, i ≠ j → i < m → j < m → ∀ a b, a < 2^e → b < 2^e → F i a ≠ F j b) := by
  have count (v : Fin n) : 3 ≤ ((List.finRange n).filter (A v)).length := by
    obtain ⟨a,b,c,ab,bc,ca,va,vb,vc⟩ := degree v
    exact three ab bc ca
      (List.mem_filter.mpr ⟨StageZero.MatrixGraph.cover a,va⟩)
      (List.mem_filter.mpr ⟨StageZero.MatrixGraph.cover b,vb⟩)
      (List.mem_filter.mpr ⟨StageZero.MatrixGraph.cover c,vc⟩)
  have high : ∀ d, 3 ≤ d → d ≤ 52 → ¬StageZero.MatrixGraph.Polygon A d := by
    rintro d hd hu ⟨f,inj,adj⟩
    apply girth d hd hu
    refine ⟨f,inj,fun a b e => ?_⟩
    rw [show b = StageZero.MatrixGraph.next a from Fin.ext e]
    exact adj a
  let E (i j : Fin n) := A i j = true
  have irr (v) : ¬ E v v := by simp [E,loopless]
  have s {u v} (h : E u v) : E v u := (symmetric v u).trans h
  have g : StageZero.High E 52 := fun d hd p =>
    high d p.1 hd ((StageZero.MatrixGraph.polygon_iff A p.1).mpr p)
  obtain ⟨e,m,p,b,num,F,ok,sep,vert⟩ := StageZero.Pack.many_log E (List.finRange n)
    (StageZero.MatrixGraph.nodup n) StageZero.MatrixGraph.cover (by simpa using nonempty)
    (fun {_ _} => s) irr (by
      intro v; unfold E; rw [StageZero.MatrixGraph.count A]; exact count v) g
  rw [List.length_finRange] at b num
  refine ⟨e,m,p,b,num,F,fun i hi => (ok i hi).2,sep,?_⟩
  intro sub
  apply vert
  intro v
  unfold E
  rw [MatrixGraph.count A]
  exact sub v

end RawLog

end


/-! ## ReadCheck -/
section

namespace Reader

private theorem unfolded {n : Nat} {g : Edges n} (h : high g 52) :
    ∀ d, 3 ≤ d → d ≤ 52 →
      ¬ ∃ f : Fin d → Fin n, (∀ a b, f a = f b → a = b) ∧
        ∀ a b : Fin d, b.val = (a.val+1)%d → g (f a) (f b) = true := by
  rintro k lo hi ⟨f,inj,follow⟩
  exact h k lo hi ⟨f,inj,fun p => follow p (step p) rfl⟩

theorem deficit_check : Deficit 52 := by
  intro n g pos sym irr cost highg
  obtain ⟨e,lo,hi,f,inj,follow⟩ := RawLog.power n g pos sym irr cost (unfolded highg)
  exact ⟨e,lo,hi,f,inj,fun p => follow p (step p) rfl⟩

private theorem wrap {n k : Nat} (f : Nat → Fin n) (h : f 0 = f k) (p : Fin k) :
    f (step p).val = f (p.val+1) := by
  change f ((p.val+1)%k) = _
  by_cases last : p.val+1=k
  · rw [last,Nat.mod_self,h]
  · rw [Nat.mod_eq_of_lt (by omega : p.val+1<k)]

theorem family_check : Family 52 := by
  intro n g pos sym irr degree highg
  obtain ⟨e,m,lo,hi,count,F,onRing,separate,cubic⟩ :=
    RawLog.packing n g pos sym irr degree (unfolded highg)
  have positive : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro zero
    have z : m = 0 := by omega
    rw [z,Nat.mul_zero] at count
    omega
  let f : Fin m → Fin (2^e) → Fin n := fun i p => F i.val p.val
  refine ⟨e,m,lo,hi,positive,count,f,?_,?_,?_⟩
  · intro i
    obtain ⟨go,back,inj⟩ := onRing i.val i.isLt
    constructor
    · intro p q eq
      change F i.val p.val = F i.val q.val at eq
      rcases Nat.lt_trichotomy p.val q.val with h|h|h
      · exact False.elim (inj _ _ h q.isLt eq)
      · exact Fin.ext h
      · exact False.elim (inj _ _ h p.isLt eq.symm)
    · intro p
      unfold f
      rw [wrap _ back p]
      exact go p.val p.isLt
  · intro i j diff p q
    unfold f
    rw [wrap _ (onRing i.val i.isLt).2.1 p,wrap _ (onRing j.val j.isLt).2.1 q]
    exact separate _ _ (fun h => diff (Fin.ext h)) i.isLt j.isLt _ _ p.isLt q.isLt
  · intro maxdeg i j diff p q
    exact cubic maxdeg _ _ (fun h => diff (Fin.ext h)) i.isLt j.isLt _ _ p.isLt q.isLt

end Reader

end


/-! ## AuditCommon -/
section

namespace ListForm
variable {n k : Nat} {A : Graph n}

theorem succ_mod (i : Fin k) : (successor k i).val = (i.val+1)%k := by
  unfold successor
  split
  · next h => exact (Nat.mod_eq_of_lt h).symm
  · rw [show i.val+1 = k by omega,Nat.mod_self]

theorem ofFn_cycle (f : Fin k → Fin n)
    (inj : ∀ i j, i.val < j.val → f i ≠ f j)
    (adj : ∀ i, A (f i) (f (successor k i)) = true) :
    circuit A (List.ofFn f) := by
  constructor
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    rw [List.getElem_ofFn,List.getElem_ofFn]
    exact inj _ _ lt
  · intro i
    rw [List.get_eq_getElem,List.get_eq_getElem,List.getElem_ofFn,List.getElem_ofFn]
    have len : (List.ofFn f).length = k := List.length_ofFn
    have ik : i.val < k := by omega
    apply Eq.trans _ (adj ⟨i.val,ik⟩)
    apply congrArg (fun x => A (f ⟨i.val,ik⟩) (f x))
    apply Fin.ext
    change (successor _ i).val = (successor k _).val
    rw [succ_mod,succ_mod]
    exact congrArg (fun d => (i.val+1)%d) len

theorem convert (f : Fin k → Fin n)
    (inj : ∀ a b, f a = f b → a = b)
    (adj : ∀ a b : Fin k, b.val = (a.val+1)%k → A (f a) (f b) = true) :
    circuit A (List.ofFn f) :=
  ofFn_cycle _ (fun _ _ h e => Nat.ne_of_lt h (congrArg Fin.val (inj _ _ e)))
    (fun i => adj i _ (succ_mod i))

theorem high_raw (h : high A) :
    ∀ d : Nat, 3 ≤ d → d ≤ 52 →
      ¬ ∃ f : Fin d → Fin n, (∀ a b, f a = f b → a = b) ∧
        ∀ a b : Fin d, b.val = (a.val+1)%d → A (f a) (f b) = true := by
  rintro d lo hi ⟨f,inj,adj⟩
  have c := h _ (convert f inj adj)
  rw [List.length_ofFn] at c
  exact Nat.not_le_of_gt (c lo) hi

theorem neighbors (h : ∀ v, 3 ≤ degree A v) (v : Fin n) :
    ∃ a b c, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ A v a = true ∧ A v b = true ∧ A v c = true := by
  let L := (List.finRange n).filter (A v)
  have nd : (List.finRange n).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    rw [List.getElem_finRange,List.getElem_finRange]
    exact fun e => Nat.ne_of_lt lt (congrArg Fin.val e)
  have pairwise : L.Nodup := List.Pairwise.filter _ nd
  have diff := List.pairwise_iff_getElem.mp pairwise
  have size : 3 ≤ L.length := h v
  have valid (i : Nat) (hi : i < L.length) : A v L[i] = true :=
    (List.mem_filter.mp (List.getElem_mem hi)).2
  refine ⟨L[0],L[1],L[2],diff 0 1 _ _ (by decide),diff 1 2 _ _ (by decide),
    Ne.symm (diff 0 2 _ _ (by decide)),valid 0 _,valid 1 _,valid 2 _⟩

theorem pair_eq {u v x y : Fin n} (h : pair u v = pair x y) :
    ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) := by
  simp only [pair,Nat.min_def,Nat.max_def,Prod.mk.injEq] at h
  simp only [Fin.ext_iff]
  split at h <;> split at h <;> omega

def points (k : Nat) (w : Nat → Fin n) := List.ofFn (fun p : Fin k => w p.val)

theorem step_raw (w : Nat → Fin n) (close : w 0 = w k)
    {d : Nat} (len : d = k) (i : Fin d) :
    w (successor d i).val = w (i.val+1) := by
  subst d
  unfold successor
  split
  · rfl
  · rw [show i.val+1 = k by omega]
    exact close

theorem points_edge (w : Nat → Fin n) (close : w 0 = w k)
    {p : Nat × Nat} (h : p ∈ edges (points k w)) :
    ∃ i, i < k ∧ pair (w i) (w (i+1)) = p := by
  obtain ⟨i,he⟩ := List.mem_ofFn.mp h
  have len : (points k w).length = k := List.length_ofFn
  refine ⟨i.val,by omega,?_⟩
  simp only [points,List.get_eq_getElem,List.getElem_ofFn] at he
  rw [← step_raw w close len i]
  exact he
end ListForm

end


/-! ## AuditLog -/
section

namespace ListForm
theorem robust : budget := by
  rintro n A ⟨pos,ir,sym⟩ h bill
  obtain ⟨e,he,hi,f,inj,adj⟩ := RawLog.power n A pos sym ir
    (by unfold degree at bill; omega) (high_raw h)
  refine ⟨_,convert f inj adj,e,he,List.length_ofFn,?_⟩
  rwa [List.length_ofFn]

theorem family : packing := by
  rintro n A ⟨pos,ir,sym⟩ h deg
  obtain ⟨e,m,he,hi,num,F,real,sep,dis⟩ :=
    RawLog.packing n A pos sym ir (neighbors deg) (high_raw h)
  have size : count n ≤ m := by
    unfold count
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    rwa [Nat.mul_comm m]
  have valid (i : Fin (count n)) : i.val < m := Nat.lt_of_lt_of_le i.isLt size
  refine ⟨e,fun i => points (2^e) (F i.val),he,hi,?_,?_,?_⟩
  · intro i
    obtain ⟨walk,close,inj⟩ := real _ (valid i)
    refine ⟨ofFn_cycle _ (fun _ j lt => inj _ _ lt j.isLt) ?_,List.length_ofFn⟩
    intro p
    rw [step_raw _ close rfl p]
    exact walk _ p.isLt
  · intro i j ne p hp hq
    obtain ⟨u,hu,ep⟩ := points_edge _ (real _ (valid i)).2.1 hp
    obtain ⟨v,hv,eq⟩ := points_edge _ (real _ (valid j)).2.1 hq
    exact sep _ _ (fun e => ne (Fin.ext e)) (valid i) (valid j) _ _ hu hv (pair_eq (ep.trans eq.symm))
  · intro cubic i j ne v hv hv'
    obtain ⟨a,ea⟩ := List.mem_ofFn.mp hv
    obtain ⟨b,eb⟩ := List.mem_ofFn.mp hv'
    exact dis (fun v => Nat.le_of_eq (cubic v)) _ _ (fun e => ne (Fin.ext e))
      (valid i) (valid j) _ _ a.isLt b.isLt (ea.trans eb.symm)


end ListForm

end


/-! ## SameShort -/
section

/- A finite consequence of the deletion estimate. No girth hypothesis.
   Instead of grouping one existing packing by length, choose a separate
   deletion list at each allowed length and combine the lists. -/
namespace StageZero.Pack.Sophie
variable {V : Type}

def shortList : List Nat :=
  (List.range 53).filter (fun k => decide
    (3 ≤ k ∧ k ≠ 4 ∧ k ≠ 8 ∧ k ≠ 16 ∧ k ≠ 32))

theorem total : shortList.sum = 1315 := by decide +kernel
theorem member (k : Nat) : k ∈ shortList ↔
    3 ≤ k ∧ k ≤ 52 ∧ k ≠ 4 ∧ k ≠ 8 ∧ k ≠ 16 ∧ k ≠ 32 := by
  simp only [shortList,List.mem_filter,List.mem_range,decide_eq_true_eq]
  omega

private theorem combine (E : V → V → Prop) (m : Nat) (ks : List Nat)
    (pick : ∀ k, k ∈ ks → ∃ L : List (V × V), L.length ≤ k*m ∧ ¬ Cycle (erase E L) k) :
    ∃ L : List (V × V), L.length ≤ ks.sum*m ∧
      ∀ k, k ∈ ks → ¬ Cycle (erase E L) k := by
  have mono (k : Nat) (L R : List (V × V)) (sub : L ⊆ R)
      (no : ¬ Cycle (erase E L) k) (yes : Cycle (erase E R) k) : False :=
    no (lift_cycle (fun _ _ h => ⟨h.1,fun hx => h.2.1 (sub hx),fun hx => h.2.2 (sub hx)⟩) yes)
  induction ks with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons k ks ih =>
    obtain ⟨L,lo,bad⟩ := pick k List.mem_cons_self
    obtain ⟨R,hi,fail⟩ := ih (fun t h => pick t (List.mem_cons_of_mem k h))
    refine ⟨L++R,?_,?_⟩
    · rw [List.length_append,List.sum_cons,Nat.add_mul]
      exact Nat.add_le_add lo hi
    · intro t ht
      rcases List.mem_cons.mp ht with e|h
      · subst t
        exact mono k L _ (fun _ a => List.mem_append.mpr (Or.inl a)) bad
      · exact mono t R _ (fun _ a => List.mem_append.mpr (Or.inr a)) (fail t h)

theorem dichotomy (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v) :
    (∃ e : Nat, 2 ≤ e ∧ 2^e ≤ 1266205*(xs.length.log2+1) ∧ Cycle E (2^e)) ∨
    (∃ k : Nat, 3 ≤ k ∧ k ≤ 52 ∧ k ≠ 4 ∧ k ≠ 8 ∧ k ≠ 16 ∧ k ≠ 32 ∧
      Family E xs k (xs.length/2630000+1)) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro noPower
  let m := xs.length/2630000
  have hits (L : List (V × V)) (limit : 2000*L.length ≤ xs.length) :
      ∃ k, k ∈ shortList ∧ Cycle (erase E L) k := by
    apply Classical.byContradiction
    intro none
    have high : High (erase E L) 52 := by
      intro k hk c
      have low := c.1
      have yes : Cycle E k := lift_cycle (fun _ _ h => h.1) c
      have no (e : Nat) (h : 2 ≤ e) (eq : k = 2^e) : False := by
        subst k
        exact noPower ⟨e,h,by omega,yes⟩
      exact none ⟨k,(member k).mpr ⟨low,hk,no 2 (by decide),no 3 (by decide),
        no 4 (by decide),no 5 (by decide)⟩,c⟩
    have empty : Prune.deficit E xs = 0 := by
      refine Eq.trans ?_ (sn_zero xs)
      apply sn_congr
      exact fun v _ => Nat.sub_eq_zero_of_le (minimum v)
    have bill : 1000*Prune.deficit (erase E L) xs ≤ xs.length := by
      have := deficit E xs nd L
      omega
    obtain ⟨e,lo,hi,c⟩ := Last.power (erase E L) xs nd all hn
      (fun {_ _} a => ⟨sym a.1,a.2.2,a.2.1⟩) (fun v a => ir v a.1) bill high
      (xs.length.log2+1) Nat.lt_log2_self
    exact noPower ⟨e,by omega,hi,lift_cycle (fun _ _ a => a.1) c⟩
  apply Classical.byContradiction
  intro bad
  have pick (k : Nat) (hk : k ∈ shortList) :
      ∃ L : List (V × V), L.length ≤ k*m ∧ ¬ Cycle (erase E L) k := by
    apply Classical.byContradiction
    intro impossible
    obtain ⟨lo,hi,a,b,c,d⟩ := (member k).mp hk
    apply bad
    refine ⟨k,lo,hi,a,b,c,d,family_of_each E xs nd all (fun {_ _} => sym) ir ?_⟩
    intro L h
    exact Classical.byContradiction (fun H => impossible ⟨L,h,H⟩)
  obtain ⟨L,len,kill⟩ := combine E m shortList pick
  rw [total] at len
  obtain ⟨k,mem,c⟩ := hits L (by unfold m at len; omega)
  exact kill k mem c
end StageZero.Pack.Sophie

end


#print axioms RawLog.power
#print axioms RawLog.packing
#print axioms ListForm.robust
#print axioms ListForm.family
#print axioms Reader.deficit_check
#print axioms Reader.family_check
#print axioms StageZero.Pack.Sophie.dichotomy
