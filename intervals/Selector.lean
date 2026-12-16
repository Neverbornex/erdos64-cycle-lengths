import FlexibleWindow
import Examples

/-!
One resilient interval, fixed before the adversary chooses any deletions.
The two specializations use the very same interval.
Private companion to HighGirth.lean. No external graph theory library.
-/
namespace StageZero.Selector
open Pack
variable {V : Type}

def left : Nat → Nat
  | 0 => 2048
  | 1 => 2^14
  | j+2 => 2^(18+4*j)

def width : Nat → Nat
  | 0 => 1
  | 1 => 8
  | j+2 => 2^(3+2*j)

def eligible (j k : Nat) := left j ≤ k ∧ k ≤ left j * width j ∧ k%2=0

def limit (n : Nat) := 1266205*(n.log2+1)

theorem left_pos (j : Nat) : 0 < left j := by
  match j with
  | 0 => decide
  | 1 => decide
  | i+2 => exact Nat.pow_pos (by decide)

theorem left_double (j : Nat) : 2*left j ≤ left (j+1) := by
  match j with
  | 0 => decide
  | 1 => decide
  | i+2 =>
    change 2*2^(18+4*i) ≤ 2^(18+4*(i+1))
    rw [← Nat.pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem width_mono (i j : Nat) (h : i ≤ j) : width i ≤ width j := by
  have step (k : Nat) : width k ≤ width (k+1) := by
    match k with
    | 0 => decide
    | 1 => decide
    | r+2 =>
      change 2^(3+2*r) ≤ 2^(3+2*(r+1))
      exact Nat.pow_le_pow_right (by decide) (by omega)
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (step _)

theorem left_mono (i j : Nat) (h : i ≤ j) : left i ≤ left j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) (left_double _))

/-- A set of local obstructions of relative cost A/B can be united
at relative cost 2A/B, since consecutive left endpoints at least double. -/
private theorem collect {X : Type} (A B : Nat) (P : Nat → List X → Prop)
    (mono : ∀ j L R, L ⊆ R → P j L → P j R)
    (i : Nat) (pick : ∀ j, j ≤ i → ∃ L : List X, B*L.length ≤ A*left j ∧ P j L) :
    ∃ L : List X, B*L.length ≤ 2*(A*left i) ∧ ∀ j, j ≤ i → P j L := by
  induction i with
  | zero =>
    obtain ⟨L,h,p⟩ := pick 0 (Nat.le_refl _)
    exact ⟨L,by omega,fun j hj => by rw [show j=0 by omega]; exact p⟩
  | succ i ih =>
    obtain ⟨L,h,p⟩ := ih (fun j hj => pick j (by omega))
    obtain ⟨R,r,q⟩ := pick (i+1) (Nat.le_refl _)
    refine ⟨L++R,?_,?_⟩
    · rw [List.length_append,Nat.mul_add]
      have u := Nat.mul_le_mul_left A (left_double i)
      rw [Nat.mul_left_comm A 2] at u
      omega
    · intro j hj
      rcases Nat.eq_or_lt_of_le hj with eq|lt
      · subst j
        exact mono _ R _ (fun _ x => List.mem_append.mpr (Or.inr x)) q
      exact mono _ L _ (fun _ x => List.mem_append.mpr (Or.inl x)) (p j (by omega))

private theorem somewhere {E : V → V → Prop} {i : Nat} (h : Last.Band E i) :
    ∃ j, j ≤ i+2 ∧ ∀ k, eligible j k → Cycle E k := by
  rcases h with c|c|⟨j,hj,c⟩
  · refine ⟨0,by omega,?_⟩
    rintro k ⟨lo,hi,_⟩
    change 2048 ≤ k at lo
    change k ≤ 2048*1 at hi
    rwa [show k=2048 by omega]
  · exact ⟨1,by omega,fun k t => c k t.1 t.2.1 t.2.2⟩
  refine ⟨j+2,by omega,?_⟩
  rintro k ⟨lo,hi,ev⟩
  change k ≤ 2^(18+4*j)*2^(3+2*j) at hi
  rw [← Nat.pow_add,show 18+4*j+(3+2*j) = 21+6*j by omega] at hi
  exact c k lo hi ev

/-- No upper bound on degree. Index j precedes the entire deletion list. -/
theorem resilient (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v) (g : High E 52) :
    ∃ i j, left (i+2) ≤ limit xs.length ∧ j ≤ i+2 ∧
      ∀ R : List (V × V), 4000*left (i+2)*R.length ≤ xs.length*left j →
        ∀ k, eligible j k → Cycle (erase E R) k := by
  let b := xs.length.log2+1
  have ub : xs.length < 2^b := Nat.lt_log2_self
  have empty : Prune.deficit E xs = 0 := by
    refine Eq.trans ?_ (sn_zero xs)
    apply sn_congr
    exact fun v _ => Nat.sub_eq_zero_of_le (minimum v)
  have hb : 4 ≤ b := by
    obtain ⟨e,h,_,c⟩ := Last.power E xs nd all hn (fun {_ _} => sym) ir (by omega) g b ub
    have le := contained xs all c
    apply Nat.le_of_not_lt
    intro bad
    have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show b ≤ e by omega)
    omega
  obtain ⟨i,fit,big⟩ := Last.select_sharp b hb
  change 2^(14+4*(i+1)) ≤ 1266205*b at fit
  rw [show 14+4*(i+1) = 18+4*i by omega] at fit
  refine ⟨i,?_⟩
  apply Classical.byContradiction
  intro no
  let P (j : Nat) (R : List (V × V)) := ¬ ∀ k, eligible j k → Cycle (erase E R) k
  have mono : ∀ j L R, L ⊆ R → P j L → P j R := by
    intro j L R s p r
    exact p (fun k t => Flexible.lift s (r k t))
  have pick (j : Nat) (hj : j ≤ i+2) :
      ∃ R : List (V × V), 4000*left (i+2)*R.length ≤ xs.length*left j ∧ P j R := by
    apply Classical.byContradiction
    intro bad
    exact no ⟨j,fit,hj,fun R l => Classical.byContradiction (fun h => bad ⟨R,l,h⟩)⟩
  obtain ⟨R,charge,kill⟩ := collect _ _ P mono _ pick
  have pay : 2000*R.length ≤ xs.length := by
    apply Nat.le_of_mul_le_mul_right _ (left_pos (i+2))
    rw [Nat.mul_right_comm 4000,Nat.mul_assoc 4000] at charge
    rw [Nat.mul_assoc]
    omega
  have s {u v} (h : erase E R u v) : erase E R v u := ⟨sym h.1,h.2.2,h.2.1⟩
  have high : High (erase E R) 52 := fun d hd c => g d hd (lift_cycle (fun _ _ h => h.1) c)
  have bill : 1000*Prune.deficit (erase E R) xs ≤ xs.length := by
    have h := deficit E xs nd R
    omega
  obtain ⟨j,le,c⟩ := somewhere (Last.explicit_windows (erase E R) xs nd all hn
    (fun {_ _} => s) (fun x h => ir x h.1) bill high i b ub big)
  exact kill j le c

/-- Any prescribed choice in each interval can be packed. This uses one
    common index for all choices, and supports separate packings. -/
theorem selections (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v) (g : High E 52) :
    ∃ i j, left (i+2) ≤ limit xs.length ∧ j ≤ i+2 ∧
      ∀ k c, eligible j k → 0 < c → k ≤ c * left j →
        k ≤ c * left (i+2) ∧ Family E xs k (xs.length/(4000*left (i+2)*c)+1) := by
  obtain ⟨i,j,fit,hj,w⟩ := resilient E xs nd all hn (fun {_ _} => sym) ir minimum g
  refine ⟨i,j,fit,hj,?_⟩
  intro k c _e _p h
  refine ⟨Nat.le_trans h (Nat.mul_le_mul_left _ (left_mono _ _ hj)),?_⟩
  apply family_of_each E xs nd all (fun {_ _} => sym) ir
  intro R b
  refine w R ?_ k _e
  let m := xs.length/(4000*left (i+2)*c)
  calc
    _ ≤ 4000*left (i+2)*(k*m) := Nat.mul_le_mul_left _ b
    _ ≤ 4000*left (i+2)*(c*left j*m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
    _ = 4000*left (i+2)*c*m*left j := by ac_rfl
    _ ≤ xs.length*left j := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)

open Example64

def sparseSet (k : Nat) := k=2048 ∨ k=16384 ∨ ∃ m, k=2^(exponent m)

theorem sparsePick (j : Nat) : ∃ k, eligible j k ∧ sparseSet k := by
  match j with
  | 0 => exact ⟨2048,by unfold eligible; decide,Or.inl rfl⟩
  | 1 => exact ⟨16384,by unfold eligible; decide,Or.inr (Or.inl rfl)⟩
  | t+2 =>
    refine ⟨sparse t,⟨sparse_lo t,?_,sparse_even t⟩,Or.inr (Or.inr (sparse_mem t))⟩
    change sparse t ≤ 2^(18+4*t)*2^(3+2*t)
    rw [← Nat.pow_add,show 18+4*t+(3+2*t) = 21+6*t by omega]
    exact sparse_hi t

theorem fifthPick (j : Nat) :
    ∃ k, eligible j k ∧ k ≤ 16*left j ∧ ∃ m : Nat, k=2^(11+5*m) := by
  match j with
  | 0 => exact ⟨2048,by unfold eligible; decide,by decide,0,rfl⟩
  | 1 => exact ⟨65536,by unfold eligible; decide,by decide,1,rfl⟩
  | t+2 =>
    refine ⟨fifth t,⟨fifth_lo t,?_,fifth_even t⟩,fifth_cap t,fifth_mem t⟩
    change fifth t ≤ 2^(18+4*t)*2^(3+2*t)
    rw [← Nat.pow_add,show 18+4*t+(3+2*t) = 21+6*t by omega]
    exact fifth_hi t

/-- One power in a super-geometrically growing sequence. -/
def SparseResult (pack : Nat → Nat → Prop) (n : Nat) :=
  ∃ k m B : Nat, sparseSet k ∧ k ≤ B ∧ 4096*B^2 ≤ (limit n)^3 ∧ n < 4000*B*m ∧ pack k m

/-- Twice a fifth power, and still a power of two. -/
def FifthResult (pack : Nat → Nat → Prop) (n : Nat) :=
  ∃ r m : Nat, 2^(11+5*r) ≤ 16*limit n ∧ n < 64000*limit n*m ∧ pack (2^(11+5*r)) m

private theorem floor_lt (n d : Nat) (h : 0 < d) : n < d*(n/d+1) := by
  rw [Nat.mul_comm]
  exact (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self _)

theorem examples (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v) (g : High E 52) :
    SparseResult (Family E xs) xs.length ∧ FifthResult (Family E xs) xs.length := by
  obtain ⟨i,j,fit,hj,H⟩ := selections E xs nd all hn (fun {_ _} => sym) ir minimum g
  have p : 0 < 4000*left (i+2) := Nat.mul_pos (by decide) (left_pos _)
  constructor
  · obtain ⟨k,e,S⟩ := sparsePick j
    have w : 0 < width (i+2) := Nat.pow_pos (by decide)
    have kw : k ≤ width (i+2)*left j := by
      rw [Nat.mul_comm]
      exact Nat.le_trans e.2.1 (Nat.mul_le_mul_left _ (width_mono _ _ hj))
    obtain ⟨le,pack⟩ := H k _ e w kw
    refine ⟨k,_,width (i+2)*left (i+2),S,le,?_,?_,pack⟩
    · apply Nat.le_trans _ (Nat.pow_le_pow_left fit 3)
      change 4096*(2^(3+2*i)*2^(18+4*i))^2 ≤ (2^(18+4*i))^3
      rw [show 4096 = 2^12 by decide, ← Nat.pow_add, ← Nat.pow_mul, ← Nat.pow_mul,
        ← Nat.pow_add, show 12+(3+2*i+(18+4*i))*2=(18+4*i)*3 by omega]
      exact Nat.le_refl _
    · rw [show 4000*(width (i+2)*left (i+2)) = 4000*left (i+2)*width (i+2) by ac_rfl]
      exact floor_lt _ _ (Nat.mul_pos p w)
  · obtain ⟨k,e,le,r,rfl⟩ := fifthPick j
    obtain ⟨size,pack⟩ := H _ _ e (by decide : 0 < 16) le
    refine ⟨r,_,Nat.le_trans size (Nat.mul_le_mul_left _ fit),?_,pack⟩
    apply Nat.lt_of_lt_of_le (floor_lt _ _ (Nat.mul_pos p (by decide : 0 < 16)))
    apply Nat.mul_le_mul_right
    omega

open ListForm
def listPack {n : Nat} (A : Graph n) (k m : Nat) := Flexible.meets A (List.replicate m k)

theorem raw (n : Nat) (A : Graph n) (g : simple A) (highG : high A)
    (d : ∀ v, 3 ≤ ListForm.degree A v) :
    SparseResult (listPack A) n ∧ FifthResult (listPack A) n := by
  obtain ⟨pos,ir,sym⟩ := g
  let E (i j : Fin n) := A i j = true
  have irr (v) : ¬ E v v := by simp [E,ir]
  have s {u v} (h : E u v) : E v u := (sym v u).trans h
  have gh : High E 52 := by
    intro k hk c
    obtain ⟨f,inj,adj⟩ := (MatrixGraph.polygon_iff A c.1).mpr c
    refine high_raw highG k c.1 hk ⟨f,inj,?_⟩
    intro u v hv
    rw [show v=MatrixGraph.next u from Fin.ext hv]
    exact adj u
  have ch := examples E (List.finRange n) (MatrixGraph.nodup n) MatrixGraph.cover
    (by simpa using pos) (fun {_ _} => s) irr (by
      intro v; unfold E; rw [MatrixGraph.count A]; exact d v) gh
  rw [List.length_finRange] at ch
  obtain ⟨⟨k,m,B,sp,le,bd,large,pack⟩,⟨r,l,cap,pay,pack'⟩⟩ := ch
  exact ⟨⟨k,m,B,sp,le,bd,large,Flexible.interpret A _ (Flexible.copies pack)⟩,
         ⟨r,l,cap,pay,Flexible.interpret A _ (Flexible.copies pack')⟩⟩

theorem twice_fifth (r : Nat) : 2^(11+5*r) = 2*(2^(2+r))^5 := by
  rw [← Nat.pow_mul, ← Nat.pow_succ',show 11+5*r=(2+r)*5+1 by omega]

end StageZero.Selector
#print axioms StageZero.Selector.resilient
#print axioms StageZero.Selector.selections
#print axioms StageZero.Selector.examples
#print axioms StageZero.Selector.raw
#print axioms StageZero.Selector.twice_fifth
