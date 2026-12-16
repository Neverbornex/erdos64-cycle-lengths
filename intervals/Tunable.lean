import Simultaneous

/-!
An adjustable girth bound for packing every even length in [N,N^r].
Main graph theorem: StageZero.Tunable.raw.
Sharper parameter criterion: StageZero.Tunable.criterion.
-/
namespace StageZero.Tunable
open Pack Flexible Simultaneous

variable {V : Type} {h r s : Nat}
def L (s i : Nat) := 2^(26+15*i+s)
def U (h i : Nat) := 2^(511*h*(i+1)-3)

theorem step (hh : 0<h) (i : Nat) : 2048*U h i ≤ U h (i+1) := by
  unfold U
  rw [show 2048=2^11 by decide, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_succ (511*h) (i+1)]
  omega

/-- The tradeoff. Here 16 pays for the deletion cost, rounding and the
small losses at the upper endpoint. -/
def Fits (r h s : Nat) :=
  0 < r ∧ 0 < h ∧ h ≤ 2^s ∧ 2*r*(26+s)+16 ≤ 511*h

theorem room (f : Fits r h s) (i : Nat) : 4096*((L s i)^r)^2 ≤ U h i := by
  obtain ⟨_,_,_,bound⟩ := f
  unfold L U
  rw [show 4096=2^12 by decide,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have shift : 26+15*i+s ≤ (26+s)*(i+1) := by
    rw [Nat.mul_succ,Nat.add_mul]
    omega
  have b := Nat.le_trans (Nat.mul_le_mul_left (2*r) shift) (Nat.le_trans
    (Nat.le_of_eq (Nat.mul_assoc (2*r) (26+s) (i+1)).symm)
    (Nat.mul_le_mul_right (i+1) (show 2*r*(26+s) ≤ 511*h-16 by omega)))
  rw [show 2*r*(26+15*i+s) = (26+15*i+s)*r*2 by ac_rfl, Nat.sub_mul, Nat.mul_succ 16] at b
  have p := Nat.mul_le_mul_right (i+1) (show 16 ≤ 511*h by omega)
  rw [Nat.mul_succ 16] at p
  rw [← Nat.mul_assoc (26+15*i+s) r 2]
  omega

theorem ends (f : Fits r h s) (i : Nat) : L s i ≤ U h i := by
  have pos : 0 < L s i := Nat.pow_pos (by decide)
  have q : 0 < (L s i)^r := Nat.pow_pos pos
  have w := Nat.pow_le_pow_right pos (show 1 ≤ r from f.1)
  rw [Nat.pow_one] at w
  have v := Nat.pow_le_pow_right q (show 1 ≤ 2 by decide)
  rw [Nat.pow_one] at v
  have a := room f i
  omega

private theorem after (f : Fits r h s) (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v) (g : High E (2048*h))
    (D : List (V × V)) (limit : 2000*D.length ≤ xs.length) :
    ∃ i, U h i ≤ xs.length ∧ Low.Range (erase E D) (L s i) (U h i) := by
  have empty : Prune.deficit E xs = 0 := by
    refine Eq.trans ?_ (sn_zero xs)
    apply sn_congr
    exact fun v _ => Nat.sub_eq_zero_of_le (minimum v)
  have cost : 1000*Prune.deficit (erase E D) xs ≤ xs.length := by
    have := deficit E xs nd D
    omega
  have high : High (erase E D) (2048*h) := fun d hd c => g d hd
    (lift_cycle (fun _ _ t => t.1) c)
  obtain ⟨i,_,w⟩ := Scale.window_deficit f.2.1 (erase E D) xs nd all hn
    (fun {_ _} a => ⟨sym a.1,a.2.2,a.2.1⟩) (fun v a => ir v a.1) cost high
  have full : Low.Range (erase E D) (L s i) (U h i) := by
    intro k lo hi ev
    apply w k (Nat.le_trans (Scale.lower i f.2.2.1) lo) _ ev
    apply Nat.le_trans hi
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_left (511*h) (Scale.linear i)) 3
  have even : U h i % 2 = 0 := by
    have a := Nat.mul_le_mul_left (511*h) (show 1 ≤ i+1 by omega)
    have hh := f.2.1
    rw [Nat.mul_one] at a
    rw [U,show 511*h*(i+1)-3=511*h*(i+1)-4+1 by omega,Nat.pow_succ',Nat.mul_mod_right]
  exact ⟨i,contained xs all (full _ (ends f i) (Nat.le_refl _) even),full⟩

theorem stable (f : Fits r h s) (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v) (g : High E (2048*h)) :
    ∃ i, U h i ≤ xs.length ∧ ∀ R : List (V × V), 2001*R.length ≤ U h i →
      Low.Range (erase E R) (L s i) (U h i) := by
  apply Classical.byContradiction
  intro bad
  let P (i : Nat) (R : List (V × V)) :=
    ¬ (U h i ≤ xs.length ∧ Low.Range (erase E R) (L s i) (U h i))
  have mono : ∀ i R S, R ⊆ S → P i R → P i S := by
    rintro i R S sub fail ⟨le,w⟩
    exact fail ⟨le,fun k a b e => Flexible.lift sub (w k a b e)⟩
  have skip : ∀ i, xs.length < U h i → P i [] :=
    fun _ lt c => Nat.not_le_of_gt lt c.1
  have pick : ∀ i, ∃ R, 2001*R.length ≤ U h i ∧ P i R := by
    intro i
    apply Classical.byContradiction
    intro no
    have keep (R : List (V × V)) (pay : 2001*R.length ≤ U h i) :
        U h i ≤ xs.length ∧ Low.Range (erase E R) (L s i) (U h i) :=
      Classical.byContradiction (fun c => no ⟨R,pay,c⟩)
    exact bad ⟨i,(keep [] (Nat.zero_le _)).1,fun R pay => (keep R pay).2⟩
  obtain ⟨D,cap,_,fails⟩ := Simultaneous.collect (U h) (step f.2.1) xs.length P mono skip pick xs.length
  obtain ⟨i,bound,full⟩ := after f E xs nd all hn (fun {_ _} => sym) ir minimum g D cap
  have small : i < L s i := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide) (by omega))
  exact fails i (Nat.le_trans (Nat.le_of_lt small) (Nat.le_trans (ends f i) bound)) ⟨bound,full⟩

def interval (N r : Nat) := (List.range (N^r+1)).filter
  (fun k => decide (N ≤ k ∧ k%2=0))

theorem membership (N r k : Nat) :
    k ∈ interval N r ↔ N ≤ k ∧ k ≤ N^r ∧ k%2=0 := by
  simp only [interval,List.mem_filter,List.mem_range,decide_eq_true_eq]
  omega

private theorem cheap (N r : Nat) (pos : 0 < N) : (interval N r).sum ≤ 2*(N^r)^2 := by
  let a := N^r
  have bound (qs : List Nat) (w : ∀ k, k ∈ qs → k ≤ a) : qs.sum ≤ qs.length*a := by
    induction qs with
    | nil => simp
    | cons k qs ih =>
      rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add (ih (fun j t => w j (List.mem_cons_of_mem k t))) (w k List.mem_cons_self)
  have cnt : (interval N r).length ≤ a+1 := by
    unfold interval
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
  have ap : 0 < a := Nat.pow_pos pos
  apply Nat.le_trans (bound _ (fun k t => ((membership N r k).mp t).2.1))
  rw [Nat.pow_two,← Nat.mul_assoc 2]
  exact Nat.mul_le_mul_right _ (by change (interval N r).length ≤ 2*a; omega)

theorem criterion (f : Fits r h s) (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v) (g : High E (2048*h)) :
    ∃ i, U h i ≤ xs.length ∧ Requests E xs (interval (L s i) r) := by
  obtain ⟨i,cap,w⟩ := stable f E xs nd all hn (fun {_ _} => sym) ir minimum g
  refine ⟨i,cap,?_⟩
  letI : Inhabited V := ⟨xs[0]⟩
  have high := room f i
  have pos : 0 < L s i := Nat.pow_pos (by decide)
  have bill := cheap (L s i) r pos
  have bound (ks : List Nat) : fee ks ≤ ks.sum := by
    induction ks with
    | nil => exact Nat.le_refl _
    | cons k ks ih => rw [fee,List.sum_cons]; split <;> omega
  have avail (D : List (V × V)) (len : D.length ≤ fee (interval (L s i) r))
      (k : Nat) (t : k ∈ interval (L s i) r) : Cycle (erase E D) k := by
    have a := Nat.le_trans len (bound _)
    have p := Nat.pow_le_pow_right (Nat.pow_pos pos : 0 < (L s i)^r) (show 1 ≤ 2 by decide)
    rw [Nat.pow_one] at p
    obtain ⟨lo,hi,ev⟩ := (membership _ _ _).mp t
    exact w D (by omega) k lo (by omega) ev
  obtain ⟨F,real,sep⟩ := use_list E _ avail
  refine ⟨F,real,sep,?_⟩
  intro deg i j k l diff a b
  exact disjoint (E:=E) xs nd all (fun {_ _} => sym) ir deg (real i k a) (real j l b)
    (sep i j k l diff a b)

def bits (r : Nat) := r.log2+1
def blocks (r : Nat) := (r * bits r + 7)/8
def cutoff (r : Nat) := 2048 * blocks r

theorem schedule (hr : 0 < r) : Fits r (blocks r) (2*bits r) := by
  have bp : 0 < bits r := Nat.succ_pos _
  have br := Nat.mul_pos hr bp
  have u : 0 < blocks r := by unfold blocks; omega
  refine ⟨hr,u,?_,?_⟩
  · have a : r ≤ 2^(bits r) := Nat.le_of_lt Nat.lt_log2_self
    have b : bits r ≤ 2^(bits r) := Nat.le_of_lt Nat.lt_two_pow_self
    rw [Nat.mul_comm 2,Nat.pow_mul,Nat.pow_two]
    exact Nat.le_trans (show blocks r ≤ r*bits r by unfold blocks; omega) (Nat.mul_le_mul a b)
  · have q : 26+2*bits r ≤ 28*bits r := by omega
    have charge := Nat.mul_le_mul_left (2*r) q
    rw [show 2*r*(28*bits r)=56*(r*bits r) by
      rw [show 56=2*28 by decide]; ac_rfl] at charge
    unfold blocks
    omega

open ListForm
def highFor {n : Nat} (A : Graph n) (t : Nat) :=
  ∀ xs : List (Fin n), circuit A xs → 3 ≤ xs.length → t < xs.length

theorem raw_criterion (f : Fits r h s) (n : Nat) (A : Graph n)
    (g : simple A) (big : highFor A (2048*h)) (d : ∀ v, 3 ≤ ListForm.degree A v) :
    ∃ e : Nat, 26 ≤ e ∧ meets A (interval (2^e) r) := by
  obtain ⟨pos,ir,sym⟩ := g
  let E (i j : Fin n) := A i j = true
  have irr (v) : ¬ E v v := by simp [E,ir]
  have s' {u v} (a : E u v) : E v u := (sym v u).trans a
  have gh : High E (2048*h) := by
    intro k hk c
    obtain ⟨f,inj,adj⟩ := (MatrixGraph.polygon_iff A c.1).mpr c
    have cyc := ListForm.convert (A:=A) f inj (fun u v hv => by
      rw [show v=MatrixGraph.next u from Fin.ext hv]
      exact adj u)
    have t := big _ cyc
    rw [List.length_ofFn] at t
    exact Nat.not_lt_of_ge hk (t c.1)
  obtain ⟨i,_,pack⟩ := criterion f E (List.finRange n) (MatrixGraph.nodup n) MatrixGraph.cover
    (by simpa using pos) (fun {_ _} => s') irr (by
      intro v; unfold E; rw [MatrixGraph.count A]; exact d v) gh
  exact ⟨26+15*i+s,by omega,Flexible.interpret A _ pack⟩

/-- Any power r ≥ 1 is admissible with an explicit O(r log(2r)) girth threshold. -/
theorem raw (r : Nat) (hr : 0 < r) (n : Nat) (A : Graph n)
    (g : simple A) (big : highFor A (2048*((r*(r.log2+1)+7)/8)))
    (d : ∀ v, 3 ≤ ListForm.degree A v) :
    ∃ e : Nat, 26 ≤ e ∧ meets A (interval (2^e) r) :=
  raw_criterion (schedule hr) n A g big d

theorem at_2048 : Fits 9 1 0 := by unfold Fits; decide
theorem at_65536 : Fits 263 32 5 := by unfold Fits; decide

end StageZero.Tunable
#print axioms StageZero.Tunable.stable
#print axioms StageZero.Tunable.criterion
#print axioms StageZero.Tunable.schedule
#print axioms StageZero.Tunable.raw_criterion
#print axioms StageZero.Tunable.raw
