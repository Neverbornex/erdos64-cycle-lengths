import FlexibleWindow

/-!
Private follow-up. An entire interval and a long run of powers can
be requested at the same time, with all cycles edge-disjoint.
No previous spectral manuscript is an assumption.
-/
namespace StageZero.Simultaneous
set_option exponentiation.threshold 264
open Pack Flexible
variable {V : Type}

def low (i : Nat) := 2^(31+15*i)
def top (i : Nat) := 2^(16349+16352*i)

theorem jump (i : Nat) : 2048*top i ≤ top (i+1) := by
  unfold top
  rw [show 2048 = 2^11 by decide,← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega

/-- Only charge an interval when it fits in the graph. All earlier
charges combined use at most a 1/2048 fraction of the next top. -/
theorem collect {X : Type} (top : Nat → Nat) (jump : ∀ i, 2048*top i ≤ top (i+1))
    (n : Nat) (P : Nat → List X → Prop)
    (mono : ∀ i L R, L ⊆ R → P i L → P i R)
    (skip : ∀ i, n < top i → P i [])
    (pick : ∀ i, ∃ R : List X, 2001*R.length ≤ top i ∧ P i R)
    (i : Nat) :
    ∃ R : List X, 2000*R.length ≤ n ∧ 2000*R.length ≤ top i ∧ ∀ j, j ≤ i → P j R := by
  induction i with
  | zero =>
    by_cases h : top 0 ≤ n
    · obtain ⟨R,r,p⟩ := pick 0
      exact ⟨R,by omega,by omega,fun j hj => by rw [show j=0 by omega]; exact p⟩
    · exact ⟨[],Nat.zero_le _,Nat.zero_le _,fun j hj => by
        rw [show j=0 by omega]; exact skip _ (by omega)⟩
  | succ i ih =>
    obtain ⟨L,c,l,h⟩ := ih
    have up := jump i
    by_cases fits : top (i+1) ≤ n
    · obtain ⟨R,r,p⟩ := pick (i+1)
      have cap : 2000*(L++R).length ≤ top (i+1) := by rw [List.length_append]; omega
      refine ⟨L++R,Nat.le_trans cap fits,cap,?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with eq|lt
      · subst j
        exact mono _ R _ (fun _ x => List.mem_append.mpr (Or.inr x)) p
      exact mono _ L _ (fun _ x => List.mem_append.mpr (Or.inl x)) (h j (by omega))
    refine ⟨L,c,by omega,?_⟩
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with eq|lt
    · subst j
      exact mono _ [] _ (by simp) (skip _ (by omega))
    exact h j (by omega)

/-- Fix the interval first. Every deletion of up to floor(top/2001) edges
leaves the entire collection of even lengths available. -/
theorem robust_window (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v) (g : High E 65536) :
    ∃ i, top i ≤ xs.length ∧ ∀ L : List (V × V), 2001*L.length ≤ top i →
      Low.Range (erase E L) (low i) (top i) := by
  have eq (i : Nat) : 2^(16352*(i+1)-3) = top i := by
    unfold top
    rw [show 16352*(i+1)-3 = 16349+16352*i by omega]
  apply Classical.byContradiction
  intro bad
  let P (i : Nat) (L : List (V × V)) := ¬ Complete (erase E L) xs.length i
  have mono : ∀ i L R, L ⊆ R → P i L → P i R := by
    rintro i L R sub fail ⟨l,h,w⟩
    exact fail ⟨l,h,fun k a b e => Flexible.lift sub (w k a b e)⟩
  have skip : ∀ i, xs.length < top i → P i [] := by
    intro i small c
    have t := c.2.1
    rw [eq] at t
    omega
  have pick : ∀ i, ∃ R, 2001*R.length ≤ top i ∧ P i R := by
    intro i
    apply Classical.byContradiction
    intro no
    have keep (L : List (V × V)) (h : 2001*L.length ≤ top i) :
        Complete (erase E L) xs.length i :=
      Classical.byContradiction (fun c => no ⟨L,h,c⟩)
    have bound := (keep [] (Nat.zero_le _)).2.1
    rw [eq] at bound
    apply bad
    refine ⟨i,bound,?_⟩
    intro L h
    have w := (keep L h).2.2
    rw [eq] at w
    exact w
  obtain ⟨L,cap,_,fails⟩ := collect top jump xs.length P mono skip pick xs.length
  obtain ⟨i,c⟩ := erased E xs nd all hn (fun {_ _} => sym) ir minimum g L cap
  have lt : i < xs.length := Nat.lt_trans
    (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))) c.1
  exact fails i (Nat.le_of_lt lt) c

def fee : List Nat → Nat
  | [] => 0
  | p :: ks => if ks = [] then 0 else p + fee ks

theorem fee_last (ks : List Nat) (k : Nat) : fee (ks++[k]) = ks.sum := by
  induction ks with
  | nil => simp [fee]
  | cons p ks ih =>
    rw [List.cons_append,fee,if_neg (by simp),ih,List.sum_cons]

/-- The last requested cycle need never be erased. -/
theorem use_list [Inhabited V] (E : V → V → Prop) (ks : List Nat)
    (available : ∀ L : List (V × V), L.length ≤ fee ks → ∀ k, k ∈ ks → Cycle (erase E L) k) :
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
    have rest (L : List (V × V)) (hl : L.length ≤ fee ks) (k : Nat) (hk : k ∈ ks) :
        Cycle (erase (erase E (usedEdges x p)) L) k := by
      apply cycle_erase_append
      apply available _ _ _ (List.mem_cons_of_mem p hk)
      have ne := List.ne_nil_of_mem hk
      rw [List.length_append,used_length,fee,if_neg ne]
      omega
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

def allowed (i k : Nat) := low i ≤ k ∧ k ≤ top i ∧ k%2=0

theorem flexible (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v) (g : High E 65536) :
    ∃ i, top i ≤ xs.length ∧ ∀ ks : List Nat, 2001*fee ks ≤ top i →
      (∀ k, k ∈ ks → allowed i k) → Requests E xs ks := by
  obtain ⟨i,cap,w⟩ := robust_window E xs nd all hn (fun {_ _} => sym) ir minimum g
  refine ⟨i,cap,?_⟩
  intro ks pay fit
  letI : Inhabited V := ⟨xs[0]⟩
  have available (R : List (V × V)) (hr : R.length ≤ fee ks) :
      ∀ k, k ∈ ks → Cycle (erase E R) k := by
    intro k h
    obtain ⟨lo,hi,ev⟩ := fit k h
    exact w R (by omega) k lo hi ev
  obtain ⟨F,real,sep⟩ := use_list E ks available
  refine ⟨F,real,sep,?_⟩
  intro deg i j k l diff a b
  exact disjoint (E:=E) xs nd all (fun {_ _} => sym) ir deg (real i k a) (real j l b)
    (sep i j k l diff a b)

/-- All evens in [N,N^263], with repetitions allowed across the two lists. -/
def evens (i : Nat) := (List.range ((low i)^263+1)).filter
  (fun k => decide (low i ≤ k ∧ k%2=0))

def count (i : Nat) := 16307+16337*i
def powers (i : Nat) := (List.range (count i)).map (fun j => 2^(31+15*i+j))
def lastPower (i : Nat) := 2^(31+15*i+count i)
def package (i : Nat) := (evens i ++ powers i) ++ [lastPower i]

theorem in_evens (i k : Nat) :
    k ∈ evens i ↔ low i ≤ k ∧ k ≤ (low i)^263 ∧ k%2=0 := by
  simp only [evens,List.mem_filter,List.mem_range,decide_eq_true_eq]
  omega

theorem in_powers (i k : Nat) : k ∈ powers i ++ [lastPower i] ↔
    ∃ j : Nat, j < 16308+16337*i ∧ k=2^(31+15*i+j) := by
  simp only [powers,List.mem_append,List.mem_map,List.mem_range,List.mem_singleton,lastPower]
  constructor
  · rintro (⟨j,lt,eq⟩|h)
    · exact ⟨j,by unfold count at lt; omega,eq.symm⟩
    exact ⟨count i,by unfold count; omega,h⟩
  rintro ⟨j,h,eq⟩
  by_cases lt : j<count i
  · exact Or.inl ⟨j,lt,eq.symm⟩
  rw [show count i=j by unfold count at *; omega]
  exact Or.inr eq

theorem package_fit (i k : Nat) (h : k ∈ package i) : allowed i k := by
  rw [package,List.append_assoc,List.mem_append,in_evens,in_powers] at h
  rcases h with ⟨lo,hi,ev⟩|⟨j,lt,rfl⟩
  · refine ⟨lo,Nat.le_trans hi ?_,ev⟩
    unfold low top
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨Nat.pow_le_pow_right (by decide) (by omega),Nat.pow_le_pow_right (by decide) (by omega),?_⟩
  rw [show 31+15*i+j=30+15*i+j+1 by omega,Nat.pow_succ',Nat.mul_mod_right]

private theorem append_sum (a b : List Nat) : (a++b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons p a ih => rw [List.cons_append,List.sum_cons,List.sum_cons,ih,Nat.add_assoc]

private theorem cost_evens (i : Nat) : 1024*(evens i).sum ≤ lastPower i := by
  let a := (low i)^263
  have bound (L : List Nat) (h : ∀ k, k ∈ L → k ≤ a) : L.sum ≤ L.length*a := by
    induction L with
    | nil => simp
    | cons k L ih =>
      rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add (ih (fun j g => h j (List.mem_cons_of_mem k g))) (h k List.mem_cons_self)
  have cnt : (evens i).length ≤ a+1 := by
    unfold evens
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
  have pos : 0 < a := Nat.pow_pos (Nat.pow_pos (by decide))
  have small : (evens i).sum ≤ (2*a)*a := Nat.le_trans
    (bound _ (fun k h => ((in_evens i k).mp h).2.1)) (Nat.mul_le_mul_right _ (by omega))
  apply Nat.le_trans (Nat.mul_le_mul_left 1024 small)
  rw [Nat.mul_assoc 2,← Nat.mul_assoc 1024,show 1024*2 = 2^11 by decide]
  unfold a low lastPower count
  rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem cost_powers (i : Nat) : (powers i).sum ≤ lastPower i := by
  have f (n : Nat) :
      ((List.range n).map (fun j => 2^(31+15*i+j))).sum ≤ 2^(31+15*i+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.map_append,append_sum,List.map_singleton,List.sum_cons,List.sum_nil,Nat.add_zero,
        Nat.add_succ,Nat.pow_succ]
      omega
  exact f (count i)

theorem package_cost (i : Nat) : 2001*fee (package i) ≤ top i := by
  rw [package,fee_last,append_sum]
  have high : top i = 2048*lastPower i := by
    unfold top lastPower count
    rw [show 2048=2^11 by decide,← Nat.pow_add,
      show 16349+16352*i=11+(31+15*i+(16307+16337*i)) by omega]
  have a := cost_evens i
  have b := cost_powers i
  omega

/-- The two lists belong to the same packing. -/
theorem simultaneous (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v) (g : High E 65536) :
    ∃ i, top i ≤ xs.length ∧ Requests E xs (package i) := by
  obtain ⟨i,cap,h⟩ := flexible E xs nd all hn (fun {_ _} => sym) ir minimum g
  exact ⟨i,cap,h _ (package_cost i) (package_fit i)⟩

open ListForm
def tall {n : Nat} (A : Graph n) :=
  ∀ L : List (Fin n), circuit A L → 3 ≤ L.length → 65536 < L.length

theorem raw (n : Nat) (A : Graph n) (g : simple A) (highG : tall A)
    (d : ∀ v, 3 ≤ ListForm.degree A v) :
    ∃ i, top i ≤ n ∧ meets A (package i) := by
  obtain ⟨pos,ir,sym⟩ := g
  let E (i j : Fin n) := A i j = true
  have irr (v) : ¬ E v v := by simp [E,ir]
  have s {u v} (h : E u v) : E v u := (sym v u).trans h
  have gh : High E 65536 := by
    intro k hk c
    obtain ⟨f,inj,adj⟩ := (MatrixGraph.polygon_iff A c.1).mpr c
    have cyc := ListForm.convert (A:=A) f inj (fun u v hv => by
      rw [show v=MatrixGraph.next u from Fin.ext hv]
      exact adj u)
    have t := highG _ cyc
    rw [List.length_ofFn] at t
    exact Nat.not_lt_of_ge hk (t c.1)
  have ch := simultaneous E (List.finRange n) (MatrixGraph.nodup n) MatrixGraph.cover
    (by simpa using pos) (fun {_ _} => s) irr (by
      intro v; unfold E; rw [MatrixGraph.count A]; exact d v) gh
  rw [List.length_finRange] at ch
  obtain ⟨i,cap,pack⟩ := ch
  exact ⟨i,cap,Flexible.interpret A _ pack⟩

end StageZero.Simultaneous
#print axioms StageZero.Simultaneous.robust_window
#print axioms StageZero.Simultaneous.flexible
#print axioms StageZero.Simultaneous.package_cost
#print axioms StageZero.Simultaneous.simultaneous
#print axioms StageZero.Simultaneous.raw
