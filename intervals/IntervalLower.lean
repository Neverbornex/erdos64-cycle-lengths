import Tunable

/-!
# The necessary order for an interval packing

All graphs and physical edges below use the supplied list interface.
The proof first works with EdgeOnly, forgetting the extra vertex clause
in Flexible.meets. The cubic graph construction is independent.
-/
namespace StageZero.IntervalLower
open ListForm
open Tunable (interval highFor)
variable {n : Nat} {A : Graph n} {X Y : List (Fin n)} {ks : List Nat}
set_option maxHeartbeats 1600000

/-- The first two fields of Flexible.meets alone. -/
def EdgeOnly (A : Graph n) (ks : List Nat) : Prop :=
  ∃ R : Fin ks.length → List (Fin n),
    (∀ i, circuit A (R i) ∧ (R i).length = ks.get i) ∧
    (∀ i j, i ≠ j → ∀ p, p ∈ edges (R i) → p ∉ edges (R j))

theorem forget (h : Flexible.meets A ks) : EdgeOnly A ks := by
  obtain ⟨R,walk,sep,_⟩ := h
  exact ⟨R,walk,sep⟩

theorem length_le {α : Type} [DecidableEq α] {xs ys : List α}
    (nd : xs.Nodup) (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    have ha := sub List.mem_cons_self
    have incl : xs ⊆ ys.erase a := by
      intro v hv
      exact (List.mem_erase_of_ne (show v ≠ a from fun e => no (e ▸ hv))).mpr (sub (List.mem_cons_of_mem a hv))
    have h := ih tail incl
    rw [List.length_erase_of_mem ha] at h
    have := List.length_pos_of_mem ha
    rw [List.length_cons]
    omega

theorem different (nd : X.Nodup) {i j : Fin X.length} (ne : i ≠ j) :
    X.get i ≠ X.get j := by
  have h := List.pairwise_iff_getElem.mp nd
  have hv : i.val ≠ j.val := fun e => ne (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne hv with lt|gt
  · exact h i.val j.val i.isLt j.isLt lt
  exact fun e => h j.val i.val j.isLt i.isLt gt e.symm

theorem reverse_pair (a b : Fin n) : pair a b = pair b a := by
  simp only [pair,Nat.min_comm a.val b.val,Nat.max_comm a.val b.val]

theorem at_edge (X : List (Fin n)) (i : Fin X.length) :
    pair (X.get i) (X.get (successor X.length i)) ∈ edges X :=
  List.mem_ofFn.mpr ⟨i,rfl⟩

/-- In particular the last listed vertex connects back to the first. -/
theorem wrap (X : List (Fin n)) (h : 0 < X.length) :
    pair (X.get ⟨X.length-1,by omega⟩) (X.get ⟨0,h⟩) ∈ edges X := by
  have step : successor X.length ⟨X.length-1,by omega⟩ = ⟨0,h⟩ := by
    rw [successor,dif_neg (show ¬ X.length-1+1 < X.length by omega)]
  rw [← step]
  exact at_edge _ _

def prev {k : Nat} (i : Fin k) : Fin k :=
  if h : 0 < i.val then ⟨i.val-1,by omega⟩ else ⟨k-1,by omega⟩

theorem prev_step {k : Nat} (i : Fin k) : successor k (prev i) = i := by
  by_cases z : 0 < i.val
  · rw [prev,dif_pos z,successor,dif_pos (show i.val-1+1 < k by omega)]
    exact Fin.ext (Nat.sub_add_cancel z)
  rw [prev,dif_neg z,successor,dif_neg (show ¬ k-1+1 < k by omega)]
  exact Fin.ext (show 0 = i.val by omega)

theorem two_sides {k : Nat} (h : 3 ≤ k) (i : Fin k) :
    prev i ≠ successor k i := by
  intro e
  have hv := congrArg Fin.val e
  unfold prev successor at hv
  split at hv <;> split at hv <;> simp only at hv <;> omega

/-- Each occurrence gives two different neighbors and two actual sorted edges. -/
theorem incident (g : simple A) (cx : circuit A X) (hx : 3 ≤ X.length)
    {v : Fin n} (mem : v ∈ X) :
    ∃ a b, a ≠ b ∧ A v a = true ∧ A v b = true ∧ pair v a ∈ edges X ∧ pair v b ∈ edges X := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
  refine ⟨X.get (prev i),X.get (successor X.length i),different cx.1 (two_sides hx i),
    ?_,cx.2 i,?_,at_edge X i⟩
  · have e := cx.2 (prev i)
    rw [prev_step] at e
    exact (g.2.2 _ _).trans e
  · have e := at_edge X (prev i)
    rw [prev_step,reverse_pair] at e
    exact e


theorem common_degree (g : simple A) (cx : circuit A X) (cy : circuit A Y)
    (hx : 3 ≤ X.length) (hy : 3 ≤ Y.length)
    (sep : ∀ p, p ∈ edges X → p ∉ edges Y)
    {v : Fin n} (x : v ∈ X) (y : v ∈ Y) : 4 ≤ ListForm.degree A v := by
  obtain ⟨a,b,ab,va,vb,ea,eb⟩ := incident g cx hx x
  obtain ⟨c,d,cd,vc,vd,ec,ed⟩ := incident g cy hy y
  have ac : a ≠ c := fun eq => sep _ (eq ▸ ea : pair v c ∈ edges X) ec
  have ad : a ≠ d := fun eq => sep _ (eq ▸ ea : pair v d ∈ edges X) ed
  have bc : b ≠ c := fun eq => sep _ (eq ▸ eb : pair v c ∈ edges X) ec
  have bd : b ≠ d := fun eq => sep _ (eq ▸ eb : pair v d ∈ edges X) ed
  have nd : [a,b,c,d].Nodup := by simp [ab,ac,ad,bc,bd,cd]
  apply length_le (ys := (List.finRange n).filter (A v)) nd
  intro u hu
  apply List.mem_filter.mpr
  refine ⟨MatrixGraph.cover _,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl <;> assumption

theorem disjoint (g : simple A) (deg : ∀ v, ListForm.degree A v ≤ 3)
    (cx : circuit A X) (cy : circuit A Y) (hx : 3 ≤ X.length) (hy : 3 ≤ Y.length)
    (sep : ∀ p, p ∈ edges X → p ∉ edges Y) :
    ∀ v, v ∈ X → v ∉ Y := by
  intro v x y
  exact Nat.not_le_of_lt (by decide : 3 < 4)
    (Nat.le_trans (common_degree g cx cy hx hy sep x y) (deg v))

/-- Sorting identifies exactly the two orientations of a physical edge. -/
theorem pair_iff (a b c d : Fin n) :
    pair a b = pair c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp only [pair,Prod.mk.injEq,Nat.min_def,Nat.max_def]
  split <;> split <;> omega

theorem step_prev {k : Nat} (i : Fin k) : prev (successor k i) = i := by
  by_cases h : i.val + 1 < k
  · rw [successor,dif_pos h,prev,dif_pos (Nat.succ_pos i.val)]
    exact Fin.ext rfl
  rw [successor,dif_neg h,prev,dif_neg (Nat.lt_irrefl 0)]
  exact Fin.ext (show k-1 = i.val by omega)

theorem edges_nodup (nd : X.Nodup) (hx : 3 ≤ X.length) : (edges X).Nodup := by
  have inj (i j : Fin X.length) (e : X.get i = X.get j) : i = j :=
    Classical.byContradiction (fun ne => different nd ne e)
  have unique (i j : Fin X.length)
      (eq : pair (X.get i) (X.get (successor _ i)) =
        pair (X.get j) (X.get (successor _ j))) : i = j := by
    rcases (pair_iff _ _ _ _).mp eq with ⟨a,_⟩|⟨a,b⟩
    · exact inj _ _ a
    have u := inj _ _ a
    have v := inj _ _ b
    have z := congrArg prev u
    rw [step_prev] at z
    exact False.elim (two_sides hx i (z.trans v.symm))
  unfold edges
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  rw [List.getElem_ofFn,List.getElem_ofFn] at eq
  exact Nat.ne_of_lt lt (congrArg Fin.val (unique _ _ eq))

/-- The additional clause in meets is redundant on genuine cycle lengths. -/
theorem meets_iff (g : simple A) (long : ∀ k, k ∈ ks → 3 ≤ k) :
    Flexible.meets A ks ↔ EdgeOnly A ks := by
  refine ⟨forget,?_⟩
  rintro ⟨R,ok,sep⟩
  refine ⟨R,ok,sep,?_⟩
  intro cubic i j ne
  have size (a : Fin ks.length) : 3 ≤ (R a).length := by
    rw [(ok a).2]
    exact long _ (List.get_mem _ _)
  exact disjoint g (fun v => Nat.le_of_eq (cubic v)) (ok i).1 (ok j).1
    (size i) (size j) (sep i j ne)


/-- Flatten all vertices of all list positions. Multiplicities are counted
before any comparison with the ambient vertex set. -/
theorem packing_sum (g : simple A) (deg : ∀ v, ListForm.degree A v ≤ 3)
    (long : ∀ k, k ∈ ks → 3 ≤ k) (h : EdgeOnly A ks) : ks.sum ≤ n := by
  obtain ⟨R,ok,sep⟩ := h
  have size (i : Fin ks.length) : 3 ≤ (R i).length := by
    rw [(ok i).2]
    exact long _ (List.get_mem _ _)
  let ix := List.finRange ks.length
  have nd : (ix.flatMap R).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun i _ => (ok i).1.1,?_⟩
    apply List.Pairwise.imp _ (MatrixGraph.nodup ks.length)
    intro i j ne a ha b hb eq
    exact disjoint g deg (ok i).1 (ok j).1 (size i) (size j) (sep i j ne) b (eq ▸ ha) hb
  have back : ix.map (fun i => (R i).length) = ks := by
    apply List.ext_getElem (by simp [ix])
    intro i hi hj
    rw [List.getElem_map,(ok _).2, List.get_eq_getElem]
    simp [ix]
  have count := length_le (ys := List.finRange n) nd (fun {_} _ => MatrixGraph.cover _)
  rwa [List.length_flatMap,back,List.length_finRange] at count

/-! Exact arithmetic for both endpoints of the filtered range. -/
def through (N U : Nat) :=
  (List.range (U+1)).filter (fun k => decide (N ≤ k ∧ k%2=0))

theorem through_first (N : Nat) (ev : N%2=0) : through N N = [N] := by
  let p (k : Nat) := decide (N ≤ k ∧ k%2=0)
  have none : (List.range N).filter p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha h
    exact Nat.not_le_of_gt (List.mem_range.mp ha) (of_decide_eq_true h).1
  change (List.range (N+1)).filter p = _
  rw [List.range_succ,List.filter_append,none,List.nil_append]
  simp [p,ev]

theorem through_step {N U : Nat} (le : N ≤ U) (ev : U%2=0) :
    through N (U+2) = through N U ++ [U+2] := by
  let p (k : Nat) := decide (N ≤ k ∧ k%2=0)
  have no : ¬ p (U+1) = true := by simp [p]; omega
  have yes : p (U+2) = true := decide_eq_true (by omega : N ≤ U+2 ∧ (U+2)%2=0)
  change (List.range (U+2+1)).filter p = (List.range (U+1)).filter p ++ [U+2]
  rw [List.range_succ,List.range_succ (n := U+1),List.filter_append,List.filter_append]
  simp only [List.filter_cons_of_neg no,List.filter_cons_of_pos yes,List.filter_nil,List.append_nil]

theorem sum_last (xs : List Nat) (a : Nat) : (xs ++ [a]).sum = xs.sum+a := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append,List.sum_cons,ih,Nat.add_assoc]

theorem through_count (N d : Nat) (ev : N%2=0) :
    (through N (N+2*d)).length = d+1 ∧
    4*(through N (N+2*d)).sum + N^2 = (N+2*d)^2 + 2*((N+2*d)+N) := by
  induction d with
  | zero => simp [through_first N ev]; omega
  | succ d ih =>
    have step (m : Nat) : (m+2)^2 = m^2+4*m+4 := by
      simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add]; omega
    rw [Nat.mul_succ, ← Nat.add_assoc, through_step (by omega) (by omega : (N+2*d)%2=0),
      sum_last,List.length_append, List.length_cons,List.length_nil,step]
    omega

theorem through_exact {N U : Nat} (le : N ≤ U) (a : N%2=0) (b : U%2=0) :
    2*(through N U).length + N = U+2 ∧
    4*(through N U).sum + N^2 = U^2 + 2*(U+N) := by
  obtain ⟨d,rfl⟩ : ∃ d, U = N+2*d := ⟨(U-N)/2,by omega⟩
  have := through_count N d a
  exact ⟨by omega,this.2⟩

/-- Endpoints are genuine requests and the list has no repeated length. -/
theorem endpoints {N r : Nat} (a : N%2 = 0) (p : 0 < N) (hr : 1 ≤ r) :
    N ∈ interval N r ∧ N^r ∈ interval N r ∧ (interval N r).Nodup := by
  have le := Nat.pow_le_pow_right p hr
  rw [Nat.pow_one] at le
  have b : N^r % 2 = 0 := by
    rw [show r = r-1+1 by omega,Nat.pow_succ,Nat.mul_mod,a]
    simp
  exact ⟨(Tunable.membership _ _ _).mpr ⟨Nat.le_refl _,le,a⟩,
    (Tunable.membership _ _ _).mpr ⟨le,Nat.le_refl _,b⟩,
    List.Pairwise.filter _ List.nodup_range⟩

theorem request (h : EdgeOnly A ks) {k : Nat} (mem : k ∈ ks) :
    ∃ X, circuit A X ∧ X.length = k := by
  obtain ⟨R,ok,_⟩ := h
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
  exact ⟨R i,ok i⟩

/-- The edge-only premise suffices for an arbitrary even base at least four
and an arbitrary subcubic graph. The exact cost includes both endpoints. -/
theorem exact_cost {t r N : Nat} (hr : 2 ≤ r) (base : 4 ≤ N) (ev : N%2 = 0)
    (g : simple A) (cap : ∀ v, ListForm.degree A v ≤ 3)
    (hg : highFor A (t-1)) (h : EdgeOnly A (interval N r)) :
    t ≤ N ∧
    2*(interval N r).length + N = N^r+2 ∧
    4*(interval N r).sum + N^2 = (N^r)^2 + 2*(N^r+N) ∧
    (interval N r).sum ≤ n := by
  obtain ⟨first,last,_⟩ := endpoints (N:=N) (r:=r) ev (by omega) (by omega)
  obtain ⟨X,cx,len⟩ := request h first
  have atLeast := hg X cx (by omega)
  obtain ⟨le,_,b⟩ := (Tunable.membership _ _ _).mp last
  obtain ⟨card,total⟩ := through_exact le ev b
  refine ⟨by omega,card,total,packing_sum g cap ?_ h⟩
  intro k mem
  have lo := ((Tunable.membership _ _ _).mp mem).1
  omega

theorem sharpened {t r N : Nat} (hr : 2 ≤ r) (base : 4 ≤ N) (ev : N%2 = 0)
    (g : simple A) (cap : ∀ v, ListForm.degree A v ≤ 3)
    (hg : highFor A (t-1)) (h : EdgeOnly A (interval N r)) :
    t ≤ N ∧ t^(2*r) ≤ (N^r)^2 ∧ (N^r)^2 + N^r + 2*N ≤ 4*n := by
  obtain ⟨le,_,amount,fit⟩ := exact_cost hr base ev g cap hg h
  have reserve := Nat.pow_le_pow_right (by omega : 0 < N) hr
  refine ⟨le,?_,by omega⟩
  rw [← Nat.pow_mul,Nat.mul_comm r 2]
  exact Nat.pow_le_pow_left le _

/-- Ordered description, including the last index (U-N)/2. -/
theorem enumeration {N U : Nat} (le : N ≤ U) (a : N%2=0) (b : U%2=0) :
    through N U = (List.range ((U-N)/2+1)).map (fun i => N+2*i) := by
  obtain ⟨d,rfl⟩ : ∃ d, U = N+2*d := ⟨(U-N)/2,by omega⟩
  rw [show (N+2*d-N)/2 = d by omega]
  clear le b
  induction d with
  | zero => simp [through_first N a,List.range_succ]
  | succ d ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,through_step (by omega) (by omega : (N+2*d)%2=0),
      ih,List.range_succ (n := d+1),List.map_append]
    simp only [List.map_cons,List.map_nil,Nat.mul_succ,Nat.add_assoc]

theorem interval_order {N r : Nat} (ev : N%2=0) (p : 0 < N) (hr : 1 ≤ r) :
    interval N r = (List.range ((N^r-N)/2+1)).map (fun i => N+2*i) := by
  have last := (endpoints ev p hr).2.1
  obtain ⟨le,_,b⟩ := (Tunable.membership _ _ _).mp last
  exact enumeration le ev b

/-- The manuscript statement. No assumption on the total cost and no
construction of the graph occur in this theorem. -/
theorem lower (n t r e : Nat) (A : Graph n)
    (ht : 3 ≤ t) (hr : 2 ≤ r) (he : 2 ≤ e)
    (g : simple A) (cubic : ∀ v, ListForm.degree A v = 3)
    (hg : highFor A (t-1)) (pack : Flexible.meets A (interval (2^e) r)) :
    t^(2*r) ≤ ((2^e)^r)^2 ∧ ((2^e)^r)^2 ≤ 4*n := by
  have base : 4 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) he
  have ev : 2^e % 2 = 0 := by
    rw [show e = e-1+1 by omega,Nat.pow_succ',Nat.mul_mod_right]
  obtain ⟨le,lo,hi⟩ := sharpened hr base ev g (fun v => Nat.le_of_eq (cubic v)) hg (forget pack)
  have large := Nat.le_trans ht le
  exact ⟨lo,by omega⟩

end StageZero.IntervalLower

#print axioms StageZero.IntervalLower.EdgeOnly
#print axioms StageZero.IntervalLower.forget
#print axioms StageZero.IntervalLower.length_le
#print axioms StageZero.IntervalLower.different
#print axioms StageZero.IntervalLower.reverse_pair
#print axioms StageZero.IntervalLower.at_edge
#print axioms StageZero.IntervalLower.wrap
#print axioms StageZero.IntervalLower.prev
#print axioms StageZero.IntervalLower.prev_step
#print axioms StageZero.IntervalLower.two_sides
#print axioms StageZero.IntervalLower.incident
#print axioms StageZero.IntervalLower.common_degree
#print axioms StageZero.IntervalLower.disjoint
#print axioms StageZero.IntervalLower.packing_sum
#print axioms StageZero.IntervalLower.through
#print axioms StageZero.IntervalLower.through_first
#print axioms StageZero.IntervalLower.through_step
#print axioms StageZero.IntervalLower.sum_last
#print axioms StageZero.IntervalLower.through_count
#print axioms StageZero.IntervalLower.through_exact
#print axioms StageZero.IntervalLower.endpoints
#print axioms StageZero.IntervalLower.request
#print axioms StageZero.IntervalLower.exact_cost
#print axioms StageZero.IntervalLower.sharpened
#print axioms StageZero.IntervalLower.lower
#print axioms StageZero.IntervalLower.pair_iff
#print axioms StageZero.IntervalLower.step_prev
#print axioms StageZero.IntervalLower.edges_nodup
#print axioms StageZero.IntervalLower.meets_iff
#print axioms StageZero.IntervalLower.enumeration
#print axioms StageZero.IntervalLower.interval_order
