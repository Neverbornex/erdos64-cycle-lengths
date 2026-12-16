import HighGirth

/-!
Flexible common windows, a private follow-up to HighGirth.lean.
Main entry point: StageZero.Flexible.choice.
Theorem alternatives gives the stronger uniform deletion statement.
-/
namespace StageZero.Flexible
open Pack
variable {V : Type}

def exceptional : List Nat :=
  2048 :: ((List.range 53).filter (fun k => decide (3 ≤ k)))

theorem bill : exceptional.sum = 3423 := by decide +kernel

theorem exceptional_iff (k : Nat) :
    k ∈ exceptional ↔ k = 2048 ∨ 3 ≤ k ∧ k ≤ 52 := by
  simp only [exceptional, List.mem_cons, List.mem_filter, List.mem_range, decide_eq_true_eq]
  omega

def Uniform (E : V → V → Prop) (x : Nat) := Low.Range E x (8*x)
def base (j : Nat) := 2^(14+4*j)

theorem lift {E : V → V → Prop} {L R : List (V × V)} {k : Nat}
    (s : L ⊆ R) (c : Cycle (erase E R) k) : Cycle (erase E L) k :=
  lift_cycle (fun _ _ h => ⟨h.1,fun y => h.2.1 (s y),fun y => h.2.2 (s y)⟩) c

private theorem payShort (E : V → V → Prop) (m : Nat) (ks : List Nat)
    (pick : ∀ k, k ∈ ks → ∃ L : List (V × V), L.length ≤ k*m ∧ ¬Cycle (erase E L) k) :
    ∃ L : List (V × V), L.length ≤ ks.sum*m ∧ ∀ k, k ∈ ks → ¬Cycle (erase E L) k := by
  induction ks with
  | nil => exact ⟨[], by simp, fun _ h => by simp at h⟩
  | cons k ks ih =>
    obtain ⟨L,le,no⟩ := pick k List.mem_cons_self
    obtain ⟨R,lt,rest⟩ := ih (fun i a => pick i (List.mem_cons_of_mem k a))
    refine ⟨L++R,?_,?_⟩
    · rw [List.length_append,List.sum_cons,Nat.add_mul]
      exact Nat.add_le_add le lt
    · intro i a c
      rcases List.mem_cons.mp a with eq|h
      · subst i
        exact no (lift (fun _ x => List.mem_append.mpr (Or.inl x)) c)
      exact rest i h (lift (fun _ x => List.mem_append.mpr (Or.inr x)) c)

/-- Sum the charges on the factor-sixteen lattice of left endpoints. -/
private theorem payLarge {X : Type} (m : Nat) (P : Nat → List X → Prop)
    (mono : ∀ j L R, L ⊆ R → P j L → P j R)
    (pick : ∀ j, ∃ L : List X, L.length ≤ base j*m ∧ P j L) (i : Nat) :
    ∃ L : List X, 15*L.length + 16384*m ≤ 16*(base i*m) ∧ ∀ j, j ≤ i → P j L := by
  induction i with
  | zero =>
    obtain ⟨L,le,h⟩ := pick 0
    refine ⟨L,?_,fun j hj => by rw [show j = 0 by omega]; exact h⟩
    change L.length ≤ 16384*m at le
    change 15*L.length + 16384*m ≤ 16*(16384*m)
    omega
  | succ i ih =>
    obtain ⟨L,le,h⟩ := ih
    obtain ⟨R,lr,r⟩ := pick (i+1)
    refine ⟨L++R,?_,?_⟩
    · have step : base (i+1)*m = 16*(base i*m) := by
        unfold base
        rw [show 14+4*(i+1) = 4+(14+4*i) by omega,Nat.pow_add,Nat.mul_assoc]
      rw [List.length_append]
      omega
    · intro j hj
      rcases Nat.eq_or_lt_of_le hj with eq|lt
      · subst j
        exact mono _ R _ (fun _ x => List.mem_append.mpr (Or.inr x)) r
      exact mono _ L _ (fun _ x => List.mem_append.mpr (Or.inl x)) (h j (by omega))

private theorem window {E : V → V → Prop} {i : Nat}
    (none : ¬Cycle E 2048) (existsBand : Last.Band E i) :
    ∃ j, j ≤ i+1 ∧ Uniform E (base j) := by
  rcases existsBand with bad|h|⟨j,le,w⟩
  · exact False.elim (none bad)
  · exact ⟨0,Nat.zero_le _,h⟩
  refine ⟨j+1,by omega,?_⟩
  unfold base
  rw [show 14+4*(j+1) = 18+4*j by omega]
  intro k lo hi even
  apply w k lo _ even
  apply Nat.le_trans hi
  rw [show 8 = 2^3 by decide,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The choice precedes both the deletion list and the even request.
    Constants a and m are tradeable. The first branch also gives
    a family after applying Pack.family_of_each. -/
theorem alternatives (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v)
    (a m : Nat)
    (budget : 2000*(15*(3423*a) + 16*(1266205*(xs.length.log2+1)*(8*m))) ≤ 15*xs.length) :
    (∃ k, (k = 2048 ∨ 3 ≤ k ∧ k ≤ 52) ∧
      ∀ R : List (V × V), R.length ≤ k*a → Cycle (erase E R) k) ∨
    (∃ j, base j ≤ 1266205*(xs.length.log2+1) ∧
      ∀ R : List (V × V), R.length ≤ base j*(8*m) → Uniform (erase E R) (base j)) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro no
  have pick : ∀ k, k ∈ exceptional → ∃ L : List (V × V), L.length ≤ k*a ∧ ¬Cycle (erase E L) k := by
    intro k hk
    apply Classical.byContradiction
    intro bad
    exact no ⟨k,(exceptional_iff k).mp hk,fun R hr =>
      Classical.byContradiction (fun h => bad ⟨R,hr,h⟩)⟩
  obtain ⟨D,small,kill⟩ := payShort E a exceptional pick
  rw [bill] at small
  let b := xs.length.log2+1
  have ub : xs.length < 2^b := Nat.lt_log2_self
  have empty : Prune.deficit E xs = 0 := by
    refine Eq.trans ?_ (sn_zero xs)
    apply sn_congr
    exact fun v _ => Nat.sub_eq_zero_of_le (minimum v)
  have symm (L : List (V × V)) {x y} (t : erase E L x y) : erase E L y x :=
    ⟨sym t.1,t.2.2,t.2.1⟩
  have high (L : List (V × V)) (sub : D ⊆ L) : High (erase E L) 52 := by
    intro k le c
    exact kill k ((exceptional_iff k).mpr (Or.inr ⟨c.1,le⟩)) (lift sub c)
  have billL (L : List (V × V)) (bound : 2000*L.length ≤ xs.length) :
      1000*Prune.deficit (erase E L) xs ≤ xs.length := by
    have h := deficit E xs nd L
    omega
  have hb : 4 ≤ b := by
    apply Nat.le_of_not_lt
    intro h
    obtain ⟨e,he,_,c⟩ := Last.power (erase E D) xs nd all hn (fun {_ _} => symm D)
      (fun x t => ir x t.1) (billL D (by omega)) (high D (fun _ h => h)) b ub
    have le := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show b ≤ e by omega)) (contained xs all c)
    omega
  obtain ⟨i,fit,big⟩ := Last.select_sharp b hb
  change base (i+1) ≤ 1266205*b at fit
  apply Classical.byContradiction
  intro fail
  let P (j : Nat) (R : List (V × V)) := j ≤ i+1 → ¬ Uniform (erase E R) (base j)
  have mono : ∀ j L R, L ⊆ R → P j L → P j R := by
    intro j L R sub bad ok h
    exact bad ok fun k lo hi ev => lift sub (h k lo hi ev)
  have attacks : ∀ j, ∃ R : List (V × V), R.length ≤ base j*(8*m) ∧ P j R := by
    intro j
    by_cases h : j ≤ i+1
    · have cap : base j ≤ 1266205*b := Nat.le_trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (show 14+4*j ≤ 14+4*(i+1) by omega)) fit
      apply Classical.byContradiction
      intro bad
      exact fail ⟨j,cap,fun R l => Classical.byContradiction
        (fun miss => bad ⟨R,l,fun _ => miss⟩)⟩
    exact ⟨[],Nat.zero_le _,fun ok => False.elim (h ok)⟩
  obtain ⟨R,le,al⟩ := payLarge (8*m) P mono attacks (i+1)
  have cap := Nat.mul_le_mul_right (8*m) fit
  unfold b at cap
  have charge : 2000*(D++R).length ≤ xs.length := by
    rw [List.length_append]
    omega
  have sub : D ⊆ D++R := fun _ h => List.mem_append.mpr (Or.inl h)
  have missing : ¬Cycle (erase E (D++R)) 2048 := fun h =>
    kill 2048 List.mem_cons_self (lift sub h)
  obtain ⟨j,lj,w⟩ := window missing (Last.explicit_windows (erase E (D++R)) xs nd all hn
    (fun {_ _} => symm _) (fun x h => ir x h.1) (billL _ charge) (high _ sub) i b ub big)
  exact al _ lj lj fun k lo hi ev =>
    lift (fun _ h => List.mem_append.mpr (Or.inr h)) (w k lo hi ev)


/-- The last requested cycle need never be erased. -/
private theorem prescribed [Inhabited V] (E : V → V → Prop) (ks : List Nat) (W : Nat)
    (fit : ∀ k, k ∈ ks → k ≤ W)
    (available : ∀ L : List (V × V), L.length ≤ W*(ks.length-1) → ∀ k, k ∈ ks → Cycle (erase E L) k) :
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
    have rest (L : List (V × V)) (hl : L.length ≤ W*(ks.length-1)) (k : Nat) (hk : k ∈ ks) :
        Cycle (erase (erase E (usedEdges x p)) L) k := by
      apply cycle_erase_append
      apply available _ _ _ (List.mem_cons_of_mem p hk)
      have one := List.length_pos_of_mem hk
      have pp := fit p List.mem_cons_self
      rw [List.length_append,used_length,List.length_cons,Nat.add_sub_cancel]
      have eq : W*ks.length = W*(ks.length-1)+W := by
        conv => lhs; rw [show ks.length=ks.length-1+1 by omega,Nat.mul_succ]
      omega
    obtain ⟨G,real,sep⟩ := ih (erase E (usedEdges x p))
      (fun k h => fit k (List.mem_cons_of_mem p h)) rest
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


def Requests (E : V → V → Prop) (xs : List V) (ks : List Nat) :=
  ∃ F : Nat → Nat → V, (∀ i k, ks[i]? = some k → Realizes E k (F i)) ∧
    (∀ i j k l, i ≠ j → ks[i]? = some k → ks[j]? = some l → Separate k l (F i) (F j)) ∧
    ((∀ v, Prune.localDegree E xs v ≤ 3) →
      ∀ i j k l, i ≠ j → ks[i]? = some k → ks[j]? = some l →
        ∀ a b, a < k → b < l → F i a ≠ F j b)

def capacity (n : Nat) := (15*n)/(648296960000*(n.log2+1))

private theorem split_bill (n : Nat) :
    2000*(15*(3423*(n/13692000)) + 16*(1266205*(n.log2+1)*(8*capacity n))) ≤ 15*n := by
  have h : 648296960000*(n.log2+1)*capacity n ≤ 15*n := Nat.mul_div_le _ _
  have eq : 648296960000*(n.log2+1)*capacity n =
      64000*(1266205*(n.log2+1)*(8*capacity n)) := by
    rw [show 648296960000 = 64000*1266205*8 by decide]
    ac_rfl
  rw [eq] at h
  omega

/-- No girth assumption. One common base is chosen before the request list. -/
theorem choice (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v) :
    (∃ k, (k = 2048 ∨ 3 ≤ k ∧ k ≤ 52) ∧ Family E xs k (xs.length/13692000+1)) ∨
    (∃ j, base j ≤ 1266205*(xs.length.log2+1) ∧
      ∀ ks : List Nat, ks.length ≤ capacity xs.length+1 →
        (∀ k, k ∈ ks → base j ≤ k ∧ k ≤ 8*base j ∧ k%2=0) → Requests E xs ks) := by
  rcases alternatives E xs nd all hn (fun {_ _} => sym) ir minimum _ _ (split_bill xs.length)
    with ⟨k,ok,h⟩ | ⟨j,cap,h⟩
  · exact Or.inl ⟨k,ok,family_of_each E xs nd all (fun {_ _} => sym) ir h⟩
  right
  refine ⟨j,cap,?_⟩
  intro ks maxlen fit
  letI : Inhabited V := ⟨xs[0]⟩
  have available (R : List (V × V)) (hr : R.length ≤ 8*base j*(ks.length-1)) :
      ∀ k, k ∈ ks → Cycle (erase E R) k := by
    have b : R.length ≤ base j*(8*capacity xs.length) := by
      rw [Nat.mul_left_comm (base j) 8,← Nat.mul_assoc]
      exact Nat.le_trans hr (Nat.mul_le_mul_left _ (by omega))
    intro k hk
    obtain ⟨lo,hi,even⟩ := fit k hk
    exact h R b k lo hi even
  obtain ⟨F,real,sep⟩ := prescribed E ks (8*base j) (fun k hk => (fit k hk).2.1) available
  refine ⟨F,real,sep,?_⟩
  intro deg i j k l diff a b
  exact disjoint (E:=E) xs nd all (fun {_ _} => sym) ir deg (real i k a) (real j l b)
    (sep i j k l diff a b)


open ListForm
def meets {n : Nat} (A : Graph n) (ks : List Nat) :=
  ∃ R : Fin ks.length → List (Fin n),
    (∀ i, circuit A (R i) ∧ (R i).length = ks.get i) ∧
    (∀ i j, i ≠ j → ∀ p, p ∈ edges (R i) → p ∉ edges (R j)) ∧
    ((∀ v, ListForm.degree A v = 3) → ∀ i j, i ≠ j → ∀ v, v ∈ R i → v ∉ R j)

theorem interpret {n : Nat} (A : Graph n) (ks : List Nat)
    (h : Requests (fun i j => A i j = true) (List.finRange n) ks) :
    meets A ks := by
  obtain ⟨F,H,S,D⟩ := h
  have val (i : Fin ks.length) : ks[i.val]? = some (ks.get i) := List.getElem?_eq_getElem i.isLt
  refine ⟨fun i => points (ks.get i) (F i.val),?_,?_,?_⟩
  · intro i
    obtain ⟨_,walk,close,inj⟩ := H _ _ (val i)
    refine ⟨ofFn_cycle _ (fun _ j lt => inj _ _ lt j.isLt) ?_, List.length_ofFn⟩
    intro p
    rw [step_raw _ close rfl p]
    exact walk _ p.isLt
  · intro i j ne p hp hq
    obtain ⟨u,hu,ep⟩ := points_edge _ (H _ _ (val i)).2.2.1 hp
    obtain ⟨v,hv,eq⟩ := points_edge _ (H _ _ (val j)).2.2.1 hq
    exact S _ _ _ _ (fun e => ne (Fin.ext e)) (val i) (val j) _ _ hu hv (pair_eq (ep.trans eq.symm))
  · intro cubic i j ne v hv hv'
    obtain ⟨a,ea⟩ := List.mem_ofFn.mp hv
    obtain ⟨b,eb⟩ := List.mem_ofFn.mp hv'
    apply D _ _ _ _ _ (fun e => ne (Fin.ext e)) (val i) (val j) _ _ a.isLt b.isLt (ea.trans eb.symm)
    intro v
    rw [MatrixGraph.count A]
    exact Nat.le_of_eq (cubic v)

theorem copies {E : V → V → Prop} {xs : List V} {k n : Nat}
    (h : Family E xs k n) : Requests E xs (List.replicate n k) := by
  obtain ⟨F,H,S,D⟩ := h
  have val (i p : Nat) (v : (List.replicate n k)[i]? = some p) : i < n ∧ k = p := by
    by_cases t : i < n
    · simpa [List.getElem?_replicate,t] using v
    · simp [List.getElem?_replicate,t] at v
  refine ⟨F,?_,?_,?_⟩
  · intro i p hp
    obtain ⟨hi,rfl⟩ := val _ _ hp
    exact H i hi
  · intro i j p q d hp hq
    obtain ⟨hi,rfl⟩ := val _ _ hp
    obtain ⟨hj,rfl⟩ := val _ _ hq
    exact S _ _ d hi hj
  · intro deg i j p q d hp hq
    obtain ⟨hi,rfl⟩ := val _ _ hp
    obtain ⟨hj,rfl⟩ := val _ _ hq
    exact D deg _ _ d hi hj

theorem raw (n : Nat) (A : Graph n) (g : simple A) (d : ∀ v, 3 ≤ ListForm.degree A v) :
    (∃ k, (k = 2048 ∨ 3 ≤ k ∧ k ≤ 52) ∧ meets A (List.replicate (n/13692000+1) k)) ∨
    (∃ j : Nat, 2^(14+4*j) ≤ 1266205*(n.log2+1) ∧
      ∀ ks : List Nat, ks.length ≤ (15*n)/(648296960000*(n.log2+1))+1 →
        (∀ k, k ∈ ks → 2^(14+4*j) ≤ k ∧ k ≤ 8*2^(14+4*j) ∧ k%2=0) → meets A ks) := by
  obtain ⟨pos,ir,sym⟩ := g
  let E (i j : Fin n) := A i j = true
  have irr (v) : ¬ E v v := by simp [E,ir]
  have s {u v} (h : E u v) : E v u := (sym v u).trans h
  have ch := choice E (List.finRange n) (MatrixGraph.nodup n) MatrixGraph.cover
    (by simpa using pos) (fun {_ _} => s) irr (by
      intro v; unfold E; rw [MatrixGraph.count A]; exact d v)
  rw [List.length_finRange] at ch
  rcases ch with ⟨k,h,c⟩ | ⟨j,h,w⟩
  · exact Or.inl ⟨k,h,interpret A _ (copies c)⟩
  · exact Or.inr ⟨j,h,fun ks l a => interpret A _ (w ks l a)⟩

end StageZero.Flexible
#print axioms StageZero.Flexible.alternatives
#print axioms StageZero.Flexible.choice
#print axioms StageZero.Flexible.raw
