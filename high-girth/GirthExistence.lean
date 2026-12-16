import Std

/-!
# A power-of-two cycle at girth greater than 52

Theorem RawMicro.one at the end spells out adjacency, distinct neighbors,
the girth assumption, injectivity and the closing edge using only standard types.
The number of vertices has no upper bound. Stock Lean 4.19.0 with Std suffices.
The minimum-degree argument uses a direct two-edge kernel for the central
turn. The proof uses no inverse coefficients.

Reading order for a quick review
* MicroRaw and Statement give the Boolean adjacency formulation and cycle bridge.
* MicroWindow shows how failure in a finite list of possible bands would force
  simple-path survival beyond the number of vertices.
* Survival and SurvivalEnd bound the mass that is lost in extending a simple path.
* MicroFirst and MicroAdvance handle the opening at 52 and the change of rate.
* LowGrid, LowGain and LowStep give the later finite comparisons.
* LegalRec and LowConflict charge the closed words when a length is absent.
* ShortViolations, Central turn and GlueEnergyGrid bound failures of legality
  across the join. Block and OrbitGraph supply the finite energy identities.
* Earlier sections set up nonbacktracking words, weights and exact finite sums.

All calculations use natural or integer arithmetic. Positive denominators
are cleared before comparing the two sides.
-/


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

private theorem cover (xs : List V) (all : ∀ v, v ∈ xs) (k : Nat) :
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
  obtain ⟨ws, hw⟩ := cover xs all k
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

variable [DecidableEq V]

noncomputable def portion (W : Window E t k) (w : V → Nat) (v : V)
    (q i : Nat) (a b : V) (x : Nat → V) :=
  if route W v x = (q,i) then entry w k a b x else 0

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

namespace StageZero

variable {V : Type}

def mult (xs : List V) (A B : mat V) : mat V :=
  fun i j => sumN xs (fun m => A i m * B m j)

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

end StageZero

end

/-! ## Frame -/
section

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

/-! ## Interior -/
section

namespace StageZero

variable {V : Type} [DecidableEq V] {E : V → V → Prop} {p q t i L R : Nat}
    (F : Frame E) (C : Catalog E) (v a b : V)

def insertCost (p : Nat) (x : Nat → V) :=
  if a ≠ x 1 ∧ x (p-1) ≠ b then wt F.w x p * F.w v else 0

def joinCost (p q i : Nat) (y x : Nat → V) :=
  entry F.w q a b y * insertCost F (y i) (y (i-1)) (y (i+1)) p x

end StageZero

end

/-! ## Cuts -/
section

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

def Le (X Y : NNcut) : Prop := ∀ {L R : Nat}, 0 < L → Y.upper L R → X.upper L R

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

namespace NNcut

variable {I : Type} {X Y : NNcut}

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

end NNcut

namespace NNcut

theorem grid_lower (X : NNcut) (hl : 0 < L) (hk : 0 < K) (h : X.upper K T) :
    (X.grid L hl - 1) * K ≤ T * L := by
  by_cases z : X.grid L hl = 0
  · simp [z]
  apply Nat.le_of_not_lt
  intro e
  have bad := X.grid_le hl (X.mono hk hl (Nat.le_of_lt e) h)
  omega

end NNcut

namespace NNcut

end NNcut

end StageZero

end

/-! ## Power -/
section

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

def radius (xs : List V) (all : ∀ i, i ∈ xs) (j : Nat) : NNcut :=
  blockCut xs all F.nbr (fun u => ret C F.w u j) (F.D^(j-1)) (Nat.pow_pos F.pos)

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

end StageZero

end

/-! ## LegalRecWords -/
section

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

private theorem cover (xs : List V) (all : ∀ v, v ∈ xs) (k : Nat) :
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
  obtain ⟨ws, hw⟩ := cover xs all k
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

namespace StageZero.Block

variable {V W : Type} {E : V → V → Prop}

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

theorem step_eq_swap (F : Frame E) (i j : V × V) :
    stepP E F.w i j = outgoing F i.swap j := by
  obtain ⟨u,v⟩ := i
  obtain ⟨y,z⟩ := j
  have adj : E u v ↔ E v u := ⟨F.symm, F.symm⟩
  simp only [stepP, outgoing, Prod.swap, adj]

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

end

end StageZero.Block

end

/-! ## OrbitGraph -/
section

namespace StageZero.OrbitGraph

open Block

variable {V : Type} {E : V → V → Prop}

def rev (x : V × V → Int) (i : V × V) := x i.swap

theorem edge_nonneg (F : Frame E) (xs : List V) (x : V × V → Int) :
    0 ≤ edgeDot F xs x x := by
  have h := total_le (xs := xs) (fun v _ => dot_pos (F.nbr v) (fun u => x (v,u)))
  rw [total_const, Int.mul_zero] at h
  exact h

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

def step (F : Frame E) (xs : List V) := applyPair xs (stepP E F.w)

def orbit (F : Frame E) (xs : List V) (x : V × V → Int) : Nat → V × V → Int
  | 0 => x
  | i+1 => step F xs (orbit F xs x i)

theorem rev_step (F : Frame E) (xs : List V) (x : V × V → Int) :
    rev (step F xs x) = applyPair xs (outgoing F) x := by
  funext i
  exact apply_step F xs x i.swap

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

theorem contraction (F : Frame E) {xs : List V} (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (x : V × V → Int) (i : Nat) :
    energy F xs x (i+1) ≤ F.D ^ 2 * energy F xs x i := by
  apply Int.ofNat_le.mp
  rw [Nat.pow_two, Int.ofNat_mul, Int.ofNat_mul, energy_cast, energy_cast, orbit]
  exact (equation_one F nd all _).2

end

end StageZero.OrbitGraph

end

/-! ## Rayleigh -/
section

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

end StageZero

end

/-! ## Product -/
section

namespace StageZero.NNcut

variable {X Y Z W : NNcut} {L R K T : Nat}

theorem le_refl (X : NNcut) : X.Le X := fun _ h => h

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

theorem rat_mul_lower {a b d e : Nat} {hd : 0 < d} {he : 0 < e}
    (x : (rat a d hd).Le X) (y : (rat b e he).Le Y) :
    (rat (a*b) (d*e) (Nat.mul_pos hd he)).Le (mul X Y) := by
  apply le_mul.mpr
  intro l k r t hl hk u v
  have f : a*l ≤ r*d := x hl u
  have g : b*k ≤ t*e := y hk v
  change a*b*(l*k) ≤ r*t*(d*e)
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul f g

theorem grid_upper_linear (X : NNcut) {n : Nat} (hn : 0 < n) :
    X.grid n hn ≤ n * X.grid 1 (by decide) := by
  apply X.grid_le hn
  simpa using rescale (X.grid_upper 1 (by decide)) (by decide) hn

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

end StageZero

end

/-! ## PlacementBudget -/
section

namespace StageZero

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

end StageZero

end

/-! ## Lower -/
section

namespace StageZero

namespace NNcut

variable {k : Nat} {qs : List Nat} {r : Nat → NNcut} {a d : Nat}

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

theorem low_product (X Y : NNcut) (hl : 0 < L) (hd : 0 < d) (h : (mul X Y).upper d m) :
    (X.grid L hl - 1) * (Y.grid L hl - 1) * d ≤ m * (L*L) := by
  have lx : (rat (X.grid L hl - 1) L hl).Le X := fun hu u => X.grid_lower hl hu u
  have ly : (rat (Y.grid L hl - 1) L hl).Le Y := fun hu u => Y.grid_lower hl hu u
  exact rat_mul_lower lx ly hd h

end StageZero

end

/-! ## Perron -/
section

namespace StageZero

open NNcut

variable {V : Type} {E : V → V → Prop}

def degree (F : Frame E) (v : V) := (F.nbr v).length

end StageZero

end

/-! ## Scalar -/
section

namespace StageZero.Scalar

open NNcut

set_option exponentiation.threshold 70000

variable {V J : Type} {E : V → V → Prop} {F : Frame E} {xs : List V}
    {p L R : Nat}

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

end StageZero.Scalar

end

/-! ## Stage -/
section

namespace StageZero.Scalar

open NNcut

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

end StageZero.Scalar

end

/-! ## EmbedBase -/
section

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

end

end StageZero.Embed

end

/-! ## SimplePaths -/
section

namespace StageZero.Path

open Classical Scalar Block

variable {V : Type} {E : V → V → Prop} {xs : List V} {F : Frame E}
    {d T : Nat}

noncomputable section

def legal (C : Catalog E) (F : Frame E) (T d : Nat) : mat (V × V) :=
  fun i j => sumN (C.words i.1 d) (fun x =>
    if ends d i.2 j x ∧ Gap x d T then wt F.w x d else 0)

theorem legal_le_full (C : Catalog E) (F : Frame E) (T d : Nat) (i j : V × V) :
    legal C F T d i j ≤ full C F.w d i j := by
  apply sn_le
  intro x _
  by_cases h : ends d i.2 j x ∧ Gap x d T
  · rw [if_pos h, if_pos h.1]
    exact Nat.le_refl _
  · rw [if_neg h]
    exact Nat.zero_le _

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

def prepend (F : Frame E) (xs : List V) (A : mat (V × V)) : mat (V × V) :=
  fun i j => sumN xs (fun y => sumN xs (fun z => stepP E F.w i (y,z) * A (y,z) j))

end

end StageZero.Path

end

/-! ## EmbedZero -/
section

namespace StageZero.Embed

open Scalar Block OrbitGraph

variable {V : Type} {E : V → V → Prop} {F : Frame E} {xs : List V}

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

end StageZero.Embed

end

/-! ## Prune -/
section

namespace StageZero.Prune

variable {V : Type} {E : V → V → Prop}

private noncomputable def edge (E : V → V → Prop) (x y : V) : Nat := by
  classical
  exact if E x y then 1 else 0

noncomputable def localDegree (E : V → V → Prop) (xs : List V) (x : V) :=
  sumN xs (edge E x)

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

end StageZero.Prune

end

/-! ## SimpleColumn -/
section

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

end

end StageZero.Path

end

/-! ## SimpleCycleColumn -/
section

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

end

end StageZero.Path

end

/-! ## LegalRec -/
section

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

end

end StageZero.LegalRec

end

/-! ## LegalRecConflict -/
section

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

end

end StageZero.LegalRec

end

/-! ## SplitPaths -/
section

namespace StageZero.Joining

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
    (h : ends (p+q+1) i.2 j x ∧ shared x p = m) :
    firstPart p x ∈ C.words i.1 (p+1) ∧ lastPart p q x ∈ C.words m.1 (q+1) ∧
    ends (p+1) i.2 m (firstPart p x) ∧ ends (q+1) m.2 j (lastPart p q x) := by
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
    (y : Nat → V) (hy : y ∈ C.words i.1 (p+1)) (ey : ends (p+1) i.2 m y)
    (z : Nat → V) (hz : z ∈ C.words m.1 (q+1)) (ez : ends (q+1) m.2 j z) :
    ∃ x, x ∈ C.words i.1 (p+q+1) ∧ (ends (p+q+1) i.2 j x ∧ shared x p = m) ∧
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
  total (C.words i.1 (p+1)) (fun x => if ends (p+1) i.2 j x then f x else 0)

def prod (xs : List V) (A B : V × V → V × V → Int) (i j : V × V) :=
  total xs (fun u => total xs (fun v => A i (u,v) * B (u,v) j))

theorem kernel_prod (C : Path.Catalog E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (p q : Nat) (g h : (Nat → V) → Int) (i j : V × V) :
    kernel C (p+q) (fun x => g (firstPart p x) * h (lastPart p q x)) i j =
    prod xs (kernel C p g) (kernel C q h) i j := by
  have middle (u v : V) := product_total (C.nd i.1 (p+q+1)) (C.nd i.1 (p+1))
    (C.nd u (q+1)) (firstPart p) (lastPart p q)
    (fun x => ends (p+q+1) i.2 j x ∧ shared x p = (u,v))
    (ends (p+1) i.2 (u,v)) (ends (q+1) v j)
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

end StageZero.Joining

end

/-! ## ShortViolations -/
section

namespace StageZero.ShortViolations

variable {V : Type} {E : V → V → Prop} {x : Nat → V} {ℓ T t a i j k m : Nat}

def Legal (x : Nat → V) (T i j : Nat) : Prop :=
  ∀ a b, i ≤ a → a < b → b ≤ j+1 → x a = x b → T < b-a

theorem Legal.sub (h : Legal x T i j) (ha : i ≤ a) (hb : k ≤ j) : Legal x T a k :=
  fun u v hu huv hv e => h u v (Nat.le_trans ha hu) huv (by omega) e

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

end StageZero.ShortViolations

end

/-! ## SharedEdge -/
section

namespace StageZero.ShortViolations

variable {V : Type} {E : V → V → Prop} {x : Nat → V} {ℓ T i j : Nat} {s : List Nat}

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

end StageZero.ShortViolations

end

/-! ## PathReverse -/
section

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

end

end StageZero.Path

end

/-! ## Joining -/
section

namespace StageZero.Joining

open Classical Block ShortViolations

noncomputable section

variable {V : Type} {E : V → V → Prop} {xs : List V}
    {T n p q : Nat}

def L (C : Path.Catalog E) (F : Frame E) (T n : Nat) (i j : V × V) : Int :=
  Path.legal C F T (n+1) i j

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

end

end StageZero.Joining

end

/-! ## TinyColumn -/
section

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

end

end StageZero.Path

end

/-! ## ForwardColumn -/
section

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

namespace StageZero.Path

open Classical Block Joining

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
    have h := ShortViolations.shared_edge F.w x (Nat.le_add_right p q)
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

namespace StageZero.Path

open Block LegalRec

noncomputable section

variable {V : Type} {E : V → V → Prop} {xs : List V} {F : Frame E}
  {C : Catalog E} {T p q L R U W : Nat} {A : mat (V × V)}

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

end

end StageZero.Path

end

/-! ## LegalRecColumns -/
section

namespace StageZero.LegalRec

open NNcut

noncomputable section

set_option maxHeartbeats 1500000

variable {V : Type} {E : V → V → Prop} {xs : List V} {F : Frame E}
    {C : Path.Catalog E} {T t N A B z d X Y : Nat}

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

end

end StageZero.LegalRec

end

/-! ## LowConflict -/
section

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

/-! ## Central turn -/
section

namespace StageZero.Joining

open Classical Block ShortViolations

noncomputable section

variable {V : Type} {E : V → V → Prop} {xs : List V}

def centralTurn (C : Path.Catalog E) (F : Frame E) :=
  kernel C 1 (fun x => (wt F.w x 2 : Int))

theorem centralTurn_eq (C : Path.Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (i j : V × V) :
    centralTurn C F i j = (stepP E F.w i j : Int) := by
  by_cases he : E i.1 i.2
  · have h : centralTurn C F i j = (Path.full C F.w 2 i j : Int) := by
      unfold centralTurn kernel Path.full
      rw [Embed.cast_sumN]
      apply total_congr
      intro x _
      change (if Path.ends 2 i.2 j x then (wt F.w x 2 : Int) else 0) = _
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
  · unfold centralTurn
    rw [kernel_supported C 1 _ i j (fun h => he h.1)]
    simp [stepP,he]

end

end StageZero.Joining

end

/-! ## GlueEnergyBase -/
section

namespace StageZero.Glue

open Classical Block Joining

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

namespace StageZero.Joining

open Classical Block ShortViolations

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

end StageZero.Joining

end

/-! ## GlueLowerWord -/
section

namespace StageZero.Joining

open Classical Block ShortViolations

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

end StageZero.Joining

end

/-! ## GlueLower -/
section

namespace StageZero.Joining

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
    prod xs (L C F T j) (prod xs (centralTurn C F) (L C F T k)) i z ≤
      L C F T (j+(1+k)) i z +
        total (List.range (j+1)) (fun r => total (List.range (k+1)) (fun s =>
          if r+s+2 ≤ T then
            prod xs (L C F T (j-r)) (prod xs (simple D F (r+s+2)) (L C F T (k-s))) i z
          else 0)) := by
  have ht : prod xs (L C F T j) (prod xs (centralTurn C F) (L C F T k)) i z =
      kernel C (j+(1+k)) (inputWt F T j k) i z := by
    simp only [L_kernel,centralTurn,triple_kernel C nd all]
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
    prod xs (L C F T j) (prod xs (centralTurn C F) (L C F T j)) i k ≤
      L C F T (2*j+1) i k +
        total (List.range (j+1)) (fun r => total (List.range (j+1)) (fun s =>
          if r+s+2 ≤ T then
            prod xs (L C F T (j-r)) (prod xs (simple D F (r+s+2)) (L C F T (j-s))) i k
          else 0)) := by
  rw [show 2*j+1=j+(1+j) by omega]
  exact glue_lower_unequal C D F nd all T j j i k

end

end StageZero.Joining

end

/-! ## GlueEnergy -/
section

namespace StageZero.Glue

open Classical Block Joining

noncomputable section

variable {V : Type} {E : V → V → Prop} {xs : List V}

theorem test_turn (C : Path.Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (T p q : Nat) (v : V) (u : V → Nat) :
    test F v u (prod xs (L C F T p) (prod xs (centralTurn C F) (L C F T q))) =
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
  simp only [Path.run,Path.prepend,prod,L,centralTurn_eq C F nd all,Embed.cast_sumN,Int.ofNat_mul]

theorem output_dot (F : Frame E) (xs : List V) (A : mat (V × V)) (v : V) (u : V → Nat) :
    (Path.output F xs A v u : Int) =
      edgeDot F xs (fun i => (Path.run F A v u i : Int)) (fun i => (Path.run F A v u i : Int)) := by
  simp only [Path.output,energy,edgeDot,dot,Embed.cast_sumN,Int.ofNat_mul]

theorem energy_step (C : Path.Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (T j : Nat) (v : V) (u : V → Nat) :
    2 * (Path.output F xs (Path.legal C F T (j+2)) v u : Int) ≤
      (F.D : Int)*F.D*(Path.output F xs (Path.legal C F T (j+1)) v u : Int) +
      (F.D : Int)*test F v u (prod xs (L C F T j) (prod xs (centralTurn C F) (L C F T j))) := by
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

namespace StageZero.Glue

open Classical Block Joining Path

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
      prod xs (simple D F p) (Joining.L P F T k) (b,a) (d,v) * (u d : Int)) =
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
  · simp only [if_pos e,simple,if_true,run,Embed.cast_sumN,Int.ofNat_mul,mul_total,Joining.L]
  · rw [if_neg e]
    apply zero_total
    intro d _
    rw [L_supported P F T k (c,b) (d,v) (fun g => e (F.symm g.1)),Int.zero_mul,Int.mul_zero]

theorem test_simple_eq (P : Path.Catalog E) (D : StageZero.Catalog E)
    (F : Frame E) (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (T p j k : Nat) (v : V) (u : V → Nat) :
    test F v u (prod xs (Joining.L P F T j) (prod xs (simple D F p) (Joining.L P F T k))) =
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
    (L : Int)^3 * test F v u (prod xs (Joining.L P F T j)
      (prod xs (simple (StageZero.catalog E xs all) F p) (Joining.L P F T k))) ≤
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

namespace StageZero.Glue

open Block Joining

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
    test F v u (prod xs (L P F T j) (prod xs (centralTurn P F) (L P F T j))) ≤
      test F v u (L P F T (2*j+1)) +
        total (List.range (j+1)) (fun a => total (List.range (j+1)) (fun b =>
          test F v u (err P D F xs T j a b))) := by
  let ys := List.range (j+1)
  let e := err P D F xs T j
  have h := test_mono F v u (M := prod xs (L P F T j) (prod xs (centralTurn P F) (L P F T j)))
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
        prod xs (Joining.L P F T (j-a))
          (prod xs (simple (catalog E xs all) F (a+b+2)) (Joining.L P F T (j-b))) := by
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

/-! ## TouchColumns -/
section

namespace StageZero.TouchGrid

open Path

noncomputable section

variable {V : Type} {E : V → V → Prop} {xs : List V} {t N A B C D j L R z d : Nat}

def squared (P : Path.Catalog E) (F : Frame E) (xs : List V) (t j L R : Nat) : Prop :=
  ∀ v u, L * output F xs (legal P F (2*t) (j+1)) v u ≤
    R * F.D^(2*j) * StageZero.energy (F.nbr v) u

theorem unit_bound (P : Path.Catalog E) (F : Frame E) (nd : xs.Nodup)
    (all : ∀ v, v ∈ xs) (t j : Nat) :
    squared P F xs t j 1 1 := by
  have g : High E 0 := fun _ le c => by have := c.1; omega
  have h := tiny_of_le F nd all g (legal_le_power P F nd all (2*t) (Nat.succ_pos j))
  simpa only [squared,Tiny,Nat.add_sub_cancel,Nat.zero_div,Nat.min_zero,Nat.pow_zero,Nat.one_mul]
    using h

end

end StageZero.TouchGrid

end

/-! ## TouchBack -/
section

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

/-! ## GlueGain -/
section

namespace StageZero.GlueGain

open Classical

noncomputable section

set_option maxHeartbeats 1500000

set_option exponentiation.threshold 70000

variable {V : Type} {E : V → V → Prop} {xs : List V} {F : Frame E}
  {C : Path.Catalog E} {i t N j z d k U R H : Nat}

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

end

end StageZero.GlueGain

end

/-! ## LowGain -/
section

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

theorem T_even (i : Nat) : T i % 2 = 0 := by
  match i with
  | 0 | 1 => decide
  | i+2 =>
    change 2^(14+4*i)%2=0
    rw [show 14+4*i=13+4*i+1 by omega,Nat.pow_succ',Nat.mul_mod_right]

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

namespace StageZero.Low

set_option maxHeartbeats 1500000

def factor : Nat → Nat
  | 0 => 2^28
  | 1 => 2^11
  | 2 => 2^7
  | _+3 => 2^12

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

end

end StageZero.Low

end

/-! ## MicroWallet -/
section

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

/-! ## Statement -/
section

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

end StageZero.MatrixGraph

end

/-! ## LowWindow -/
section

namespace StageZero.Low

variable {V : Type} {E : V → V → Prop} {xs : List V}

set_option maxHeartbeats 1800000

def Range (E : V → V → Prop) (l r : Nat) :=
  ∀ q, l ≤ q → q ≤ r → q%2=0 → Cycle E q

end StageZero.Low

end

/-! ## MicroWindow -/
section

namespace StageZero.Micro

open Low

variable {V : Type} {E : V → V → Prop} {xs : List V}

set_option maxHeartbeats 1800000

theorem explicit_windows (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v) (g : High E 52) :
    Cycle E 2048 ∨ Range E (2^14) (2^17) ∨
    ∃ j, Range E (2^(18+4*j)) (2^(21+6*j)) := by
  let F := Frame.ofList (E := E) xs all (fun {_ _} => sym) ir
  have deg : ∀ v, 3 ≤ (F.nbr v).length := by
    intro v
    change 3 ≤ degree F v
    rw [Prune.degree_eq F nd all v]
    exact minimum v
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
  exact Wallet.finish F all (done xs.length) hn deg (npos _) (dpos _) (M_pos _)
    (bounds _).2.1 enough

theorem power (E : V → V → Prop) (xs : List V)
    (nd : xs.Nodup) (all : ∀ v, v ∈ xs) (hn : 0 < xs.length)
    (sym : ∀ {u v}, E u v → E v u) (ir : ∀ v, ¬ E v v)
    (minimum : ∀ v, 3 ≤ Prune.localDegree E xs v) (g : High E 52) :
    ∃ e, 11 ≤ e ∧ Cycle E (2^e) := by
  rcases explicit_windows E xs nd all hn (fun {_ _} => sym) ir minimum g with h|h|⟨j,h⟩
  · exact ⟨11,by decide,h⟩
  · exact ⟨14,by decide,h _ (Nat.le_refl _) (by decide) (by decide)⟩
  · refine ⟨18+4*j,by omega,h _ (Nat.le_refl _) (Nat.pow_le_pow_right (by decide) (by omega)) ?_⟩
    rw [show 18+4*j=17+4*j+1 by omega,Nat.pow_succ',Nat.mul_mod_right]

end StageZero.Micro

end

/-! ## MicroRaw -/
section

namespace RawMicro

set_option exponentiation.threshold 70000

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

theorem one (n : Nat) (A : Fin n → Fin n → Bool)
    (nonempty : 0 < n)
    (symmetric : ∀ u v, A u v = A v u)
    (loopless : ∀ v, A v v = false)
    (degree : ∀ v, ∃ a b c, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      A v a = true ∧ A v b = true ∧ A v c = true)
    (girth : ∀ d : Nat, 3 ≤ d → d ≤ 52 →
      ¬ ∃ f : Fin d → Fin n, (∀ a b, f a = f b → a = b) ∧
        ∀ a b : Fin d, b.val = (a.val+1)%d → A (f a) (f b) = true) :
    ∃ e : Nat, 11 ≤ e ∧ ∃ f : Fin (2^e) → Fin n, (∀ a c, f a = f c → a = c) ∧
      ∀ a c : Fin (2^e), c.val = (a.val+1)%(2^e) → A (f a) (f c) = true := by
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
  obtain ⟨e,he,cy⟩ := StageZero.Micro.power E (List.finRange n)
    (StageZero.MatrixGraph.nodup n) StageZero.MatrixGraph.cover (by simpa using nonempty)
    (fun {_ _} => s) irr (by
      intro v; unfold E; rw [StageZero.MatrixGraph.count A]; exact count v) g
  obtain ⟨f,inj,adj⟩ := (StageZero.MatrixGraph.polygon_iff A cy.1).mpr cy
  refine ⟨e,he,f,inj,fun a b h => ?_⟩
  rw [show b = StageZero.MatrixGraph.next a from Fin.ext h]
  exact adj a

end RawMicro

end

#check RawMicro.one

#print axioms RawMicro.one
