import Arcs17

/-! Use a bounded depth spanning tree. Depth parity either colours
the whole graph or gives a short odd circuit. All chords are allowed. -/
namespace Erdos64.Expander.Growth17
open Prune07 Build09 Passage13 Shore12 Residual10 Split11 Packing15 Rows14
variable {V : Type} {X s : List V} {E : Edges V} {J L T : Nat} {u : V}

variable [DecidableEq V]

theorem shortOdd17 (host : NarrowHost X E J) (bad : ¬ TwoColour17 E) :
    ∃ u s, Seg12 E u u s ∧ (u::s).Nodup ∧ (u::s) ⊆ X ∧ 2 ≤ s.length ∧
      (u::s).length%2 = 1 ∧ (u::s).length ≤ 64*J^4 := by
  have G := host.ready.simple
  have large := host.scale
  have pos : 0 < J := by omega
  have size := host.ready.two.size
  obtain ⟨o,ho⟩ := List.exists_mem_of_ne_nil X (by intro h; simp [h] at size)
  have ex : Expands X E (2*J^3) 1 := by
    intro m a b
    exact Nat.le_trans (host.ready.expan m a b) (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨d,f,levels⟩ := short_levels G host.ready.sub ex (Nat.pow_pos pos)
    host.window.1 (single o) (mass_pos.mpr ⟨o,ho,by simp [single]⟩)
  have tree : Rooted08 X E o (3*J^3*J+3*J^3*J) d f := ⟨G.vertices,ho,levels⟩
  have problem : ∃ a b, Adj E a b ∧ d a % 2 = d b % 2 := by
    apply Classical.byContradiction
    intro no
    apply bad
    refine ⟨fun v => decide (d v % 2 = 0),?_⟩
    intro a b e eq
    refine no ⟨a,b,e,?_⟩
    change decide (d a % 2 = 0) = decide (d b % 2 = 0) at eq
    by_cases ha : d a % 2 = 0 <;> by_cases hb : d b % 2 = 0 <;>
      simp [ha,hb] at eq <;> omega
  obtain ⟨a,b,e,same⟩ := problem
  obtain ⟨ha,hb⟩ := incident12 G e
  have ne := distinct13 G e
  obtain ⟨p,h⟩ := tree.spans ha hb
  have actual : Line08 (Adj E) a b p := h.steps.map (fun _ _ w => tree.underlying w)
  obtain ⟨s,rfl⟩ := List.head?_eq_some_iff.mp actual.ends.1
  have odd := h.bounds.2
  have top := h.bounds.1
  have left := levels.bound a ha
  have right := levels.bound b hb
  have norm : 3*J^3*J = 3*J^4 := by rw [Nat.mul_assoc,← Nat.pow_succ]
  rw [norm] at left right
  have seen : b ∈ s := (List.mem_cons.mp actual.ends.2.2.2).resolve_left (Ne.symm ne)
  have len := List.length_pos_of_mem seen
  have one : 0 < J^4 := Nat.pow_pos pos
  refine ⟨a,s,actual.snoc (Or.symm e),h.simple,fun w hw => h.listed w hw,?_,?_,?_⟩ <;>
    simp only [List.length_cons] at top odd ⊢ <;> omega

theorem cycleCore17 (G : Simple X E) (ring : Seg12 E u u s) (nd : (u::s).Nodup)
    (on : (u::s) ⊆ X) (size : 2 ≤ s.length) :
    ∃ K C, Core11 X E K C ∧ ∀ v, v ∈ K ↔ v ∈ u::s := by
  let r := Prune07.flip (mark (u::s))
  have mem : ∀ v, v ∈ keep X r ↔ v ∈ u::s := by
    intro v
    rw [mem_keep]
    have h : r v = false ↔ v ∈ u::s := by
      by_cases eq : v = u <;> simp [r,Prune07.flip,mark,eq]
    rw [h]
    exact ⟨And.right, fun hv => ⟨on hv,hv⟩⟩
  have edge : ∀ a ∈ u::s, ∀ b ∈ u::s, Adj E a b → Adj (induced E r) a b := by
    intro a ha b hb e
    have x := (mem_keep.mp ((mem a).mpr ha)).2
    have y := (mem_keep.mp ((mem b).mpr hb)).2
    exact e.elim (fun v => .inl (mem_induced.mpr ⟨v,x,y⟩))
      (fun v => .inr (mem_induced.mpr ⟨v,y,x⟩))
  refine ⟨keep X r,induced E r,⟨fun _ h => (mem_keep.mp h).1,?_,G.after r,?_,?_⟩,mem⟩
  · intro eq
    have here := (mem u).mpr List.mem_cons_self
    simp [eq] at here
  · rintro ⟨a,b⟩ he
    exact .inl (mem_induced.mp he).1
  · intro a ha
    have ha' := (mem a).mp ha
    obtain ⟨b,c,hb,hc,diff,ab,ac⟩ := next17 ring nd size ha'
    exact degree17 (G.after r) (edge a ha' b hb ab) (edge a ha' c hc ac) diff

theorem oddCore17 (V : Type) [DecidableEq V] (J : Nat) : OddCore17 V J := by
  intro X E host bad
  obtain ⟨u,s,ring,nd,on,size,odd,cap⟩ := shortOdd17 host bad
  obtain ⟨K,C,core,mem⟩ := cycleCore17 host.ready.simple ring nd on size
  refine ⟨K,C,core,?_⟩
  intro a ha b hb ne n
  obtain ⟨p,h,sub,price,par⟩ :=
    along17 ring nd odd ((mem a).mp ha) ((mem b).mp hb) ne n
  exact ⟨p,h,fun v hv => (mem v).mpr (sub hv),Nat.le_trans price cap,par⟩

theorem long17 (h : Setup15 X E L) : LongSupply17 X E L :=
  supplyIfOdd17 h (oddCore17 V (scale15 L))

theorem interval17 (h : Setup15 X E L) (sq : ¬ Square13 E)
    (low : cutoff16 L ≤ T) (even : T%2 = 0) (cap : 64*(L^3*T) ≤ X.length) :
    Cyclic14 X (Adj E) T :=
  separate17 h (long17 h) sq low even cap

theorem prescribed17 {m : Nat} {s : Side V} (h : Setup15 X E L)
    (hit : ¬ Square13 (induced E s)) (lengths : Fin m → Nat)
    (budget : 64*(L^3*(mass X s + tally lengths (Choice06.alphabet m))) ≤ X.length)
    (targets : ∀ i, cutoff16 (scale15 L) ≤ lengths i ∧ lengths i % 2 = 0) :
    Prescribed16 X E s lengths :=
  prescribedAfter17 h (long17 h) hit lengths budget targets

theorem together17 {s : Side V} (h : Setup15 X E L) (hit : ¬ Square13 (induced E s))
    (low : cutoff16 (scale15 L) ≤ T)
    (budget : 64*(L^3*(mass X s + T/2*T)) ≤ X.length) :
    AllThrough17 X E L T s :=
  through17 h (long17 h) hit low budget

theorem alternative17 (G : Simple X E)
    (sub : ∀ v ∈ X, degree E v ≤ 3)
    (two : TwoConnected X E)
    (cutBound : ∀ a : Side V, 0 < mass X a → 2 * mass X a ≤ X.length →
      mass X a ≤ L^3 * cut E a)
    (scale : 8192 ≤ L)
    (window : X.length ≤ 2^L ∧ 2^L < 2*X.length)
    (few : 10 * mass X (fun v => decide (degree E v = 2)) ≤ X.length) :
    Family15 X E (X.length / (512*L^3)) 4 ∨
      ∃ s : Side V, 128*(L^3 * mass X s) ≤ X.length ∧ ¬ Square13 (induced E s) ∧
        ∀ k (lengths : Fin k → Nat), 128*(L^3 * tally lengths (Choice06.alphabet k)) ≤ X.length →
          (∀ i, cutoff16 (scale15 L) ≤ lengths i ∧
            lengths i % 2 = 0) → Prescribed16 X E s lengths := by
  have initial : Ready X E (L^3) 1 :=
    ⟨G,sub,two,fun a h k => by simpa using cutBound a h k⟩
  have deficit : 10 * deficiency X E ≤ X.length := by
    rw [deficiency_two14 G sub two]
    exact few
  have h : Setup15 X E L := ⟨initial,scale,window,deficit⟩
  exact dichotomy17 (long17 h) G sub two cutBound scale window few

#print axioms shortOdd17
#print axioms cycleCore17
#print axioms oddCore17
#print axioms long17
#print axioms interval17
#print axioms prescribed17
#print axioms together17
#print axioms alternative17
end Erdos64.Expander.Growth17
