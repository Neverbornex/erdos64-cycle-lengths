import Frame

/-!
# Realizing a finite frame on the list graph interface

A repetition-free enumeration identifies the vertices with a finite ordinal.
The three maps are involutions switching sides. Distinct labels give distinct
neighbors at each vertex, and these exhaust the filtered neighbor list.
-/
namespace Direct
open StageZero
variable {V : Type}

theorem frame_graph (F : Frame V) (vs : List V) (nd : vs.Nodup)
    (allV : ∀ v, v ∈ vs) (pos : 0 < vs.length) :
    ∃ (f : Fin vs.length → V) (A : ListForm.Graph vs.length),
      (∀ i j, f i = f j → i = j) ∧ (∀ v, ∃ i, f i = v) ∧
      ListForm.simple A ∧ (∀ i, ListForm.degree A i = 3) ∧
      (∀ i j, A i j = true ↔ ∃ c, F.step (f i) c = f j) := by
  classical
  let f : Fin vs.length → V := vs.get
  have inj (i j : Fin vs.length) (eq : f i = f j) : i = j := by
    have h := List.pairwise_iff_getElem.mp nd
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with lt|e|gt
    · exact False.elim (h _ _ i.isLt j.isLt lt eq)
    · exact e
    · exact False.elim (h _ _ j.isLt i.isLt gt eq.symm)
  have surj (v : V) : ∃ i, f i = v := List.mem_iff_get.mp (allV v)
  let A : ListForm.Graph vs.length := fun i j => decide (∃ c, F.step (f i) c = f j)
  have edge (i j : Fin vs.length) :
      A i j = true ↔ ∃ c, F.step (f i) c = f j := by simp only [A,decide_eq_true_eq]
  have sym (i j : Fin vs.length) (e : A i j = true) : A j i = true := by
    obtain ⟨c,h⟩ := (edge i j).mp e
    apply (edge j i).mpr
    exact ⟨c,by rw [← h,F.back]⟩
  refine ⟨f,A,inj,surj,⟨pos,?_,fun i j => Bool.eq_iff_iff.mpr ⟨sym i j,sym j i⟩⟩,?_,edge⟩
  · intro i
    apply Bool.eq_false_iff.mpr
    intro e
    obtain ⟨c,h⟩ := (edge i i).mp e
    have b := F.flip (f i) c
    rw [h] at b
    exact (Bool.not_eq_self _).mp b.symm
  · intro i
    let g : Fin 3 → Fin vs.length := fun c => Classical.choose (surj (F.step (f i) c))
    have gs (c : Fin 3) : f (g c) = F.step (f i) c :=
      Classical.choose_spec (surj (F.step (f i) c))
    let nbr := (List.finRange vs.length).filter (A i)
    let labels := (List.finRange 3).map g
    have dn : nbr.Nodup := List.Pairwise.filter _ (MatrixGraph.nodup _)
    have dl : labels.Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ (MatrixGraph.nodup _)
      intro a b ne eq
      apply ne
      apply F.sep (f i)
      rw [← gs,← gs,eq]
    have mem (j : Fin vs.length) : j ∈ nbr ↔ j ∈ labels := by
      constructor
      · intro hj
        obtain ⟨c,hc⟩ := (edge i j).mp (List.mem_filter.mp hj).2
        exact List.mem_map.mpr ⟨c,MatrixGraph.cover c,inj _ _ ((gs c).trans hc)⟩
      · intro hj
        obtain ⟨c,_,rfl⟩ := List.mem_map.mp hj
        exact List.mem_filter.mpr ⟨MatrixGraph.cover _,(edge i _).mpr ⟨c,(gs c).symm⟩⟩
    have eq : nbr.length = labels.length :=
      Nat.le_antisymm (IntervalLower.length_le dn (fun {j} => (mem j).mp))
        (IntervalLower.length_le dl (fun {j} => (mem j).mpr))
    change nbr.length = 3
    rw [eq,List.length_map,List.length_finRange]

end Direct
#print axioms Direct.frame_graph
