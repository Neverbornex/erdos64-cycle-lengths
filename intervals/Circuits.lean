import Frame

/-!
# Reading a simple circuit in a three-label graph

Each edge, including the closing one, contributes a label and its starting
side. Involutivity and simplicity prevent repeated labels at adjacent
positions, and the side flip forces even length on return to the start.
-/

namespace Direct
open ConstructionAudit.NormAudit
open ListForm (successor)
open StageZero.IntervalLower (step_prev two_sides different)

variable {V : Type} {n m : Nat}

theorem run_side (F : Frame V) (v : V) (L : List Step) :
    F.side (run F v L) = if L.length%2 = 0 then F.side v else !(F.side v) := by
  induction L generalizing v with
  | nil => rfl
  | cons a L ih =>
    rw [run,ih,F.flip,List.length_cons]
    by_cases h : L.length%2 = 0
    · rw [if_pos h,if_neg (show ¬ (L.length+1)%2 = 0 by omega)]
    · rw [if_neg h,if_pos (show (L.length+1)%2 = 0 by omega),Bool.not_not]

theorem run_even (F : Frame V) (v : V) (L : List Step) (closed : run F v L = v) :
    L.length = 2*(L.length/2) := by
  have eq := run_side F v L
  rw [closed] at eq
  by_cases h : L.length%2 = 0
  · omega
  · rw [if_neg h] at eq
    cases hv : F.side v <;> simp [hv] at eq

/-- Read labels cyclically, advancing to the successor at every step. -/
def spell (a : Fin m → Step) (i : Fin m) : Nat → List Step
  | 0 => []
  | k+1 => a i :: spell a (successor m i) k

theorem spell_length (a : Fin m → Step) (i : Fin m) (k : Nat) :
    (spell a i k).length = k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [spell,List.length_cons,ih]

theorem spell_reduced (a : Fin m → Step)
    (diff : ∀ i, (a i).1 ≠ (a (successor m i)).1) (i : Fin m) (k : Nat) :
    ModTwoAudit.Reduced (spell a i k) := by
  induction k generalizing i with
  | zero => simp [spell,ModTwoAudit.Reduced]
  | succ k ih =>
    cases k with
    | zero => simp [spell,ModTwoAudit.Reduced]
    | succ k =>
      rw [spell,spell,ModTwoAudit.Reduced]
      exact ⟨diff i,by rw [← spell]; exact ih _⟩

theorem spell_oriented (F : Frame V) (x : Fin m → V) (a : Fin m → Step)
    (side : ∀ i, (a i).2 = F.side (x i))
    (move : ∀ i, F.step (x i) (a i).1 = x (successor m i)) (i : Fin m) (k : Nat) :
    Oriented F (x i) (spell a i k) := by
  induction k generalizing i with
  | zero => simp [spell,Oriented]
  | succ k ih =>
    rw [spell,Oriented,move]
    exact ⟨side i,ih _⟩

/-- From any position, exactly the remaining number of edges returns
to vertex zero. The last edge is explicitly included. -/
theorem spell_close (F : Frame V) (x : Fin m → V) (a : Fin m → Step)
    (move : ∀ i, F.step (x i) (a i).1 = x (successor m i))
    (i : Fin m) (k : Nat) (h : i.val+k = m) :
    run F (x i) (spell a i k) = x ⟨0,Nat.zero_lt_of_lt i.isLt⟩ := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [spell,run,move]
    by_cases last : i.val+1 < m
    · apply ih
      rw [successor,dif_pos last]
      change i.val+1+k = m
      omega
    · have done : k = 0 := by omega
      subst k
      rw [spell,run,successor,dif_neg last]

/-- Consecutive occurrences of the same label would identify two
positions of the simple circuit. This also excludes equality of the
last and first labels. -/
theorem distinct_labels (F : Frame V) (x : Fin m → V) (a : Fin m → Step)
    (long : 3 ≤ m) (inj : ∀ i j, x i = x j → i = j)
    (move : ∀ i, F.step (x i) (a i).1 = x (successor m i)) (i : Fin m) :
    (a i).1 ≠ (a (successor m i)).1 := by
  intro eq
  apply two_sides long (successor m i)
  rw [step_prev]
  apply inj
  rw [← move (successor m i),← eq,← move i,F.back]

/-- Translate the entire circuit, in the given order and starting on
either side. The bit of a step records the side it leaves. -/
theorem translate_indexed (F : Frame V) (f : Fin n → V)
    (inj : ∀ i j, f i = f j → i = j) (A : ListForm.Graph n)
    (edge : ∀ i j, A i j = true ↔ ∃ c, F.step (f i) c = f j)
    (X : List (Fin n)) (cx : ListForm.circuit A X) (long : 3 ≤ X.length) :
    ∃ (a : Fin X.length → Step) (ell : Nat),
      (∀ i, (a i).2 = F.side (f (X.get i))) ∧
      (∀ i, F.step (f (X.get i)) (a i).1 = f (X.get (successor X.length i))) ∧
      (∀ i, (a i).1 ≠ (a (successor X.length i)).1) ∧
      let start : Fin X.length := ⟨0,by omega⟩
      let L := spell a start X.length
      L.length = X.length ∧ L.length = 2*ell ∧ ModTwoAudit.Reduced L ∧
        Oriented F (f (X.get start)) L ∧ run F (f (X.get start)) L = f (X.get start) := by
  let x (i : Fin X.length) := f (X.get i)
  have xi (i j : Fin X.length) (e : x i = x j) : i = j := by
    exact Classical.byContradiction (fun ne => different cx.1 ne (inj _ _ e))
  have find (i : Fin X.length) : ∃ c, F.step (x i) c = x (successor _ i) :=
    (edge _ _).mp (cx.2 i)
  let a (i : Fin X.length) : Step := (Classical.choose (find i),F.side (x i))
  have move (i : Fin X.length) : F.step (x i) (a i).1 = x (successor _ i) :=
    Classical.choose_spec (find i)
  let start : Fin X.length := ⟨0,by omega⟩
  let L := spell a start X.length
  have closed : run F (x start) L = x start :=
    spell_close F x a move start X.length (Nat.zero_add _)
  exact ⟨a,L.length/2,fun _ => rfl,move,distinct_labels F x a long xi move,spell_length a start _,run_even F _ L closed,
    spell_reduced a (distinct_labels F x a long xi move) start _,
    spell_oriented F x a (fun _ => rfl) move start _,closed⟩

theorem translate (F : Frame V) (f : Fin n → V)
    (inj : ∀ i j, f i = f j → i = j) (A : ListForm.Graph n)
    (edge : ∀ i j, A i j = true ↔ ∃ c, F.step (f i) c = f j)
    (X : List (Fin n)) (cx : ListForm.circuit A X) (long : 3 ≤ X.length) :
    ∃ (v : V) (L : List Step) (ell : Nat), L.length = X.length ∧ L.length = 2*ell ∧
      ModTwoAudit.Reduced L ∧ Oriented F v L ∧ run F v L = v := by
  obtain ⟨a,ell,_,_,_,proof⟩ := translate_indexed F f inj A edge X cx long
  let start : Fin X.length := ⟨0,by omega⟩
  exact ⟨f (X.get start),spell a start X.length,ell,proof⟩

end Direct
#print axioms Direct.translate_indexed


#print axioms Direct.run_side
#print axioms Direct.run_even
#print axioms Direct.spell_length
#print axioms Direct.spell_reduced
#print axioms Direct.spell_oriented
#print axioms Direct.spell_close
#print axioms Direct.distinct_labels
#print axioms Direct.translate
