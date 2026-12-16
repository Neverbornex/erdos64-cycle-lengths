import IntervalLower

/-! Small kernel-computed checks on the actual packing and circuit predicates. -/
namespace StageZero.IntervalLower.Controls
open ListForm

theorem first_interval :
    Tunable.interval 4 2 = [4,6,8,10,12,14,16] ∧
    (Tunable.interval 4 2).sum = 70 ∧ 3*(Tunable.interval 4 2).sum < (4^2)^2 := by
  decide

def clique (n : Nat) : Graph n := fun x y => decide (x ≠ y)

/-- In K4 the three length-two walks along the edges from vertex 0 are
pairwise edge-disjoint. Each walk traverses its own edge twice. -/
theorem short_walks :
    simple (clique 4) ∧ (∀ v, ListForm.degree (clique 4) v = 3) ∧
    EdgeOnly (clique 4) [2,2,2] ∧ (4 : Nat) < [2,2,2].sum ∧
    edges (n := 4) [0,1] = [(0,1),(0,1)] := by
  refine ⟨by unfold simple; decide,by decide,?_,by decide,by decide⟩
  refine ⟨fun i => [0,⟨i.val+1,by have h : i.val < 3 := i.isLt; omega⟩],?_,?_⟩
  · unfold circuit
    decide
  · decide

/-- In K5, two triangles can meet at vertex 0 and have disjoint edges.
The conditional cubic clause of meets is vacuous in K5. -/
theorem degree_four :
    simple (clique 5) ∧ (∀ v, ListForm.degree (clique 5) v = 4) ∧
    Flexible.meets (clique 5) [3,3] ∧ (5 : Nat) < [3,3].sum := by
  refine ⟨by unfold simple; decide,by decide,?_,by decide⟩
  apply (meets_iff (by unfold simple; decide) (by decide)).mpr
  refine ⟨fun i => if i.val = 0 then [0,1,2] else [0,3,4],?_,?_⟩
  · unfold circuit
    decide
  · decide

end StageZero.IntervalLower.Controls
#print axioms StageZero.IntervalLower.Controls.first_interval
#print axioms StageZero.IntervalLower.Controls.short_walks
#print axioms StageZero.IntervalLower.Controls.degree_four
