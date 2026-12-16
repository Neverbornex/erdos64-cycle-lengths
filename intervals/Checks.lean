import DirectFamily

/-! Explicit counterexamples to two possible changes at the first modulus. -/
namespace Direct
open ConstructionAudit.NormAudit

/-- Using the unscaled conjugate returns 2 rather than 1 at the identity.
The result has norm 4, so is not a vertex of the graph. -/
theorem missing_half :
    let x := red 5 (mul ident (gen 0))
    let y := red 5 (mul x (star (gen 0)))
    Valid 1 ident ∧ Valid 1 x ∧ y = scalar 2 ∧ ¬ Valid 1 y := by
  dsimp only
  unfold Valid Box
  decide

/-- Adjoining the residue 4 to the admissible scales destroys injection.
Both representatives already belong to the norm-one side. -/
theorem opposite_scales :
    let x := ident
    let y := scalar 4
    Valid 1 x ∧ Valid 1 y ∧ x ≠ y ∧
      red 5 (mul (scalar 1) x) = red 5 (mul (scalar 4) y) := by
  dsimp only
  unfold Valid Box
  decide

/-- A ten-step witness modulo five, indexed cyclically. -/
def sample : List Q :=
  [(1,0,0,0),(1,0,0,1),(3,3,2,3),(1,4,2,0),(2,1,3,4),
   (4,2,0,0),(2,1,1,2),(1,4,3,3),(3,3,1,3),(1,0,1,0)]

def labels : List Step :=
  [(1,false),(0,true),(2,false),(1,true),(0,false),
   (2,true),(0,false),(1,true),(2,false),(0,true)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
theorem sample_check :
    sample.length = 10 ∧ labels.length = 10 ∧ sample.Nodup ∧
    (∀ i : Fin 10,
       let v := sample.get i
       let a := labels.get i
       Valid 1 v ∧ a.2 = decide (norm v % 5 = 2) ∧
         red 5 (mul v (turn 3 a.2 a.1)) = sample.get (ListForm.successor 10 i)) ∧
    red 5 (word labels) = red 5 (scalar (2^5)) := by
  dsimp only
  unfold Valid Box
  decide +kernel

end Direct
#print axioms Direct.missing_half
#print axioms Direct.opposite_scales
#print axioms Direct.sample
#print axioms Direct.labels
#print axioms Direct.sample_check
