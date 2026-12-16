import Generators
import FamilyReduction
namespace Direct
open ConstructionAudit.NormAudit

structure Frame (V : Type) where
  side : V → Bool
  step : V → Fin 3 → V
  flip : ∀ v i, side (step v i) = !(side v)
  back : ∀ v i, step (step v i) i = v
  sep : ∀ v i j, step v i = step v j → i = j

variable {V : Type}
def run (F : Frame V) (v : V) : List Step → V
  | [] => v
  | a :: L => run F (F.step v a.1) L

def Oriented (F : Frame V) (v : V) : List Step → Prop
  | [] => True
  | a :: L => a.2 = F.side v ∧ Oriented F (F.step v a.1) L

end Direct

-- Emit recursive equations once before the path and algebra proofs branch.
#print equations Direct.Oriented
#print axioms Direct.Frame
#print axioms Direct.run
#print axioms Direct.Oriented
