import Generators

namespace Direct
open ConstructionAudit.NormAudit

def red (m : Int) (x : Q) : Q :=
  (x.1 % m,x.2.1 % m,x.2.2.1 % m,x.2.2.2 % m)

def Box (m : Int) (x : Q) : Prop := red m x = x

def Valid (d : Nat) (x : Q) : Prop :=
  Box (5^d) x ∧ (norm x % (5^d) = 1 ∨ norm x % (5^d) = 2)

abbrev Vertex (d : Nat) := { x : Q // Valid d x }

def Scale (d : Nat) (s : Int) : Prop :=
  0 ≤ s ∧ s < 5^d ∧ (s%5=1 ∨ s%5=2)

def image (d : Nat) (v : Vertex d) (s : Int) : Q :=
  red (5^d) (mul (scalar s) v.val)

end Direct

-- Emit equations once at the definition site for disjoint downstream imports.
#print equations Direct.red
#print axioms Direct.Valid
#print axioms Direct.image
