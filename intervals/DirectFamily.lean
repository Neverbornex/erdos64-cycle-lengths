import OrderBound
import FrameGraph
import Circuits
import Closure

/-!
# Two norm classes modulo powers of five

The vertex map covers both norm classes in their entirety. The construction
uses no scalar quotient. All circuits in the actual list graph are read in
their given order, including the edge from the final position to the first.
-/
namespace Direct
open ConstructionAudit NormAudit
open StageZero IntervalLower
open ListForm

/-- The complete graph interface, with the physical edge rule and the
exact scalar value of the word associated to each simple circuit. -/
theorem construct (d : Nat) (hd : 0 < d) (b : Int) (hb : 2*b = 1+5^d) :
    ∃ (n : Nat) (A : Graph n) (f : Fin n → Vertex d),
      (∀ i j, f i = f j → i = j) ∧ (∀ v, ∃ i, f i = v) ∧
      (∀ i j, A i j = true ↔ ∃ c, move hd hb (f i) c = f j) ∧
      simple A ∧ (∀ v, ListForm.degree A v = 3) ∧ 2*n ≤ 5*(5^d)^3 ∧
      ∀ X, circuit A X → 3 ≤ X.length →
        ∃ (L : List Step) (ell : Nat), L.length = X.length ∧ L.length = 2*ell ∧
          ModTwoAudit.Reduced L ∧ red (5^d) (word L) = red (5^d) (scalar (2^ell)) := by
  obtain ⟨vs,nd,covers,pos,small⟩ := finite_vertices hd
  let F := actual hd hb
  obtain ⟨f,A,inj,surj,g,deg,edge⟩ := frame_graph F vs nd covers pos
  refine ⟨vs.length,A,f,inj,surj,edge,g,deg,small,?_⟩
  intro X cx long
  obtain ⟨v,L,ell,len,even,redL,ori,closed⟩ := translate F f inj A edge X cx long
  exact ⟨L,ell,len,even,redL,exact_closure hd hb v L ell ori closed even⟩

/-- The word estimate sees the actual length of each circuit. -/
theorem at_modulus (d : Nat) (hd : 0 < d) :
    ∃ (n : Nat) (A : Graph n),
      simple A ∧ (∀ v, ListForm.degree A v = 3) ∧ 2*n ≤ 5*(5^d)^3 ∧
      ∀ X, circuit A X → 3 ≤ X.length →
        ∃ (L : List Step) (ell : Nat), L ≠ [] ∧ L.length = X.length ∧
          L.length = 2*ell ∧ ModTwoAudit.Reduced L ∧ scalarMod (5^d) (word L) := by
  obtain ⟨b,hb⟩ := half d
  obtain ⟨n,A,_,_,_,_,g,deg,cap,codes⟩ := construct d hd b hb
  refine ⟨n,A,g,deg,cap,?_⟩
  intro X cx long
  obtain ⟨L,ell,len,even,redL,sc⟩ := codes X cx long
  have ne : L ≠ [] := by
    intro e
    rw [e,List.length_nil] at len
    omega
  exact ⟨L,ell,ne,len,even,redL,scalar_of_red _ _ _ sc⟩

/-- Strict girth above t, using the same d for the size and length bounds. -/
theorem strict_family (t : Nat) :
    ∃ (n : Nat) (A : Graph n), simple A ∧ (∀ v, ListForm.degree A v = 3) ∧
      Tunable.highFor A t ∧ n^4 < 2500^4 * 2^(3*t) := by
  obtain ⟨d,hd,size,long⟩ := simultaneous_scale t
  obtain ⟨n,A,g,deg,cap,codes⟩ := at_modulus d hd
  refine ⟨n,A,g,deg,?_,size n cap⟩
  intro X cx valid
  obtain ⟨L,ell,ne,len,even,redL,sc⟩ := codes X cx valid
  rw [←len]
  exact long L ell ne even redL sc

theorem family_at (t : Nat) : FamilyAt t := by
  obtain ⟨n,A,g,deg,hg,size⟩ := strict_family t
  refine ⟨n,A,g,deg,?_,size⟩
  intro X cx valid
  exact Nat.lt_of_le_of_lt (Nat.sub_le t 1) (hg X cx valid)

theorem cubic_family : CubicFamily := fun t _ => family_at t

theorem necessary {t r : Nat} (ht : 3 ≤ t) (hr : 2 ≤ r) (suff : Forces t r) :
    t^(8*r) < 10000^4 * 2^(3*t) :=
  comparison ht hr (family_at t) suff

theorem unconditional_sandwich {r : Nat} (hr : 8 ≤ r) :
    ∃ t, LeastGirth r t ∧ 8*r*(r.log2+1) < 3*t ∧ t ≤ Tunable.cutoff r + 1 :=
  sandwich cubic_family hr

end Direct
#print axioms Direct.construct
#print axioms Direct.at_modulus
#print axioms Direct.strict_family
#print axioms Direct.family_at
#print axioms Direct.cubic_family
#print axioms Direct.necessary
#print axioms Direct.unconditional_sandwich
