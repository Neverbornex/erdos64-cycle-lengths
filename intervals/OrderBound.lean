import Residues
import Scalars
import BoxesBound

/-! The order estimate on the full two norm classes, without quotienting. -/
namespace Direct
open ConstructionAudit.NormAudit
variable {d : Nat}

theorem image_norm (v : Vertex d) (s : Int) :
    norm (image d v s) % 5^d = s*s*(norm v.val % 5^d) % 5^d := by
  unfold image
  rw [red_norm (red_red _ _),norm_mul,scalar_norm]
  exact mod_mul rfl (Int.emod_emod _ _).symm

theorem image_injective (hd : 0 < d) (v w : Vertex d) (s t : Int)
    (hs : Scale d s) (ht : Scale d t) (eq : image d v s = image d w t) :
    v = w ∧ s = t := by
  have h := image_norm v s
  rw [eq,image_norm] at h
  obtain ⟨_,rfl⟩ := scale_unique hd hs ht v.property.2 w.property.2 h.symm
  have unit : ¬ 5 ∣ s := by
    have := hs.2.2
    omega
  have same := cancel_const unit eq
  rw [show red _ v.val = v.val from v.property.1,
      show red _ w.val = w.val from w.property.1] at same
  exact ⟨Subtype.ext same,rfl⟩

theorem vertex_order (hd : 0 < d) (vs : List (Vertex d)) (nd : vs.Nodup) :
    2*vs.length ≤ 5*(5^d)^3 :=
  order_of_injection hd vs nd (image_injective hd)

theorem exists_vertex (hd : 0 < d) : ∃ v : Vertex d, v.val = ident := by
  have big := large hd
  have one : (1 : Int) % (5^d) = 1 := Int.emod_eq_of_lt (by decide) (by omega)
  refine ⟨⟨ident,?_,Or.inl ?_⟩,rfl⟩
  · simp [Box,red,ident,scalar,one]
  · rw [ident,scalar_norm,Int.one_mul,one]

theorem finite_vertices (hd : 0 < d) :
    ∃ vs : List (Vertex d), vs.Nodup ∧ (∀ v, v ∈ vs) ∧
      0 < vs.length ∧ 2*vs.length ≤ 5*(5^d)^3 := by
  obtain ⟨vs,nd,allV⟩ := vertices d hd
  obtain ⟨v,_⟩ := exists_vertex hd
  exact ⟨vs,nd,allV,List.length_pos_of_mem (allV v),vertex_order hd vs nd⟩

end Direct
#print axioms Direct.image_norm
#print axioms Direct.image_injective
#print axioms Direct.vertex_order
#print axioms Direct.exists_vertex
#print axioms Direct.finite_vertices
