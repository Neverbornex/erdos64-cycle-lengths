import Boxes
import IntervalLower

namespace Direct

/-- An injection from vertices paired with scalar representatives into the
residue box yields the cubic order bound after cancellation of the modulus. -/
theorem order_of_injection {d : Nat} (hd : 0 < d) (vs : List (Vertex d)) (nd : vs.Nodup)
    (inj : ∀ (v w : Vertex d) (s t : Int), Scale d s → Scale d t →
      image d v s = image d w t → v = w ∧ s = t) :
    2*vs.length ≤ 5*(5^d)^3 := by
  obtain ⟨xs,lx,cover⟩ := boxes d hd
  obtain ⟨ss,ns,ls,valid⟩ := scales d hd
  let f (p : Vertex d × Int) := image d p.1 p.2
  have nm : ((cart vs ss).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (cart_nd nd ns)
    rintro ⟨v,s⟩ ⟨w,t⟩ ps pt ne eq
    obtain ⟨rfl,rfl⟩ := inj v w s t (valid _ (cart_mem.mp ps).2)
      (valid _ (cart_mem.mp pt).2) eq
    exact ne rfl
  have sub : (cart vs ss).map f ⊆ xs := by
    intro x hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    apply cover
    simp [Box,f,image,red,Int.emod_emod]
  have count := StageZero.IntervalLower.length_le nm sub
  rw [List.length_map,cart_length,lx] at count
  have h := Nat.mul_le_mul_right 5 count
  rw [Nat.mul_assoc,ls,← Nat.mul_assoc,Nat.mul_comm vs.length 2,Nat.pow_succ (5^d) 3,
    Nat.mul_comm _ 5,← Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos (by decide))

end Direct

#print axioms Direct.order_of_injection
