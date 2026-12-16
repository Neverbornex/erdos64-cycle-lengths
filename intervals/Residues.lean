import Basic

/-! Residue arithmetic in the four integral coordinates. -/
namespace Direct
open ConstructionAudit NormAudit
variable {d : Nat} {m : Int} {p q x y : Q}

theorem large (hd : 0 < d) : (5 : Int) ≤ 5^d := by
  rw [show d=d-1+1 by omega,Int.pow_succ]
  have h : (0 : Int) < 5^(d-1) := Int.pow_pos (by decide)
  omega

theorem mod_sub {a b : Int} : a % m = b % m ↔ m ∣ a - b :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.trans Int.dvd_iff_emod_eq_zero.symm

theorem mod_mul {a b c f : Int} (h : a%m=b%m) (k : c%m=f%m) :
    (a*c)%m=(b*f)%m := by
  rw [Int.mul_emod, h,k,← Int.mul_emod]

theorem mod_add {a b c f : Int} (h : a%m=b%m) (k : c%m=f%m) :
    (a+c)%m=(b+f)%m := by
  rw [Int.add_emod, h,k,← Int.add_emod]

theorem mod_diff {a b c f : Int} (h : a%m=b%m) (k : c%m=f%m) :
    (a-c)%m=(b-f)%m := by
  rw [Int.sub_emod, h,k,← Int.sub_emod]

theorem red_iff : red m p = red m q ↔ Congr m p q := by
  simp only [red,Prod.mk.injEq,mod_sub,Congr]

theorem red_red (m : Int) (q : Q) : red m (red m q) = red m q := by
  simp [red,Int.emod_emod]

theorem red_mul (h : red m p = red m q) (k : red m x = red m y) :
    red m (mul p x) = red m (mul q y) := by
  rcases p with ⟨a,b,c,f⟩
  rcases q with ⟨a',b',c',f'⟩
  rcases x with ⟨u,v,w,z⟩
  rcases y with ⟨u',v',w',z'⟩
  simp only [mul,red,Prod.mk.injEq] at h k ⊢
  obtain ⟨ha,hb,hc,hf⟩ := h
  obtain ⟨hu,hv,hw,hz⟩ := k
  repeat' first | assumption | apply And.intro | apply mod_diff | apply mod_add | apply mod_mul

theorem red_norm (h : red m p = red m q) : norm p % m = norm q % m := by
  rcases p with ⟨a,b,c,f⟩
  rcases q with ⟨a',b',c',f'⟩
  simp only [red,Prod.mk.injEq] at h
  obtain ⟨ha,hb,hc,hf⟩ := h
  simp only [norm,enorm]
  repeat' first | assumption | apply mod_diff | apply mod_add | apply mod_mul

theorem red_scalar {a b : Int} (h : a%m=b%m) : red m (scalar a) = red m (scalar b) := by
  simp [red,scalar,h]

theorem scalar_norm (a : Int) : norm (scalar a) = a*a := by
  simp [norm,enorm,scalar]

theorem scale_coords (a : Int) (p : Q) :
    mul (scalar a) p = (a*p.1,a*p.2.1,a*p.2.2.1,a*p.2.2.2) := by
  rcases p with ⟨x,y,u,v⟩
  simp [mul,scalar]

theorem cancel_const {a : Int} (ha : ¬5 ∣ a)
    (h : red (5^d) (mul (scalar a) x) = red (5^d) (mul (scalar a) y)) :
    red (5^d) x = red (5^d) y := by
  rw [scale_coords,scale_coords,red_iff] at h
  simp only [Congr,← Int.mul_sub] at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  exact red_iff.mpr ⟨five_pow_cancel d ha h1,five_pow_cancel d ha h2,
    five_pow_cancel d ha h3,five_pow_cancel d ha h4⟩

theorem cancel_left (hx : ¬5 ∣ norm x)
    (h : red (5^d) (mul x p) = red (5^d) (mul x q)) :
    red (5^d) p = red (5^d) q := by
  have a := red_mul (rfl : red (5^d) (star x) = red (5^d) (star x)) h
  rw [←mul_assoc,←mul_assoc,star_mul_self] at a
  exact cancel_const hx a

theorem norm_unit (hd : 0 < d) (v : Vertex d) : ¬5 ∣ norm v.val := by
  have div : (5 : Int) ∣ 5^d := by
    rw [show d=d-1+1 by omega,Int.pow_succ,Int.mul_comm]
    exact ⟨_,rfl⟩
  have big := large hd
  have sub (k : Int) (hk : k = 1 ∨ k = 2) (e : norm v.val % 5^d = k) :
      5 ∣ norm v.val - k := by
    apply Int.dvd_trans div
    apply mod_sub.mp
    rw [e,Int.emod_eq_of_lt (by omega : 0 ≤ k) (by omega)]
  rcases v.property.2 with h|h
  · have := sub 1 (Or.inl rfl) h
    omega
  · have := sub 2 (Or.inr rfl) h
    omega

end Direct
#print axioms Direct.large
#print axioms Direct.mod_sub
#print axioms Direct.mod_mul
#print axioms Direct.mod_add
#print axioms Direct.mod_diff
#print axioms Direct.red_iff
#print axioms Direct.red_red
#print axioms Direct.red_mul
#print axioms Direct.red_norm
#print axioms Direct.red_scalar
#print axioms Direct.scalar_norm
#print axioms Direct.scale_coords
#print axioms Direct.cancel_const
#print axioms Direct.cancel_left
#print axioms Direct.norm_unit
