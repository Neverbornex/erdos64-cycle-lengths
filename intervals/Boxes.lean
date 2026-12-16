import Basic

/-!
The box of canonical residue vectors and its two norm classes.
Each scalar takes one of two residues in each block of five.
-/
namespace Direct
open ConstructionAudit.NormAudit

variable {α β : Type}

def cart (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map (Prod.mk x)

theorem cart_mem {x : α} {y : β} {xs : List α} {ys : List β} :
    (x,y) ∈ cart xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  simp [cart,List.mem_flatMap,List.mem_map]

theorem cart_length (xs : List α) (ys : List β) :
    (cart xs ys).length = xs.length * ys.length := by
  unfold cart
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]
    exact Nat.add_comm _ _

theorem cart_nd {xs : List α} {ys : List β} (hx : xs.Nodup) (hy : ys.Nodup) :
    (cart xs ys).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ hy
    intro a b ab eq
    exact ab (congrArg Prod.snd eq)
  · apply List.Pairwise.imp _ hx
    intro a b ab u hu v hv eq
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hv
    exact ab (congrArg Prod.fst eq)

/-- Four independent coordinates, with no repetitions. -/
theorem box_list (d : Nat) :
    ∃ xs : List Q, xs.length = (5^d)^4 ∧ xs.Nodup ∧ ∀ x, Box (5^d) x → x ∈ xs := by
  let base := (List.range (5^d)).map Int.ofNat
  have nd : base.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ List.nodup_range
    intro a b ab e
    exact ab (Int.ofNat_inj.mp e)
  have cover (x : Int) (h : x % (5^d) = x) : x ∈ base := by
    have pos : (0 : Int) < 5^d := Int.pow_pos (by decide)
    have lo := Int.emod_nonneg x (Int.ne_of_gt pos)
    have hi := Int.emod_lt_of_pos x pos
    rw [h] at lo hi
    have cast : ((5^d : Nat) : Int) = 5^d := Int.natCast_pow 5 d
    rw [← cast] at hi
    apply List.mem_map.mpr
    exact ⟨x.toNat,List.mem_range.mpr (by omega), Int.toNat_of_nonneg lo⟩
  refine ⟨cart base (cart base (cart base base)),?_,cart_nd nd (cart_nd nd (cart_nd nd nd)),?_⟩
  · have len : base.length = 5^d := by simp [base]
    rw [cart_length,cart_length,cart_length,len]
    simp only [Nat.pow_succ (5^d),Nat.pow_zero,Nat.one_mul,Nat.mul_assoc]
  · rintro ⟨a,b,c,e⟩ h
    simp only [Box,red,Prod.mk.injEq] at h
    exact cart_mem.mpr ⟨cover _ h.1,cart_mem.mpr ⟨cover _ h.2.1,
      cart_mem.mpr ⟨cover _ h.2.2.1,cover _ h.2.2.2⟩⟩⟩

theorem boxes (d : Nat) (_hd : 0 < d) :
    ∃ xs : List Q, xs.length = (5^d)^4 ∧ ∀ x, Box (5^d) x → x ∈ xs := by
  obtain ⟨xs,len,_,cov⟩ := box_list d
  exact ⟨xs,len,cov⟩

theorem vertices (d : Nat) (_hd : 0 < d) :
    ∃ vs : List (Vertex d), vs.Nodup ∧ ∀ v, v ∈ vs := by
  obtain ⟨xs,_,nd,cov⟩ := box_list d
  letI dec (x : Q) : Decidable (Valid d x) := by unfold Valid Box; infer_instance
  let valid (x : Q) := decide (Valid d x)
  let good := xs.filter valid
  have ok (x : Q) (h : x ∈ good) : Valid d x :=
    of_decide_eq_true (List.mem_filter.mp h).2
  let vs := good.attachWith (Valid d) ok
  refine ⟨vs,?_,?_⟩
  · have back : vs.map Subtype.val = good := by
      simpa only [List.map_id] using (List.attachWith_map_val (f := id) ok)
    have mapped : (vs.map Subtype.val).Nodup := back.symm ▸ (List.Pairwise.filter valid nd)
    apply List.Pairwise.imp _ (List.pairwise_map.mp mapped)
    intro x y ne eq
    exact ne (congrArg Subtype.val eq)
  · intro v
    apply (List.mem_attachWith ok v).mpr
    exact List.mem_filter.mpr ⟨cov _ v.property.1,decide_eq_true v.property⟩

theorem scales (d : Nat) (hd : 0 < d) :
    ∃ ss : List Int, ss.Nodup ∧ ss.length * 5 = 2 * 5^d ∧ ∀ s, s ∈ ss → Scale d s := by
  let n : Nat := 5^(d-1)
  have count : 5^d = n*5 := by
    unfold n
    exact (congrArg (fun k => 5^k) (show d = (d-1)+1 by omega)).trans (Nat.pow_succ 5 _)
  have cast : (5 : Int)^d = (n : Int)*5 := by
    have eq : ((5^d : Nat) : Int) = 5^d := Int.natCast_pow 5 d
    rw [← eq,count,Int.natCast_mul]
    rfl
  let block (a : Int) := (List.range n).map fun k : Nat => (k : Int)*5+a
  have nd (a : Int) : (block a).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ List.nodup_range
    intro x y ne h
    exact ne (by omega)
  refine ⟨block 1 ++ block 2,?_,?_,?_⟩
  · refine List.pairwise_append.mpr ⟨nd 1,nd 2,?_⟩
    intro a ha b hb eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    omega
  · simp only [List.length_append,block,List.length_map,List.length_range]
    omega
  · intro s hs
    unfold Scale
    rw [cast]
    rcases List.mem_append.mp hs with h|h <;>
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h <;>
      have := List.mem_range.mp hk <;> omega

end Direct

#print axioms Direct.cart_mem
#print axioms Direct.cart_length
#print axioms Direct.cart_nd
#print axioms Direct.box_list
#print axioms Direct.boxes
#print axioms Direct.vertices
#print axioms Direct.scales
