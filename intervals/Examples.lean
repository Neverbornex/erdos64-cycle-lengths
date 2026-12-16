import Std

/-! Explicit selectors for the even lengths from 2^(18+4j) to 2^(21+6j). -/
namespace Example64

def exponent : Nat → Nat
  | 0 => 18
  | i + 1 => 3 * exponent i / 2 - 6

theorem exponent_growth (i : Nat) : 18 + 3 * i ≤ exponent i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [exponent]
    omega

/-- First index up to the bound meeting the target, or the bound if none does. -/
private def seek (target : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let i := seek target n
    if target ≤ exponent i then i else n + 1

private theorem seek_spec (t n : Nat) :
    (seek t n = n ∨ t ≤ exponent (seek t n)) ∧
      ∀ i, i < seek t n → exponent i < t := by
  induction n with
  | zero => exact ⟨Or.inl rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    rw [seek]
    split
    · next h => exact ⟨Or.inr h, ih.2⟩
    · next h =>
      have eq := ih.1.resolve_right h
      refine ⟨Or.inl rfl, ?_⟩
      intro i hi
      by_cases lt : i < seek t n
      · exact ih.2 i lt
      rw [show i = seek t n by omega]
      exact Nat.lt_of_not_ge h

def sparseIndex (j : Nat) := seek (18 + 4*j) (4*j)

theorem sparse_first (j : Nat) :
    18 + 4*j ≤ exponent (sparseIndex j) ∧
      ∀ i, i < sparseIndex j → exponent i < 18 + 4*j := by
  unfold sparseIndex
  obtain ⟨bound, before⟩ := seek_spec (18 + 4*j) (4*j)
  refine ⟨?_, before⟩
  rcases bound with eq | hi
  · rw [eq]
    have := exponent_growth (4*j)
    omega
  · exact hi

def sparse (j : Nat) : Nat := 2 ^ exponent (sparseIndex j)

private theorem pow_even (e : Nat) (pos : 0 < e) : 2^e % 2 = 0 := by
  cases e with
  | zero => omega
  | succ i => rw [Nat.pow_succ', Nat.mul_mod_right]

theorem sparse_even (j : Nat) : sparse j % 2 = 0 := by
  have := (sparse_first j).1
  exact pow_even _ (by omega)

theorem sparse_lo (j : Nat) : 2^(18+4*j) ≤ sparse j :=
  Nat.pow_le_pow_right (by decide) (sparse_first j).1

theorem sparse_hi (j : Nat) : sparse j ≤ 2^(21+6*j) := by
  unfold sparse
  apply Nat.pow_le_pow_right (by decide)
  have before := (sparse_first j).2
  cases h : sparseIndex j with
  | zero => rw [exponent]; omega
  | succ i =>
    have := before i (by omega)
    rw [exponent]
    omega

theorem sparse_mem (j : Nat) : ∃ i, sparse j = 2^(exponent i) :=
  ⟨sparseIndex j, rfl⟩

/-- The ceiling of (18 + 4*j - 11) / 5. -/
def fifthIndex (j : Nat) : Nat := (11 + 4*j) / 5

theorem fifth_first (j : Nat) :
    18 + 4*j ≤ 11 + 5*fifthIndex j ∧
      ∀ i, i < fifthIndex j → 11 + 5*i < 18 + 4*j := by
  unfold fifthIndex
  constructor
  · omega
  · intro i h
    omega

def fifth (j : Nat) : Nat := 2^(11 + 5*fifthIndex j)

theorem fifth_even (j : Nat) : fifth j % 2 = 0 :=
  pow_even (11 + 5*fifthIndex j) (by omega)

theorem fifth_lo (j : Nat) : 2^(18+4*j) ≤ fifth j :=
  Nat.pow_le_pow_right (by decide) (fifth_first j).1

theorem fifth_hi (j : Nat) : fifth j ≤ 2^(21+6*j) := by
  unfold fifth fifthIndex
  apply Nat.pow_le_pow_right (by decide)
  cases j with
  | zero => decide
  | succ k => omega

theorem fifth_mem (j : Nat) : ∃ i : Nat, fifth j = 2^(11+5*i) :=
  ⟨fifthIndex j, rfl⟩

theorem fifth_cap (j : Nat) : fifth j ≤ 16*2^(18+4*j) := by
  unfold fifth fifthIndex
  rw [show (16 : Nat) = 2^4 by decide, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega

end Example64
