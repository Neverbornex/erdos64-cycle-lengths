import Std

/- Arithmetic implications in sections 18, 20 and 21.
   These statements take graph counts as hypotheses. -/
namespace Boundary

theorem interval (P Q t l w k delta A B total : Nat)
    (balance : Q + w = t + l) (price : P + delta = Q + total)
    (low : A + Q ≤ 2*P + k) (high : B = Q + k + 2*total + t)
    (budget : l ≤ k ∧ k ≤ Q) :
    A ≤ 2*P ∧ 2*P ≤ B := by omega

theorem pairingOrder (n s q u t r : Nat)
    (groups : 3*q ≤ 3*t + 2*r + 1)
    (omitted : u ≥ q+r) (size : 2*s + u + t = n + 2*q) :
    2*s ≤ n := by omega

theorem ringOrder (n s q u t r : Nat)
    (groups : 3*q ≤ 3*t + 2*r + 7)
    (omitted : u ≥ q+r+3) (size : 2*s + u + t = n + 2*q) :
    2*s ≤ n := by omega

theorem ringLoss (P Q t l w k delta A B total e : Nat)
    (balance : Q + w = t + l + e) (price : P + delta = Q + total)
    (low : A + Q ≤ 2*P + k) (high : B = Q + k + 2*total + t)
    (budget : l ≤ k ∧ k ≤ Q) (few : e ≤ 2)
    (turn : e = 2 → l+1 ≤ k)
    (avoid : ¬(A ≤ 2*P ∧ 2*P ≤ B)) :
    w = 0 ∧ delta = 0 ∧ B+1 = 2*P ∧
    ((e = 1 ∧ k = l) ∨ (e = 2 ∧ k = l+1)) := by omega

theorem parity (P Q t l total : Nat)
    (bal : Q = t+l+1) (cost : P = Q+total)
    (h : total % 2 = t % 2) (he : P % 2 = 0) :
    l % 2 = 1 := by omega

theorem detour (P B d g W : Nat)
    (price : B+d = 2*P) (range : d ≤ g ∧ g ≤ d+W)
    (width : W ≤ B) :
    ∃ j ≤ W, B-j+g = 2*P := by
  refine ⟨g-d, ?_, ?_⟩ <;> omega

theorem exception (P Q t l a b c W : Nat)
    (balance : Q = t+l+1) (ends : Q ≥ 2*l+2) (odd : l%2 = 1)
    (mix : t = a+b+c) (cost : P = Q + a+3*b+7*c)
    (power : P%4 = 0) (width : a+3*b+9*c ≤ W ∧ W ≤ 3) :
    P = 8 ∧ Q = 5 ∧ l = 1 ∧ t = 3 ∧ a = 3 ∧ b = 0 ∧ c = 0 ∧ W = 3 := by
  have hl : l ≥ 1 := by omega
  have ht : t ≥ 2 := by omega
  have hbc : b = 0 ∧ c = 0 := by omega
  have hll : l = 1 := by omega
  have hp : P = 8 := by omega
  omega

#print axioms interval
#print axioms pairingOrder
#print axioms ringOrder
#print axioms ringLoss
#print axioms parity
#print axioms detour
#print axioms exception
end Boundary
