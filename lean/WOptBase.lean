import WCycleBounds

namespace WState.Bounds

/-- A period, a first return length, and a number of full turns. -/
def Coin (n D : ℕ) : Prop :=
  ∃ p b q : ℕ, 2 ≤ p ∧ p ≤ D ∧ 1 ≤ b ∧ b ≤ D ∧ q < b ∧
    Nat.Coprime b p ∧ n = b + q * p

end WState.Bounds
