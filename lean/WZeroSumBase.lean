import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Nat.ModEq

namespace WState.Bounds

/-- No nonempty submultiset has sum zero modulo b. -/
def NoZero (b : ℕ) (s : Multiset ℕ) : Prop :=
  ∀ t : Multiset ℕ, t ≤ s → t ≠ 0 → ¬ b ∣ t.sum

end WState.Bounds
