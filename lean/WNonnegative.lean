import WWalk
import WSwap
import WPrune
import WZeroClass
import WOptFormula

/-! Exact criterion and optimization for nonnegative periodic representations. -/
open Filter Topology
noncomputable section
namespace WState.Bounds

theorem coin_necessary : CoinNecessary := by
  intro n D hD hn h
  have hn' : 2 ≤ n := by
    have := Nat.pow_le_pow_left hD 2
    omega
  obtain ⟨R,C,hr,hc,ha,he,hh⟩ := walk_supports hn' h
  have hu := unrepeatable_of_walk he hh
  refine arithmetic_coin hD hn (Finset.card_pos.mpr hr) ?_ he ?_
    (hu.base hc ha) (hu.long hr hc ha) (hu.all_large hc) (cycle_swap hD hr hc ha he hh)
  · simpa using Finset.card_le_univ R
  · intro r hmem
    obtain ⟨S,hs,rfl⟩ := Multiset.mem_map.mp hmem
    exact ⟨Finset.card_pos.mpr (hc S hs), by simpa using Finset.card_le_univ S⟩

theorem dense_iff {n D : ℕ} (hD : 200 ≤ D) (hd : 100 * n ≥ 99 * D ^ 2) :
    AdmitsNonnegative n D ↔ Coin n D :=
  coin_necessary.dense_iff hD hd

theorem eventually_iff :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, AdmitsNonnegative n D ↔ Coin n D :=
  coin_necessary.eventually_iff

theorem finite_search :
    ∀ᶠ n : ℕ in atTop,
      IsLeast {m : ℕ | ∃ p : ℕ, 2 ≤ p ∧ p ≤ n ∧ n.Coprime p ∧
        m = max p (n - p * ((n - 1) / (p + 1)))} (dPlus n) :=
  coin_necessary.finite_search

theorem eventually_binary_minimum (R : Type*) [Semiring R] :
    ∀ᶠ n : ℕ in atTop, ∃ A B : CycleMatrices.Mat (dPlus n) R,
      CycleMatrices.binary A ∧ CycleMatrices.binary B ∧ CycleMatrices.exactTrace A B n :=
  coin_necessary.eventually_binary_minimum R

end WState.Bounds
