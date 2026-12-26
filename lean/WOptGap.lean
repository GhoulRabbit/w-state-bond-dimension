import WOptFormula
import WOptGapWitness

open Filter
namespace WState.Bounds

/-- Quantitative lower fluctuations with an explicit universal constant. -/
theorem CoinNecessary.frequent_log_gap (h : CoinNecessary) :
    ∃ᶠ n : ℕ in atTop,
      (1 / 24 : ℝ) * ((n : ℝ) * Real.log n) ^ (1 / 4 : ℝ) ≤
        (dPlus n : ℝ) - Real.sqrt n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h.eventually_minimum
  apply frequently_atTop.2
  intro M
  let H := M + N + 1
  obtain ⟨n,hn,hw⟩ := Gap.witness (H := H) (by unfold H; omega)
  have h1 : M ≤ n := by unfold H at hn; omega
  have h2 : N ≤ n := by unfold H at hn; omega
  exact ⟨n,h1,(hw _ (hN n h2)).1⟩

theorem CoinNecessary.log_gap (h : CoinNecessary) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop,
      c * ((n : ℝ) * Real.log n) ^ (1 / 4 : ℝ) ≤ (dPlus n : ℝ) - Real.sqrt n :=
  ⟨1 / 24, by norm_num, h.frequent_log_gap⟩

/-- Every fixed multiple of the quarter power is exceeded arbitrarily late. -/
theorem CoinNecessary.frequent_quarter_gap (h : CoinNecessary) (C : ℝ) :
    ∃ᶠ n : ℕ in atTop,
      Real.sqrt n + C * (n : ℝ) ^ (1 / 4 : ℝ) < (dPlus n : ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h.eventually_minimum
  obtain ⟨K,hK⟩ := exists_nat_gt (2 * C)
  apply frequently_atTop.2
  intro M
  let H := M + N + K + 1
  obtain ⟨n,hn,hw⟩ := Gap.witness (H := H) (by unfold H; omega)
  have h1 : M ≤ n := by unfold H at hn; omega
  have h2 : N ≤ n := by unfold H at hn; omega
  have h3 : 0 < n := by unfold H at hn; omega
  have h4 : K ≤ H := by unfold H; omega
  have hc : 2 * C < H := hK.trans_le (Nat.cast_le.mpr h4)
  have hpos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
  refine ⟨n,h1,?_⟩
  linarith only [(hw _ (hN n h2)).2, mul_lt_mul_of_pos_right hc hpos]

theorem CoinNecessary.no_uniform_quarter_bound (h : CoinNecessary) :
    ¬ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (dPlus n : ℝ) ≤ Real.sqrt n + C * (n : ℝ) ^ (1 / 4 : ℝ) := by
  rintro ⟨C,hC⟩
  obtain ⟨M,hM⟩ := eventually_atTop.1 hC
  obtain ⟨n,hn,he⟩ := frequently_atTop.1 (h.frequent_quarter_gap C) M
  exact not_lt_of_ge (hM n hn) he

end WState.Bounds
