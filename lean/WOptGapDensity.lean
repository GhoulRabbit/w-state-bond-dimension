import WOptFormula
import WOptGapDensityRate

open Filter Topology
namespace WState.Bounds

/-- A quantitative version of the exceptional-set bound. Its constant is
independent of the power saving, including when that power is negative. -/
theorem CoinNecessary.density_rate (h : CoinNecessary) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, 1 ≤ N →
      ((Gap.exceptional (1 / 4 - ε) N).card : ℝ) / N ≤
        C * (N : ℝ) ^ (-(2 * min ε (1 / 4))) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 h.eventually_minimum
  refine ⟨((M+1 : ℕ) : ℝ) + 9882, by positivity, ?_⟩
  intro ε hε N hN
  let t := 1 / 4 - min ε (1 / 4)
  have ht : 0 ≤ t := sub_nonneg.mpr (min_le_right _ _)
  have ht' : t ≤ 1 / 4 := sub_le_self _ (le_min hε.le (by norm_num))
  have hst : 1 / 4 - ε ≤ t := sub_le_sub_left (min_le_left _ _) _
  have hmin : ∀ n : ℕ, M + 1 ≤ n → Coin n (dPlus n) := fun n hn => hM n (by omega)
  rw [show 2 * min ε (1 / 4) = 1 / 2 - 2 * t by unfold t; ring]
  exact Gap.density_rate (by omega) hN hmin hst ht ht'

/-- Natural density is taken using the initial segments {0, ..., N - 1}. -/
theorem CoinNecessary.density_zero (h : CoinNecessary) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ => (((Finset.range N).filter
      (fun n => (dPlus n : ℝ) - Real.sqrt n ≤ (n : ℝ) ^ (1 / 4 - ε))).card : ℝ) / N)
      atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := h.density_rate
  have hp : 0 < 2 * min ε (1 / 4) := by positivity
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(2 * min ε (1 / 4)))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-(2 * min ε (1 / 4))))
      atTop (𝓝 0) := by simpa only [mul_zero] using ht.const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards with N
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact hC ε hε N hN

end WState.Bounds
