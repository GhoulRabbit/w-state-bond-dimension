import WOptGapDensity
import WNonnegative

open Filter Topology
namespace WState.Bounds

/-- A quantitative version of the exceptional-set bound. Its constant is
independent of the power saving, including when that power is negative. -/
theorem density_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, 1 ≤ N →
      ((Gap.exceptional (1 / 4 - ε) N).card : ℝ) / N ≤
        C * (N : ℝ) ^ (-(2 * min ε (1 / 4))) := coin_necessary.density_rate

/-- Natural density is taken using the initial segments {0, ..., N - 1}. -/
theorem density_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ => (((Finset.range N).filter
      (fun n => (dPlus n : ℝ) - Real.sqrt n ≤ (n : ℝ) ^ (1 / 4 - ε))).card : ℝ) / N)
      atTop (𝓝 0) := coin_necessary.density_zero hε

end WState.Bounds
