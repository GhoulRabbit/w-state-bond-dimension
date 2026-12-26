import WNonnegative
import WOptGap

open Filter
namespace WState.Bounds

theorem frequent_log_gap :
    ∃ᶠ n : ℕ in atTop,
      (1 / 24 : ℝ) * ((n : ℝ) * Real.log n) ^ (1 / 4 : ℝ) ≤
        (dPlus n : ℝ) - Real.sqrt n := coin_necessary.frequent_log_gap

theorem no_uniform_quarter_bound :
    ¬ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (dPlus n : ℝ) ≤ Real.sqrt n + C * (n : ℝ) ^ (1 / 4 : ℝ) :=
  coin_necessary.no_uniform_quarter_bound

end WState.Bounds
