import WSharp
import WMatrixBridge
import WCycleBounds

/-! End-to-end results for the periodic, translation-invariant W state.
The length obstruction makes no assumption on the trace of A^n.
The dimension minima, in contrast, impose the full list of traces. -/
noncomputable section
namespace WState
open Module Filter Topology

theorem Matrices.sharp {D n : ℕ} {A B : Matrices.Mat D}
    (h : Matrices.represents A B n) : n ≤ D * (D - 1) + 1 := by
  simpa only [Matrices.dimension] using (Matrices.represents_iff.mp h).sharp

namespace Bounds

theorem obstruction : SharpBound := by
  intro n D _ h
  obtain ⟨A,B,H⟩ := h
  simpa using H.represents.sharp

theorem complex_length {D : ℕ} (hD : 2 ≤ D) :
    IsGreatest {n | AdmitsDimension n D} (D * (D - 1) + 1) ∧
    IsGreatest {n | d n ≤ D} (D * (D - 1) + 1) ∧ d (D * (D - 1) + 1) = D :=
  ⟨greatest_length obstruction hD, max_length obstruction hD, endpoint obstruction hD⟩

theorem nonnegative_length {D : ℕ} (hD : 3 ≤ D) :
    IsGreatest {n | AdmitsNonnegative n D} (D * (D - 1) + 1) ∧
    IsGreatest {n | dPlus n ≤ D} (D * (D - 1) + 1) ∧ dPlus (D * (D - 1) + 1) = D :=
  ⟨greatest_nonnegative_length obstruction hD, max_nonnegative_length obstruction hD,
    nonnegative_endpoint obstruction hD⟩

theorem dimension_lower {n : ℕ} (hn : 2 ≤ n) :
    ⌈(1 + Real.sqrt (4 * (n : ℝ) - 3)) / 2⌉₊ ≤ d n ∧ Real.sqrt n ≤ (d n : ℝ) :=
  lower obstruction hn

theorem asymptotic_bounds {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ⌈(1 + Real.sqrt (4 * (n : ℝ) - 3)) / 2⌉₊ ≤ d n ∧
      d n ≤ dPlus n ∧ (dPlus n : ℝ) ≤ Real.sqrt n + (n : ℝ) ^ (1 / 4 + ε) :=
  bounds obstruction hε

theorem leading_constants :
    Tendsto (fun n : ℕ => (d n : ℝ) / Real.sqrt n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (dPlus n : ℝ) / Real.sqrt n) atTop (𝓝 1) :=
  limits obstruction

theorem small_dimensions :
    d 2 = 2 ∧ d 3 = 2 ∧ d 4 = 3 ∧ d 5 = 3 ∧ 3 ≤ d 6 ∧ d 6 ≤ 4 ∧
      d 7 = 3 ∧ d 8 = 4 ∧ d 9 = 4 :=
  small_values obstruction

end Bounds
end WState
