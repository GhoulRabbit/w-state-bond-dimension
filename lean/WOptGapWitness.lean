import WOptGapExclude
import WOptGapSizes
import WOptCost

namespace WState.Bounds.Gap

/-- A quantitative obstruction for the arithmetic construction, independent
of the graph-theoretic converse. -/
theorem witness {H : ℕ} (hH : 1 ≤ H) :
    ∃ n : ℕ, H ≤ n ∧ ∀ D : ℕ, Coin n D →
      (1 / 24 : ℝ) * ((n : ℝ) * Real.log n) ^ (1 / 4 : ℝ) ≤ (D : ℝ) - Real.sqrt n ∧
      (H : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * ((D : ℝ) - Real.sqrt n) := by
  obtain ⟨L,hLlo,hLhi,hL⟩ := modulus_exists hH
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hLlo
  obtain ⟨v,hv,hv',happrox⟩ := simultaneous_sqrt hL0 (10 * H ^ 2)
  let z := 2 * (L * v)
  let m := z ^ 2 + 30 * H ^ 2
  let n := z ^ 2 * (z ^ 2 + 2 * (30 * H ^ 2)) + 2 * (L * v) ^ 2
  have hzL : L ∣ z := dvd_mul_of_dvd_right (dvd_mul_right L v) 2
  have hnL : L ∣ n :=
    dvd_add (dvd_mul_of_dvd_left (dvd_pow hzL (by decide : 2 ≠ 0)) _)
      (dvd_mul_of_dvd_right (dvd_pow (dvd_mul_right L v) (by decide : 2 ≠ 0)) _)
  have hzl : 4096 * H ^ 4 ≤ z := by
    have hh : L ≤ L * v := Nat.le_mul_of_pos_right L hv
    unfold z
    omega
  have hH' : 1 ≤ (H : ℝ) := by exact_mod_cast hH
  have hz' : 4096 * (H : ℝ) ^ 4 ≤ z := by exact_mod_cast hzl
  have hm' : (m : ℝ) = (z : ℝ) ^ 2 + 30 * (H : ℝ) ^ 2 := by
    unfold m
    push_cast
    rfl
  have hn' : (n : ℝ) = (m : ℝ) ^ 2 + (z : ℝ) ^ 2 / 2 - (30 * (H : ℝ) ^ 2) ^ 2 := by
    unfold n m z
    push_cast
    ring
  have hno : ¬ Coin n (m + H * z) := exclude hH hzl hL hnL hzL rfl hn' happrox
  obtain ⟨_,hup,hlo,hscale⟩ := square_range hH' hz' rfl hm' hn'
  have hHn : H ≤ n := by exact_mod_cast hlo
  have hnz : (n : ℝ) ≤ (2 * (z : ℝ)) ^ 4 := by
    refine hup.trans ((pow_le_pow_left₀ (by positivity) hscale 2).trans ?_)
    rw [← pow_mul]
  have hq := quarter_le (Nat.cast_nonneg n) (by positivity) hnz
  have hl := quarter_log_le (hH.trans hHn) hnz (bound_z hH hLhi hv')
  refine ⟨n,hHn,?_⟩
  intro D hD
  have hlt : m + H * z < D := lt_of_not_ge (fun he => hno (hD.mono he))
  have hD' : (m : ℝ) + (H : ℝ) * z + 1 ≤ D := by
    exact_mod_cast (Nat.succ_le_of_lt hlt)
  have hsqrt : Real.sqrt n ≤ m + (1 : ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity,hup⟩
  constructor
  · linarith only [hl, hD', hsqrt]
  · linarith only [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) H), hD', hsqrt]

end WState.Bounds.Gap
