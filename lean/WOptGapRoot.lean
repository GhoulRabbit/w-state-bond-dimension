import WOptGapSquare

namespace WState.Bounds.Gap

theorem root_estimate {H z a M x y t j : ℝ} (hH : 1 ≤ H) (hz : 4096 * H ^ 4 ≤ z)
    (ha : a = 30 * H ^ 2) (hM : M = z ^ 2 + a)
    (ht : 0 ≤ t) (ht' : t ≤ 2 * (H * z) + 1)
    (hxy : (M + x) * (M + y) = M ^ 2 + z ^ 2 / 2 - a ^ 2 - t)
    (hj : j = x + y) (hj1 : 1 ≤ j) (hju : j ≤ 10 * H ^ 2) :
    abs (|x - j / 2| - z * Real.sqrt (j - 1 / 2)) ≤ 8 * H := by
  obtain ⟨h16,ha0,_,_,hHz⟩ := scale_bounds hH hz ha
  have hz0 : 0 < z := by linarith
  let X := |x - j / 2|
  let Y := z * Real.sqrt (j - 1 / 2)
  have hX : 0 ≤ X := abs_nonneg _
  have hY : z / 2 ≤ Y := by
    have hs : (1 : ℝ) / 2 ≤ Real.sqrt (j - 1 / 2) := by
      apply (Real.le_sqrt (by norm_num) (by linarith)).mpr
      linarith
    unfold Y
    linarith only [mul_le_mul_of_nonneg_left hs hz0.le]
  have hsq : X ^ 2 - Y ^ 2 = (a + j / 2) ^ 2 + t := by
    unfold X Y
    rw [sq_abs, mul_pow, Real.sq_sqrt (by linarith)]
    rw [hj, ← sub_eq_zero]
    linarith only [hxy, congrArg (fun w => w * (x + y)) hM]
  have hs0 : Y ≤ X := by
    by_contra! h
    linarith only [hsq, ht, sq_nonneg (a + j / 2), pow_lt_pow_left₀ h hX (by decide : 2 ≠ 0)]
  have hs1 : (a + j / 2) ^ 2 ≤ z := by
    have hu : a + j / 2 ≤ 35 * H ^ 2 := by linarith
    have hle := pow_le_pow_left₀ (by linarith : 0 ≤ a + j / 2) hu 2
    linarith only [hle, hz, pow_nonneg (show 0 ≤ H by linarith) 4]
  have hzH : z ≤ H * z := by nlinarith
  change |X - Y| ≤ 8 * H
  rw [abs_of_nonneg (sub_nonneg.mpr hs0)]
  apply le_of_mul_le_mul_right _ (show 0 < X + Y by linarith)
  have hsum : z / 2 ≤ X + Y := by linarith
  linarith only [hsq, hs1, ht', hHz, hzH,
    mul_le_mul_of_nonneg_left hsum (show 0 ≤ H by linarith)]

theorem residue_interval {H z P x j L : ℝ} {k : ℤ} (hH : 1 ≤ H)
    (hx : P = z ^ 2 + 30 * H ^ 2 + x - 1)
    (hj : 1 ≤ j) (hju : j ≤ 10 * H ^ 2)
    (hr : abs (|x - j / 2| - z * Real.sqrt (j - 1 / 2)) ≤ 8 * H)
    (hk : |z * Real.sqrt (j - 1 / 2) - L * k| ≤ 1) :
    ∃ r : ℤ, 2 ≤ P - z ^ 2 - L * r ∧ P - z ^ 2 - L * r ≤ 60 * H ^ 2 := by
  have h2 : H ≤ H ^ 2 := by nlinarith
  rw [abs_le] at hk hr
  by_cases hs : 0 ≤ x - j / 2
  · rw [abs_of_nonneg hs] at hr
    exact ⟨k,by linarith,by linarith⟩
  · rw [abs_of_neg (lt_of_not_ge hs)] at hr
    refine ⟨-k, ?_⟩
    rw [Int.cast_neg]
    constructor <;> linarith

end WState.Bounds.Gap
