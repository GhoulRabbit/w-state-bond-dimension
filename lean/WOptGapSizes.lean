import WOptGapSquare

namespace WState.Bounds.Gap

theorem bound_z {L H v : ℕ} (hH : 1 ≤ H) (hL : L ≤ 2 ^ (436 * H ^ 2))
    (hv : v ≤ L ^ (10 * H ^ 2)) :
    2 * (2 * (L * v)) ≤ 2 ^ (5000 * H ^ 4) := by
  have hpow : 2 + (436 * H ^ 2 + 436 * H ^ 2 * (10 * H ^ 2)) ≤ 5000 * H ^ 4 := by
    have h2 : 1 ≤ H ^ 2 := Nat.one_le_pow _ _ hH
    have h4 : H ^ 2 ≤ H ^ 4 := Nat.pow_le_pow_right hH (by decide)
    linarith
  rw [← mul_assoc, show 2 * 2 = (2 : ℕ) ^ 2 by decide]
  refine (Nat.mul_le_mul_left (2 ^ 2)
    (Nat.mul_le_mul hL (hv.trans (Nat.pow_le_pow_left hL _)))).trans ?_
  rw [← pow_mul, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) hpow

theorem height_bound {n z H : ℕ} (hn : 1 ≤ n) (hnz : (n : ℝ) ≤ (2 * (z : ℝ)) ^ 4)
    (hz : 2 * z ≤ 2 ^ (5000 * H ^ 4)) : Real.log n ≤ 20000 * (H : ℝ) ^ 4 := by
  have hz' : 2 * (z : ℝ) ≤ 2 ^ (5000 * H ^ 4) := by exact_mod_cast hz
  have hbound := hnz.trans (pow_le_pow_left₀ (by positivity) hz' 4)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog := Real.log_le_log hn' hbound
  rw [Real.log_pow, Real.log_pow] at hlog
  have h2 : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  push_cast at hlog
  linarith only [hlog, mul_le_mul_of_nonneg_left h2 (pow_nonneg (Nat.cast_nonneg H) 4)]

theorem quarter_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ b ^ 4) :
    a ^ (1 / 4 : ℝ) ≤ b := by
  refine (Real.rpow_le_rpow ha h (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans ?_
  have he := Real.pow_rpow_inv_natCast hb (by decide : 4 ≠ (0 : ℕ))
  norm_num only [Nat.cast_ofNat, one_div] at he ⊢
  exact he.le

theorem quarter_log_le {n z H : ℕ} (hn : 1 ≤ n) (hnz : (n : ℝ) ≤ (2 * (z : ℝ)) ^ 4)
    (hz : 2 * z ≤ 2 ^ (5000 * H ^ 4)) :
    ((n : ℝ) * Real.log n) ^ (1 / 4 : ℝ) ≤ 24 * (H : ℝ) * z := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := Real.log_nonneg hn'
  apply quarter_le (by positivity) (by positivity)
  refine (mul_le_mul hnz (height_bound hn hnz hz) hlog (by positivity)).trans ?_
  linarith only [mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) H) 4)
    (pow_nonneg (Nat.cast_nonneg (α := ℝ) z) 4)]

end WState.Bounds.Gap
