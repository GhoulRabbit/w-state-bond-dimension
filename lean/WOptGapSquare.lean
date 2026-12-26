import WOptBase

/-! Geometry of representations close to a square. -/
namespace WState.Bounds.Gap

/-- A rectangular product close to M², with both factors bounded from above,
forces both factors to be close to M from below as well. -/
theorem window {P Q B M T N : ℝ} (hM : 0 < M) (hT : 0 < T)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hqb : Q < B)
    (hpM : P ≤ M + T) (hbM : B ≤ M + T)
    (he : N = B + Q * P) (hN : M ^ 2 ≤ N) :
    |P + 1 - M| ≤ T + 1 ∧ |Q - M| ≤ T + 1 ∧ B - Q ≤ 2 * T + 1 := by
  have hmt := add_pos hM hT
  have hp' : M - T ≤ P + 1 := by
    apply le_of_mul_le_mul_right _ hmt
    linarith only [mul_le_mul_of_nonneg_right (hqb.le.trans hbM) hp, hbM, he, hN, sq_nonneg T]
  have hq' : M - T ≤ Q + 1 := by
    apply le_of_mul_le_mul_right _ hmt
    linarith only [mul_le_mul_of_nonneg_left hpM hq, hbM, he, hN, sq_nonneg T]
  rw [abs_le, abs_le]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩

theorem scale_bounds {H z a : ℝ} (hH : 1 ≤ H) (hz : 4096 * H ^ 4 ≤ z)
    (ha : a = 30 * H ^ 2) :
    16 * H ≤ z ∧ 0 ≤ a ∧ a ≤ z ∧ a ^ 2 ≤ z ∧ 1 ≤ H * z := by
  have h2 : H ≤ H ^ 2 := by nlinarith
  have h4 : H ^ 2 ≤ H ^ 4 := by nlinarith [sq_nonneg (H ^ 2 - 1)]
  have h16 : 16 * H ≤ z := by linarith
  subst a
  refine ⟨h16, by positivity, by linarith, ?_, ?_⟩
  · linarith [show (30 * H ^ 2) ^ 2 = 900 * H ^ 4 by ring]
  · nlinarith

theorem square_range {H z a M N : ℝ} (hH : 1 ≤ H) (hz : 4096 * H ^ 4 ≤ z)
    (ha : a = 30 * H ^ 2) (hM : M = z ^ 2 + a)
    (hN : N = M ^ 2 + z ^ 2 / 2 - a ^ 2) :
    M ^ 2 ≤ N ∧ N ≤ (M + 1) ^ 2 ∧ H ≤ N ∧ M + 1 ≤ (2 * z) ^ 2 := by
  obtain ⟨h16,ha0,haz,haz2,_⟩ := scale_bounds hH hz ha
  have hz2 : 16 * z ≤ z ^ 2 := by nlinarith
  have hm : H ≤ M := by linarith
  have hlow : M ^ 2 ≤ N := by linarith
  exact ⟨hlow, by linarith [sq_nonneg a], by nlinarith, by linarith⟩

theorem sum_range {H z a M x y t : ℝ} (hH : 1 ≤ H) (hz : 4096 * H ^ 4 ≤ z)
    (ha : a = 30 * H ^ 2) (hM : M = z ^ 2 + a)
    (hx : |x| ≤ H * z + 1) (hy : |y| ≤ H * z + 1)
    (ht : 0 ≤ t) (ht' : t ≤ 2 * (H * z) + 1)
    (hxy : (M + x) * (M + y) = M ^ 2 + z ^ 2 / 2 - a ^ 2 - t)
    (hpos : 0 ≤ (M + x) + (M + y)) :
    0 < x + y ∧ x + y ≤ 10 * H ^ 2 := by
  obtain ⟨h16,ha0,_,haz2,hHz⟩ := scale_bounds hH hz ha
  have hz0 : 0 < z := by linarith
  have hz2 : 16 * z ≤ z ^ 2 := by nlinarith
  have hprod : M ^ 2 < (M + x) * (M + y) := by
    linarith only [hxy, haz2, ht', hHz, mul_le_mul_of_nonneg_right h16 hz0.le, hz2, hz0]
  have hsum : 0 < x + y := by
    by_contra! hn
    have hx' : (M + x) + (M + y) ≤ 2 * M := by linarith
    linarith only [hprod, sq_nonneg (x - y), pow_le_pow_left₀ hpos hx' 2]
  have hxy' : -(2 * (H * z)) ^ 2 ≤ x * y := by
    have hh := mul_le_mul (hx.trans (show H * z + 1 ≤ 2 * (H * z) by linarith))
      (hy.trans (show H * z + 1 ≤ 2 * (H * z) by linarith)) (abs_nonneg _) (by linarith)
    rw [← abs_mul, ← pow_two, abs_le] at hh
    exact hh.1
  refine ⟨hsum, ?_⟩
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hz0)
  have hm : z ^ 2 ≤ M := by linarith
  have h1 : 1 ≤ H ^ 2 := by nlinarith
  linarith only [hxy, hxy', ht, sq_nonneg a,
    mul_le_mul_of_nonneg_left hm hsum.le, mul_le_mul_of_nonneg_right h1 (sq_nonneg z),
    sq_nonneg z]

end WState.Bounds.Gap
