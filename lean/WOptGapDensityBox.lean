import WOptGapSquare
import Mathlib.Data.Nat.Sqrt

namespace WState.Bounds.Gap

/-- For numbers between two consecutive squares the sum of the shifted
factors varies in a fixed interval, even at the quarter-power scale. -/
theorem bounded_shift {P Q B M N R : ℝ} (hM : 1 ≤ M) (hR : 1 ≤ R)
    (hR' : R ^ 2 ≤ M + 1) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hqb : Q < B)
    (hpM : P ≤ M + (R + 1)) (hbM : B ≤ M + (R + 1))
    (he : N = B + Q * P) (hN : M ^ 2 ≤ N) (hN' : N ≤ (M + 1) ^ 2) :
    |P + 1 - M| ≤ R + 2 ∧ B - Q ≤ 2 * (R + 2) ∧
      |P + 1 + Q - 2 * M| ≤ 30 := by
  obtain ⟨hx,hy,hw⟩ := window (by linarith) (by linarith) hp hq hqb hpM hbM he hN
  have hx' : |P + 1 - M| ≤ 3 * R := by linarith
  have hy' : |Q - M| ≤ 3 * R := by linarith
  have hxy := mul_le_mul hx' hy' (abs_nonneg _) (by linarith)
  rw [← abs_mul, abs_le] at hxy
  have hw' : B - Q ≤ 10 * M := by nlinarith
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < M by linarith)
    linarith only [hxy.2, hM, hR', hN, he, hw']
  · apply le_of_mul_le_mul_right _ (show 0 < M by linarith)
    linarith only [hxy.1, hM, hR', hN', he, hqb]

/-- The square of any lower power of n is at most the next integer above √n. -/
theorem rpow_square_bound {n : ℕ} {s : ℝ} (hn : 1 ≤ n) (hs : s ≤ 1 / 4) :
    ((n : ℝ) ^ s) ^ 2 ≤ (Nat.sqrt n : ℝ) + 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (n : ℝ) ≤ ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' n).le
  have h := Real.sqrt_le_iff.mpr ⟨by positivity,hm'⟩
  rw [Real.sqrt_eq_rpow] at h
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  exact (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num; linarith : s * (↑(2 : ℕ) : ℝ) ≤ 1 / 2)).trans h

end WState.Bounds.Gap
