import WOptGapDensityCount

namespace WState.Bounds.Gap

theorem count_rate {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (h : ∀ n : ℕ, M ≤ n → Coin n (dPlus n))
    {s t : ℝ} (hst : s ≤ t) (ht : 0 ≤ t) (ht' : t ≤ 1 / 4) :
    ((exceptional s N).card : ℝ) ≤ ((M : ℝ) + 9882) * (N : ℝ) ^ (1 / 2 + (t + t)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hr : 1 ≤ (N : ℝ) ^ t := Real.one_le_rpow hN1 ht
  have hu : 2 * (width N t : ℝ) + 1 ≤ 9 * (N : ℝ) ^ t := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ (N : ℝ) ^ t by positivity)
    unfold width
    push_cast
    linarith
  have hm : (Nat.sqrt N : ℝ) ≤ Real.sqrt N :=
    (Real.le_sqrt (by positivity) hN0.le).mpr (by exact_mod_cast Nat.sqrt_le' N)
  have hm1 : 1 ≤ Real.sqrt N := by
    exact (Real.le_sqrt (by norm_num) hN0.le).mpr (by linarith)
  have hm' : (Nat.sqrt N : ℝ) + 1 ≤ 2 * Real.sqrt N := by linarith
  have hc := (Nat.cast_le (α := ℝ)).mpr (count_bound (N := N) hM h hst ht ht')
  push_cast at hc
  refine hc.trans ?_
  have hmain : ((Nat.sqrt N : ℝ) + 1) *
      (61 * ((2 * (width N t : ℝ) + 1) * (2 * (width N t : ℝ) + 1))) ≤
      9882 * (N : ℝ) ^ (1 / 2 + (t + t)) := by
    have hs := mul_le_mul hu hu (by positivity) (by positivity)
    refine (mul_le_mul hm' (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 61))
      (by positivity) (by positivity)).trans ?_
    rw [Real.rpow_add hN0, Real.rpow_add hN0, Real.sqrt_eq_rpow]
    exact le_of_eq (by ring)
  have hconst : (M : ℝ) ≤ (M : ℝ) * (N : ℝ) ^ (1 / 2 + (t + t)) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hN1 (by linarith))
  rw [add_mul (M : ℝ) 9882]
  exact add_le_add hconst hmain

theorem density_rate {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (h : ∀ n : ℕ, M ≤ n → Coin n (dPlus n))
    {s t : ℝ} (hst : s ≤ t) (ht : 0 ≤ t) (ht' : t ≤ 1 / 4) :
    ((exceptional s N).card : ℝ) / N ≤
      ((M : ℝ) + 9882) * (N : ℝ) ^ (-(1 / 2 - 2 * t)) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine (div_le_div_of_nonneg_right (count_rate hM hN h hst ht ht') hN0.le).trans ?_
  rw [show -(1 / 2 - 2 * t) = 1 / 2 + (t + t) - 1 by ring,
    Real.rpow_sub_one hN0.ne', mul_div_assoc]

end WState.Bounds.Gap
