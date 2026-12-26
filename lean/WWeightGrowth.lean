import WWeightFinite
import WWeightRestriction
import Mathlib.Analysis.Asymptotics.Theta

/-! Theta estimates with a varying alphabet, allowing either edge
of the weight interval and a bounded varying distance from it. -/
noncomputable section
namespace WState.Weight
open Filter Asymptotics

theorem theta_of_bounds {f : ℕ → ℕ} (K : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, Real.sqrt n / 2 ≤ f n ∧
      (f n : ℝ) ≤ 2*(K:ℝ)*Real.sqrt n) :
    (fun n => (f n:ℝ)) =Θ[atTop] (fun n => Real.sqrt n) := by
  constructor
  · apply IsBigO.of_bound (2*(K:ℝ))
    filter_upwards [h] with n hn
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hn.2
  apply IsBigO.of_bound 2
  filter_upwards [h] with n hn
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  linarith [hn.1]

theorem variable_theta (K : ℕ) (q k : ℕ → ℕ)
    (h : ∀ᶠ n : ℕ in atTop, 1 ≤ q n ∧ 1 ≤ k n ∧ k n < n*q n ∧
      smaller (k n) (q n) n ≤ K) :
    ((fun n => (d (k n) (q n) n:ℝ)) =Θ[atTop] (fun n => Real.sqrt n)) ∧
    ((fun n => (dPlus (k n) (q n) n:ℝ)) =Θ[atTop] (fun n => Real.sqrt n)) := by
  have hb : ∀ᶠ n : ℕ in atTop, Real.sqrt n / 2 ≤ d (k n) (q n) n ∧
      d (k n) (q n) n ≤ dPlus (k n) (q n) n ∧
      (dPlus (k n) (q n) n:ℝ) ≤ 2*(K:ℝ)*Real.sqrt n := by
    filter_upwards [h,uniform_bounds] with n hn hu
    obtain ⟨hq,hk,hl,hK⟩ := hn
    obtain ⟨h₁,h₂,h₃⟩ := hu (q n) (k n) hq hk hl
    refine ⟨le_trans ?_ h₁,h₂,h₃.trans ?_⟩
    · have hs := Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
      have ht := Real.sq_sqrt (show (0:ℝ) ≤ (n+1)/2 by positivity)
      nlinarith [Real.sqrt_nonneg (((n:ℝ)+1)/2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hK) (by norm_num)) (Real.sqrt_nonneg _)
  constructor
  · apply theta_of_bounds K
    filter_upwards [hb] with n hn
    exact ⟨hn.1,(Nat.cast_le.mpr hn.2.1).trans hn.2.2⟩
  apply theta_of_bounds K
  filter_upwards [hb] with n hn
  exact ⟨hn.1.trans (Nat.cast_le.mpr hn.2.1),hn.2.2⟩

theorem fixed_theta {k : ℕ} (hk : 1 ≤ k) (q : ℕ → ℕ)
    (hq : ∀ᶠ n in atTop, 1 ≤ q n) :
    ((fun n => (d k (q n) n:ℝ)) =Θ[atTop] (fun n => Real.sqrt n)) ∧
    ((fun n => (dPlus k (q n) n:ℝ)) =Θ[atTop] (fun n => Real.sqrt n)) := by
  apply variable_theta k q (fun _ => k)
  filter_upwards [hq,eventually_gt_atTop k] with n hn hl
  exact ⟨hn,hk,hl.trans_le (by simpa using Nat.mul_le_mul_left n hn),min_le_left _ _⟩

theorem dicke_theta {k : ℕ} (hk : 1 ≤ k) :
    ((fun n => (dickeD k n:ℝ)) =Θ[atTop] (fun n => Real.sqrt n)) ∧
    ((fun n => (dickePlus k n:ℝ)) =Θ[atTop] (fun n => Real.sqrt n)) := by
  have h := fixed_theta hk (fun _ => 1) (Eventually.of_forall (fun _ => le_rfl))
  simp_rw [fun n => (dicke_minima k n).1,fun n => (dicke_minima k n).2] at h
  exact h

end WState.Weight
