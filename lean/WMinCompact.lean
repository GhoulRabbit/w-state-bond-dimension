import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section
open Matrix Filter Topology
namespace WState
namespace Balance
attribute [local instance] Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Sum of squared Frobenius norms. All norm instances in this file are local. -/
def energy (P : κ → Matrix ι ι ℂ) : ℝ := ∑ a, ‖P a‖ ^ 2

theorem energy_continuous : Continuous (energy (κ := κ) (ι := ι)) :=
  continuous_finsetSum _ fun a _ => (continuous_apply a).norm.pow 2

/-- The normalization keeps nonzero intertwiners away from the origin. -/
def admissible (P : κ → Matrix ι ι ℂ) :
    Set ((κ → Matrix ι ι ℂ) × Matrix ι ι ℂ) :=
  {x | ‖x.2‖ = 1 ∧ energy x.1 ≤ energy P ∧ ∀ a, x.1 a * x.2 = x.2 * P a}

theorem admissible_closed (P : κ → Matrix ι ι ℂ) : IsClosed (admissible P) := by
  unfold admissible
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_eq continuous_snd.norm continuous_const).inter
    ((isClosed_le (energy_continuous.comp continuous_fst) continuous_const).inter
      (isClosed_iInter fun a => isClosed_eq
        (((continuous_apply a).comp continuous_fst).mul continuous_snd)
        (continuous_snd.mul continuous_const)))

theorem admissible_compact (P : κ → Matrix ι ι ℂ) : IsCompact (admissible P) := by
  refine (isCompact_closedBall 0 (max (Real.sqrt (energy P)) 1)).of_isClosed_subset
    (admissible_closed P) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, hx.1]
  refine max_le_max ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr ?_) le_rfl
  intro a
  apply Real.le_sqrt_of_sq_le
  exact le_trans (Finset.single_le_sum (f := fun i => ‖x.1 i‖ ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ a)) hx.2.1

theorem normalize_mem (P Q : κ → Matrix ι ι ℂ) (S : Matrix ι ι ℂ)
    (hs : S ≠ 0) (he : energy Q ≤ energy P) (hi : ∀ a, Q a * S = S * P a) :
    (Q, ‖S‖⁻¹ • S) ∈ admissible P := by
  refine ⟨?_, he, ?_⟩
  · change ‖‖S‖⁻¹ • S‖ = 1
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs)]
  · intro a
    change Q a * (‖S‖⁻¹ • S) = (‖S‖⁻¹ • S) * P a
    rw [mul_smul_comm, smul_mul_assoc, hi a]

omit [Fintype κ] in
theorem unit_of_intertwiner (P Q : κ → Matrix ι ι ℂ) (S : Matrix ι ι ℂ)
    (hirr : ∀ U : Submodule ℂ (ι → ℂ),
      (∀ a x, x ∈ U → (P a).mulVec x ∈ U) → U = ⊥ ∨ U = ⊤)
    (hs : S ≠ 0) (hi : ∀ a, Q a * S = S * P a) : IsUnit S := by
  have hk : ∀ a x, x ∈ LinearMap.ker (toLin' S) →
      (P a).mulVec x ∈ LinearMap.ker (toLin' S) := by
    intro a x hx
    change S *ᵥ x = 0 at hx
    change S *ᵥ (P a *ᵥ x) = 0
    rw [mulVec_mulVec, ← hi a, ← mulVec_mulVec, hx, mulVec_zero]
  rcases hirr _ hk with hb | ht
  · exact mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp hb)
  · exact (hs (toLin'.injective ((LinearMap.ker_eq_top.mp ht).trans
      (map_zero toLin').symm))).elim

set_option maxHeartbeats 480000 in
/-- Minimize over a compact set, then remove the cutoff and the normalization. -/
theorem exists_minimum [Nonempty ι] (P : κ → Matrix ι ι ℂ)
    (hirr : ∀ U : Submodule ℂ (ι → ℂ),
      (∀ a x, x ∈ U → (P a).mulVec x ∈ U) → U = ⊥ ∨ U = ⊤) :
    ∃ (S : Matrix ι ι ℂ) (Q : κ → Matrix ι ι ℂ),
      IsUnit S ∧ (∀ a, Q a * S = S * P a) ∧
      ∀ (R : κ → Matrix ι ι ℂ) (T : Matrix ι ι ℂ),
        T ≠ 0 → (∀ a, R a * T = T * P a) → energy Q ≤ energy R := by
  have hp := normalize_mem P P 1 one_ne_zero le_rfl (fun _ => by rw [mul_one, one_mul])
  obtain ⟨x, hx, hm⟩ := (admissible_compact P).exists_isMinOn ⟨_, hp⟩
    (energy_continuous.comp continuous_fst).continuousOn
  have hs : x.2 ≠ 0 := norm_ne_zero_iff.mp (hx.1.symm ▸ one_ne_zero)
  refine ⟨x.2, x.1, unit_of_intertwiner P _ _ hirr hs hx.2.2, hx.2.2, ?_⟩
  intro R T ht hi
  rcases le_total (energy R) (energy P) with he | he
  · have h := isMinOn_iff.mp hm (R, ‖T‖⁻¹ • T) (normalize_mem P R T ht he hi)
    exact h
  · exact hx.2.1.trans he

end Balance
end WState
