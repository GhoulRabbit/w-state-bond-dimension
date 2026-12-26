import WMinDeriv

/-!
# A balanced basis for a finite irreducible family

A minimum over normalized intertwiners gives an actual change of basis.
Real first variations in all matrix directions force vanishing of the moment.
-/

noncomputable section
open Matrix Filter Topology
namespace WState
namespace Balance

attribute [local instance] Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem variation_minimal [Nonempty ι] (P Q : κ → Matrix ι ι ℂ) (S H : Matrix ι ι ℂ)
    (hs : IsUnit S) (hi : ∀ a, Q a * S = S * P a)
    (hm : ∀ (R : κ → Matrix ι ι ℂ) (T : Matrix ι ι ℂ),
      T ≠ 0 → (∀ a, R a * T = T * P a) → energy Q ≤ energy R) :
    IsLocalMin (variation Q H) 0 := by
  have h0 : IsUnit (step H 0) := by rw [step_zero]; exact isUnit_one
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (step H t) :=
    (step_deriv H).continuousAt.eventually (Units.isOpen.eventually_mem h0)
  change ∀ᶠ t in 𝓝 (0 : ℝ), variation Q H 0 ≤ variation Q H t
  filter_upwards [he] with t ht
  have hzero : variation Q H 0 = energy Q := by simp only [variation, deform_zero]
  rw [hzero]
  refine hm (fun a => deform H (Q a) t) (step H t * S) (ht.mul hs).ne_zero ?_
  intro a
  change deform H (Q a) t * (step H t * S) = _
  rw [deform, mul_assoc, Ring.inverse_mul_cancel_left _ _ ht, mul_assoc, hi a, ← mul_assoc]

theorem moment_eq_zero (Q : κ → Matrix ι ι ℂ)
    (hm : ∀ H, IsLocalMin (variation Q H) 0) : moment Q = 0 := by
  have h := (hm (moment Q)ᴴ).hasDerivAt_eq_zero (variation_deriv Q (moment Q)ᴴ)
  rw [Matrix.trace_mul_comm, ← sq_norm_trace] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left two_ne_zero))

end Balance

/-- Every finite irreducible family of complex matrices has a balanced conjugate. -/
theorem exists_balanced {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (P : κ → Matrix ι ι ℂ)
    (hirr : ∀ U : Submodule ℂ (ι → ℂ),
      (∀ a x, x ∈ U → (P a).mulVec x ∈ U) → U = ⊥ ∨ U = ⊤) :
    ∃ (S : Matrix ι ι ℂ) (Q : κ → Matrix ι ι ℂ),
      IsUnit S ∧ (∀ a, Q a * S = S * P a) ∧
      ∑ a, (Q a * (Q a)ᴴ - (Q a)ᴴ * Q a) = 0 := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    exact ⟨1, P, isUnit_one, fun _ => by rw [mul_one, one_mul], Subsingleton.elim _ _⟩
  | inr h =>
    obtain ⟨S, Q, hs, hi, hm⟩ := Balance.exists_minimum P hirr
    exact ⟨S, Q, hs, hi,
      Balance.moment_eq_zero Q fun H => Balance.variation_minimal P Q S H hs hi hm⟩

end WState
