import WMinCompact
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
open Matrix Filter Topology
namespace WState
namespace Balance
attribute [local instance] Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Express the Frobenius objective as a real-linear trace. -/
theorem sq_norm_trace (A : Matrix ι ι ℂ) :
    ‖A‖ ^ 2 = (A * Aᴴ).trace.re := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Real.rpow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
      Complex.re_sum, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.rpow_nonneg
      (norm_nonneg _) _

/-- A real-linear application of the product rule. -/
theorem sq_norm_deriv {X : ℝ → Matrix ι ι ℂ} {D : Matrix ι ι ℂ}
    (hd : HasDerivAt X D 0) :
    HasDerivAt (fun t => ‖X t‖ ^ 2) (2 * (D * (X 0)ᴴ).trace.re) 0 := by
  have had : HasDerivAt (fun t => (X t)ᴴ) Dᴴ 0 :=
    (starL' ℝ : Matrix ι ι ℂ ≃L[ℝ] Matrix ι ι ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      0 hd
  have hp := hd.mul had
  let L := Complex.reCLM.comp (traceLinearMap ι ℝ ℂ).toContinuousLinearMap
  have hh := L.hasFDerivAt.comp_hasDerivAt 0 hp
  change HasDerivAt (fun t => (X t * (X t)ᴴ).trace.re)
    (D * (X 0)ᴴ + X 0 * Dᴴ).trace.re 0 at hh
  have hr : (X 0 * Dᴴ).trace.re = (D * (X 0)ᴴ).trace.re := by
    have h := Matrix.trace_conjTranspose (D * (X 0)ᴴ)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
    rw [h, Complex.star_def, Complex.conj_re]
  rw [Matrix.trace_add, Complex.add_re, hr, ← two_mul] at hh
  simp_rw [sq_norm_trace]
  exact hh

def step (H : Matrix ι ι ℂ) (t : ℝ) := 1 + t • H

omit [Fintype ι] in
theorem step_zero (H : Matrix ι ι ℂ) : step H 0 = 1 := by
  rw [step, zero_smul, add_zero]

theorem step_deriv (H : Matrix ι ι ℂ) : HasDerivAt (step H) H 0 := by
  simpa only [one_smul, step] using
    (((hasDerivAt_id' (0 : ℝ)).smul_const H).const_add (1 : Matrix ι ι ℂ))

theorem inverse_step_deriv (H : Matrix ι ι ℂ) :
    HasDerivAt (fun t => Ring.inverse (step H t)) (-H) 0 := by
  have inv : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℂ) 1 1) (step H 0) := by
    rw [step_zero]
    exact hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (Matrix ι ι ℂ)ˣ)
  have hd := inv.comp_hasDerivAt 0 (step_deriv H)
  rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mulLeftRight_apply, one_mul, mul_one] at hd
  exact hd

def deform (H A : Matrix ι ι ℂ) (t : ℝ) := step H t * A * Ring.inverse (step H t)

theorem deform_zero (H A : Matrix ι ι ℂ) : deform H A 0 = A := by
  rw [deform, step_zero, Ring.inverse_one, one_mul, mul_one]

theorem deform_deriv (H A : Matrix ι ι ℂ) :
    HasDerivAt (deform H A) (H * A - A * H) 0 := by
  have h := ((step_deriv H).mul_const A).mul (inverse_step_deriv H)
  rw [step_zero, Ring.inverse_one, mul_one, one_mul, mul_neg, ← sub_eq_add_neg] at h
  exact h

theorem one_variation (H A : Matrix ι ι ℂ) :
    HasDerivAt (fun t => ‖deform H A t‖ ^ 2)
      (2 * (H * (A * Aᴴ - Aᴴ * A)).trace.re) 0 := by
  have hd := sq_norm_deriv (deform_deriv H A)
  have he : ((H * A - A * H) * Aᴴ).trace = (H * (A * Aᴴ - Aᴴ * A)).trace := by
    rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, mul_assoc, mul_assoc,
      Matrix.trace_mul_comm A (H * Aᴴ), mul_assoc]
  rw [deform_zero, he] at hd
  exact hd

def moment (Q : κ → Matrix ι ι ℂ) := ∑ a, (Q a * (Q a)ᴴ - (Q a)ᴴ * Q a)

def variation (Q : κ → Matrix ι ι ℂ) (H : Matrix ι ι ℂ) (t : ℝ) :=
  energy (fun a => deform H (Q a) t)

theorem variation_deriv (Q : κ → Matrix ι ι ℂ) (H : Matrix ι ι ℂ) :
    HasDerivAt (variation Q H) (2 * (H * moment Q).trace.re) 0 := by
  unfold variation energy moment
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
  exact HasDerivAt.sum (fun a _ => one_variation H (Q a))

end Balance
end WState
