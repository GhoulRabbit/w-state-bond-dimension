import WBalCore
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel

/-! The Hilbert--Schmidt realization of the adjoint action. The Euclidean
space is explicit so that no instance for matrix norms needs to change. -/
noncomputable section
namespace WState.Balanced
open Module
open scoped InnerProductSpace Matrix

variable {d : ℕ} {ι : Type*}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "HS" => EuclideanSpace ℂ (Fin d × Fin d)

def flatten (d : ℕ) : Matrix (Fin d) (Fin d) ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (Fin d × Fin d) where
  toFun X := (WithLp.equiv 2 _).symm fun ij => X ij.2 ij.1
  invFun v := fun i j => v (j, i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flatten_apply (X : Mat) (i j : Fin d) : flatten d X (i,j) = X j i := rfl

theorem inner_flatten (X Y : Mat) :
    ⟪flatten d X, flatten d Y⟫_ℂ = Matrix.trace (Xᴴ * Y) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.inner_apply, flatten_apply, flatten_apply, Matrix.conjTranspose_apply, mul_comm]
  rfl

def deriv (Q : Mat) : End ℂ Mat :=
  LinearMap.mulLeft ℂ Q - LinearMap.mulRight ℂ Q

theorem deriv_apply (Q X : Mat) : deriv Q X = Q * X - X * Q := rfl

theorem deriv_lie (A B X : Mat) :
    deriv A (deriv B X) - deriv B (deriv A X) = deriv (A * B - B * A) X := by
  simp only [deriv_apply, mul_sub, sub_mul, mul_assoc]
  abel

theorem deriv_balance [Fintype ι] (Q : ι → Mat)
    (hb : ∑ a, (Q a * (Q a)ᴴ - (Q a)ᴴ * Q a) = 0) (X : Mat) :
    ∑ a, deriv (Q a) (deriv (Q a)ᴴ X) = ∑ a, deriv (Q a)ᴴ (deriv (Q a) X) := by
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  simp only [deriv_lie]
  simp only [deriv_apply, Finset.sum_sub_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum]
  rw [Finset.sum_sub_distrib] at hb
  rw [hb, zero_mul, mul_zero, sub_self]

def hsDeriv (Q : Mat) : End ℂ HS := (flatten d).conj (deriv Q)

theorem hsDeriv_apply (Q X : Mat) :
    hsDeriv Q (flatten d X) = flatten d (deriv Q X) := by
  simp only [hsDeriv, LinearEquiv.conj_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

theorem hsDeriv_adj (Q : Mat) (x y : HS) :
    ⟪hsDeriv Q x, y⟫_ℂ = ⟪x, hsDeriv Qᴴ y⟫_ℂ := by
  obtain ⟨X, rfl⟩ := (flatten d).surjective x
  obtain ⟨Y, rfl⟩ := (flatten d).surjective y
  rw [hsDeriv_apply, hsDeriv_apply, inner_flatten, inner_flatten, deriv_apply, deriv_apply,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, mul_assoc, mul_assoc,
    Matrix.trace_mul_cycle' Xᴴ Y Qᴴ]

theorem hsDeriv_balance [Fintype ι] (Q : ι → Mat)
    (hb : ∑ a, (Q a * (Q a)ᴴ - (Q a)ᴴ * Q a) = 0) (x : HS) :
    ∑ a, hsDeriv (Q a) (hsDeriv (Q a)ᴴ x) =
    ∑ a, hsDeriv (Q a)ᴴ (hsDeriv (Q a) x) := by
  obtain ⟨X, rfl⟩ := (flatten d).surjective x
  simp only [hsDeriv_apply, ← map_sum, deriv_balance Q hb]

end WState.Balanced
