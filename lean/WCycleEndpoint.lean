import WCycleUpper
import Mathlib.LinearAlgebra.Matrix.Notation

noncomputable section
open Module
namespace WState

theorem CycleMatrices.exactTrace.full {D n : ℕ}
    {A B : Matrix (Fin D) (Fin D) ℂ} (h : CycleMatrices.exactTrace A B n) :
    FullRepresentation (Matrix.toLin' A) (Matrix.toLin' B) n := by
  intro l hl
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin D)),
    LinearMap.toMatrix_eq_toMatrix', CycleMatrices.matrix_word,
    Matrix.toLin'_apply', Matrix.toLin'_apply',
    Matrix.toMatrix'_mulVecLin, Matrix.toMatrix'_mulVecLin]
  exact h l hl

/-- The two-dimensional endpoint uses a complex companion pair. -/
theorem endpoint_two :
    CycleMatrices.exactTrace (!![0, -(1/3); 1, 1] : Matrix (Fin 2) (Fin 2) ℂ)
      !![0, 1; 0, 0] 3 := by
  intro l hl
  rcases l with _ | ⟨x,l⟩
  · simp at hl
  rcases l with _ | ⟨y,l⟩
  · simp at hl
  rcases l with _ | ⟨z,l⟩
  · simp at hl
  rcases l with _ | ⟨t,l⟩
  · cases x <;> cases y <;> cases z <;>
      norm_num [CycleMatrices.product, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, Fin.sum_univ_two, List.count_cons]
  · simp at hl

/-- The largest admissible length is attained in each dimension at least two. -/
theorem endpoint_exists {D : ℕ} (hD : 2 ≤ D) :
    ∃ A B : End ℂ (Fin D → ℂ),
      FullRepresentation A B (D * (D - 1) + 1) ∧ Represents A B (D * (D - 1) + 1) := by
  by_cases h : D = 2
  · subst D
    exact ⟨_, _, endpoint_two.full, endpoint_two.full.represents⟩
  obtain ⟨A, B, _, _, hf, hw⟩ := endpoint_zero_one (show 3 ≤ D by omega)
  exact ⟨A, B, hf, hw⟩

end WState
