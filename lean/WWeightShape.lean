import WWeightUpper

/-! Identification with the stated nilpotent-shift formula, including
the two special branches of the local definition. Indices are zero-based. -/
noncomputable section
namespace WState.Weight
open Matrix CycleMatrices
open scoped Kronecker
variable {R : Type*} [Field R] {D n j k : ℕ}

theorem jump_pow (k j : ℕ) : (jump k 1 : Mat k R)^j = jump k j := by
  induction j with
  | zero => rw [pow_zero,jump_zero]
  | succ j ih => rw [pow_succ,ih,jump_mul]

theorem jump_vanish (h : k ≤ j) : (jump k j : Mat k R) = 0 := by
  ext i a
  simp only [jump,of_apply,Matrix.zero_apply]
  exact ite_eq_right (by omega)

theorem reset_vanish (h : j = 0 ∨ k < j) : (reset k j : Mat k R) = 0 := by
  ext i a
  simp only [reset,of_apply,Matrix.zero_apply]
  exact ite_eq_right (by omega)

theorem layer_zero (A B : Mat D R) (k : ℕ) :
    layer A B k 0 = A ⊗ₖ (1 : Mat k R) := by
  rw [layer,jump_zero,reset_vanish (Or.inl rfl),kronecker_zero,add_zero]

theorem layer_large (A B : Mat D R) (h : k < j) : layer A B k j = 0 := by
  rw [layer,jump_vanish h.le,reset_vanish (Or.inr h),kronecker_zero,kronecker_zero,zero_add]

theorem reset_unit (hj : 1 ≤ j) (hk : j ≤ k) :
    (reset k j : Mat k R) = ((j:R)/k) • Matrix.single
      (⟨k-1,by omega⟩ : Fin k) (⟨j-1,by omega⟩ : Fin k) (1:R) := by
  ext i a
  simp only [reset,of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.single_apply,
    Fin.ext_iff,mul_ite,mul_one,mul_zero]
  split_ifs <;> first | rfl | omega

theorem layer_positive (A B : Mat D R) (hj : 1 ≤ j) (hk : j ≤ k) :
    layer A B k j = A ⊗ₖ ((jump k 1 : Mat k R)^j) +
      ((j:R)/k) • (B ⊗ₖ Matrix.single
        (⟨k-1,by omega⟩ : Fin k) (⟨j-1,by omega⟩ : Fin k) (1:R)) := by
  rw [layer,jump_pow,reset_unit hj hk,kronecker_smul]

end WState.Weight
