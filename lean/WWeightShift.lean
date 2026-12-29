import WWeightBase
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Truncated addition and a weighted reset. For j=0 the reset
vanishes. Both matrices vanish when j exceeds the target k. -/
noncomputable section
namespace WState.Weight
open Matrix Finset CycleMatrices
open scoped Kronecker
variable {k j s : ℕ} {R : Type*} [Field R]

def jump (k s : ℕ) : Mat k R :=
  Matrix.of fun i j => if i.val + s = j.val then 1 else 0

def reset (k j : ℕ) : Mat k R :=
  Matrix.of fun i a => if i.val+1 = k ∧ a.val+1 = j then (j:R)/k else 0

@[simp] theorem jump_zero (k : ℕ) : jump k 0 = (1 : Mat k R) := by
  ext i j
  simp [jump,Matrix.one_apply,Fin.ext_iff]

theorem jump_mul (k s t : ℕ) :
    (jump k s : Mat k R) * jump k t = jump k (s+t) := by
  ext i j
  simp only [Matrix.mul_apply,jump,of_apply]
  by_cases hi : i.val+s < k
  · let b : Fin k := ⟨i.val+s,hi⟩
    rw [Finset.sum_eq_single b]
    · simp only [b,ite_true,one_mul,Nat.add_assoc]
    · intro a _ hne
      have hh : i.val+s ≠ a.val := fun h => hne (Fin.ext h.symm)
      rw [ite_eq_right hh,zero_mul]
    exact fun h => (h (mem_univ _)).elim
  rw [Finset.sum_eq_zero]
  · rw [ite_eq_right (by omega : i.val+(s+t) ≠ j.val)]
  intro a _
  rw [ite_eq_right (by omega : i.val+s ≠ a.val),zero_mul]

theorem reset_trace (hk : 0 < k) (j s : ℕ) :
    Matrix.trace ((reset k j : Mat k R) * jump k s) =
      if j+s=k then (j:R)/k else 0 := by
  let z : Fin k := ⟨k-1,by omega⟩
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,reset,jump,of_apply]
  rw [Finset.sum_eq_single z]
  · by_cases hj : 1 ≤ j ∧ j ≤ k
    · let b : Fin k := ⟨j-1,by omega⟩
      rw [Finset.sum_eq_single b]
      · have hz : z.val+1=k := by dsimp [z]; omega
        have hb : b.val+1=j := by dsimp [b]; omega
        have he : b.val+s=z.val ↔ j+s=k := by omega
        simp [hz,hb,he]
      · intro a _ hn
        have he : a.val+1 ≠ j := by
          intro h
          apply hn
          apply Fin.ext
          dsimp [b]
          omega
        simp [he]
      exact fun h => (h (mem_univ _)).elim
    rw [Finset.sum_eq_zero]
    · by_cases he : j+s=k
      · have h0 : j = 0 := by omega
        simp [h0]
      rw [ite_eq_right he]
    intro a _
    have he : a.val+1 ≠ j := by omega
    simp [he]
  · intro a _ hn
    have he : a.val+1 ≠ k := by
      intro h
      apply hn
      apply Fin.ext
      dsimp [z]
      omega
    simp [he]
  exact fun h => (h (mem_univ _)).elim

theorem turn_trace (hk : 0 < k) (s j t : ℕ) :
    Matrix.trace (((jump k s : Mat k R) * reset k j) * jump k t) =
      if s + (j+t) = k then (j:R)/k else 0 := by
  rw [mul_assoc,Matrix.trace_mul_comm, mul_assoc,jump_mul,reset_trace hk]
  rw [show j + (t+s) = s+(j+t) by omega]

end WState.Weight
