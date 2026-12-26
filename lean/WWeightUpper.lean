import WWeightTensor
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Logic.Equiv.Fin.Basic

/-! The constructed representation has exactly kD rows. It works
over every field of characteristic zero, and it respects the
entrywise order over the real numbers. -/
noncomputable section
namespace WState.Weight
open Matrix CycleMatrices
open scoped Kronecker
variable {R : Type*} [Field R] {D n k q : ℕ} {A B : Mat D R}

def grid (D k : ℕ) : Fin D × Fin k ≃ Fin (k*D) :=
  (Equiv.prodComm _ _).trans finProdFinEquiv

def tensorMap (A B : Mat D R) (k j : ℕ) : Mat (k*D) R :=
  Matrix.reindexAlgEquiv R R (grid D k) (layer A B k j)

theorem tensorMap_trace (A B : Mat D R) (k : ℕ) (l : List ℕ) :
    Matrix.trace (l.map (tensorMap A B k)).prod =
      Matrix.trace (l.map (layer A B k)).prod := by
  let e := Matrix.reindexAlgEquiv R R (grid D k)
  have ht : (l.map (tensorMap A B k)).prod = e (l.map (layer A B k)).prod := by
    rw [map_list_prod,List.map_map]
    rfl
  rw [ht]
  exact (grid D k).symm.sum_comp
    (fun i => (l.map (layer A B k)).prod i i)

def NN {d : ℕ} (A : Mat d ℝ) := ∀ i j, 0 ≤ A i j

theorem tensorMap_nonnegative {A B : Mat D ℝ} (ha : NN A) (hb : NN B) (k j : ℕ) :
    NN (tensorMap A B k j) := by
  have hh (i t : Fin D × Fin k) : 0 ≤ layer A B k j i t := by
    simp only [layer, Matrix.add_apply,kroneckerMap_apply,jump,reset,of_apply]
    apply add_nonneg
    · exact mul_nonneg (ha _ _) (by split <;> simp)
    exact mul_nonneg (hb _ _) (by split <;> positivity)
  intro i t
  exact hh ((grid D k).symm i) ((grid D k).symm t)

variable [CharZero R]

theorem tensorMap_exact (h : exactTrace A B n) (hk : 0 < k) (q : ℕ) :
    Exact (tensorMap A B k) q k n := by
  intro l hl _
  rw [tensorMap_trace]
  exact layer_exact h hk l hl

theorem upper (h : exactTrace A B n) (hk : 1 ≤ k) (hn : k < n*q) :
    ∃ T : ℕ → Mat (smaller k q n * D) R, Exact T q k n := by
  obtain ⟨U,hu,_⟩ := use_small (tensorMap_exact h (smaller_pos hk hn) q) hn.le
  exact ⟨U,hu⟩

theorem nonnegative_upper {A B : Mat D ℝ} (h : exactTrace A B n) (ha : NN A) (hb : NN B)
    (hk : 1 ≤ k) (hn : k < n*q) :
    ∃ T : ℕ → Mat (smaller k q n * D) ℝ, (∀ j, NN (T j)) ∧ Exact T q k n := by
  obtain ⟨U,hu,he⟩ := use_small (tensorMap_exact h (smaller_pos hk hn) q) hn.le
  refine ⟨U,?_,hu⟩
  intro j
  rcases he with rfl | rfl
  · exact tensorMap_nonnegative ha hb _ j
  exact tensorMap_nonnegative ha hb _ (q-j)

end WState.Weight
