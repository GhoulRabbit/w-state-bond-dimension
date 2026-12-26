import WCycleGaps

noncomputable section
namespace WState.CycleMatrices

def companion4 (f c b a : ℂ) : Mat 4 ℂ :=
  !![0,0,0,f; 1,0,0,c; 0,1,0,b; 0,0,1,a]

theorem companion4_trace (f c b a : ℂ) (m : ℕ) :
    let A := companion4 f c b a
    (A ^ m).trace = (A ^ m) 0 0 + (A ^ (m+1)) 1 0 +
      (A ^ (m+2)) 2 0 + (A ^ (m+3)) 3 0 := by
  let A := companion4 f c b a
  have h0 (i : Fin 4) (k : ℕ) : (A ^ (k+1)) i 0 = (A ^ k) i 1 := by
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_four]
    simp [A, companion4]
  have h1 (i : Fin 4) (k : ℕ) : (A ^ (k+1)) i 1 = (A ^ k) i 2 := by
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_four]
    simp [A, companion4]
  have h2 (i : Fin 4) (k : ℕ) : (A ^ (k+1)) i 2 = (A ^ k) i 3 := by
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_four]
    simp [A, companion4]
  change (A ^ m).trace = (A ^ m) 0 0 + (A ^ (m+1)) 1 0 +
      (A ^ (m+1+1)) 2 0 + (A ^ (m+1+1+1)) 3 0
  rw [h0, h0, h1, h0, h1, h2]
  simp [Matrix.trace, Fin.sum_univ_four]


def column (A : Mat 4 ℂ) (m : ℕ) (x y z w : ℂ) : Prop :=
  (A ^ m) 0 0 = x ∧ (A ^ m) 1 0 = y ∧ (A ^ m) 2 0 = z ∧ (A ^ m) 3 0 = w

theorem col_zero (A : Mat 4 ℂ) : column A 0 1 0 0 0 := by
  simp [column, Matrix.one_apply]

theorem col_next {f c b a x y z w : ℂ} {m : ℕ}
    (h : column (companion4 f c b a) m x y z w) :
    column (companion4 f c b a) (m+1) (f*w) (x+c*w) (y+b*w) (z+a*w) := by
  obtain ⟨hx, hy, hz, hw⟩ := h
  unfold column
  rw [pow_succ']
  simp only [Matrix.mul_apply, Fin.sum_univ_four, hx, hy, hz, hw]
  simp [companion4]

theorem col_step {f c b a x y z w x' y' z' w' : ℂ} {m : ℕ}
    (h : column (companion4 f c b a) m x y z w)
    (hx : f*w = x') (hy : x+c*w = y') (hz : y+b*w = z') (hw : z+a*w = w') :
    column (companion4 f c b a) (m+1) x' y' z' w' := by
  rw [← hx, ← hy, ← hz, ← hw]
  exact col_next h

end WState.CycleMatrices
