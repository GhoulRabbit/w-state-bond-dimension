import WCycleEightNine

noncomputable section
open Module
namespace WState
namespace CycleMatrices

theorem two :
    exactTrace (!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ) !![0,1;0,0] 2 := by
  intro l hl
  rcases l with _ | ⟨x,l⟩
  · simp at hl
  rcases l with _ | ⟨y,l⟩
  · simp at hl
  rcases l with _ | ⟨z,l⟩
  · cases x <;> cases y <;> norm_num [product, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Fin.sum_univ_two, List.count_cons]
  · simp at hl

def A4 : Mat 3 ℂ := !![0,0,-1/4;1,0,0;0,1,1]

theorem four : exactTrace A4 (edge 0 2 1) 4 := by
  have v2 {α : Type} (x : α) (u : Fin 2 → α) : Matrix.vecCons x u 2 = u 1 := rfl
  have hsq : A4 ^ 2 = !![0,-1/4,-1/4;0,0,-1/4;1,1,1] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sq, A4, Matrix.mul_apply, Fin.sum_univ_three, v2]
  apply edge_certificate _ _ _ _ (fun j => j = 3 ∨ j = 4)
  · rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, hsq]
    norm_num [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three, v2]
  · change 1 * (A4 ^ (2 + 1)) 2 0 = 1
    rw [pow_succ, hsq]
    norm_num [A4, Matrix.mul_apply, Fin.sum_univ_three, v2]
  · intro m hm hh
    interval_cases m
    · norm_num [Matrix.one_apply] at hh
    · norm_num [A4, v2] at hh
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro j k hj hk hsum
    omega

theorem six : exactTrace (companion4 (-1/6) 0 0 1) (edge 0 3 1) 6 := by
  have h0 := col_zero (companion4 (-1/6) 0 0 1)
  have h1 : column (companion4 (-1/6) 0 0 1) 1 0 1 0 0 :=
    col_step h0 (by ring) (by ring) (by ring) (by ring)
  have h2 : column (companion4 (-1/6) 0 0 1) 2 0 0 1 0 :=
    col_step h1 (by ring) (by ring) (by ring) (by ring)
  have h3 : column (companion4 (-1/6) 0 0 1) 3 0 0 0 1 :=
    col_step h2 (by ring) (by ring) (by ring) (by ring)
  have h4 : column (companion4 (-1/6) 0 0 1) 4 (-1/6) 0 0 1 :=
    col_step h3 (by ring) (by ring) (by ring) (by ring)
  have h5 : column (companion4 (-1/6) 0 0 1) 5 (-1/6) (-1/6) 0 1 :=
    col_step h4 (by ring) (by ring) (by ring) (by ring)
  have h6 : column (companion4 (-1/6) 0 0 1) 6 (-1/6) (-1/6) (-1/6) 1 :=
    col_step h5 (by ring) (by ring) (by ring) (by ring)
  have h7 : column (companion4 (-1/6) 0 0 1) 7 (-1/6) (-1/6) (-1/6) (5/6) :=
    col_step h6 (by ring) (by ring) (by ring) (by ring)
  have h8 : column (companion4 (-1/6) 0 0 1) 8 (-5/36) (-1/6) (-1/6) (2/3) :=
    col_step h7 (by ring) (by ring) (by ring) (by ring)
  have h9 : column (companion4 (-1/6) 0 0 1) 9 (-1/9) (-5/36) (-1/6) (1/2) :=
    col_step h8 (by ring) (by ring) (by ring) (by ring)

  apply edge_certificate _ _ _ _ (fun j => 4 ≤ j)
  · rw [companion4_trace]
    simp only [show 6 + 1 = (7 : ℕ) by decide, show 6 + 2 = (8 : ℕ) by decide,
      show 6 + 3 = (9 : ℕ) by decide]
    rw [h6.1, h7.2.1, h8.2.2.1, h9.2.2.2]
    norm_num
  · change 1 * (companion4 (-1/6) 0 0 1 ^ 5) 3 0 = 1
    rw [h5.2.2.2, one_mul]
  · intro m hm hh
    interval_cases m <;> simp [h1.2.2.2, h2.2.2.2] at hh ⊢
  · intro j k hj hk hsum
    omega

end CycleMatrices

/-- Existence of exact complex representations, including the all-zero word. -/
def AdmitsDimension (n D : ℕ) : Prop :=
  ∃ A B : End ℂ (Fin D → ℂ), FullRepresentation A B n

private theorem dim_three {n : ℕ} (h : n = 5 ∨ n = 7) : AdmitsDimension n 3 := by
  have hc : n ≡ 1 [MOD 2] := by rcases h with rfl | rfl <;> decide
  have hg : n.Coprime 2 := by rcases h with rfl | rfl <;> decide
  obtain ⟨A,B,_,_,hf,_⟩ := cycle_representation
    (by decide : 2 ≤ 2) (by decide : 1 ≤ 1) hc hg (by omega) (by omega)
  exact ⟨A, B, hf⟩

/-- All upper bounds for the small-length table, as individual propositions. -/
theorem small_upper :
    AdmitsDimension 2 2 ∧ AdmitsDimension 3 2 ∧
    AdmitsDimension 4 3 ∧ AdmitsDimension 5 3 ∧
    AdmitsDimension 6 4 ∧ AdmitsDimension 7 3 ∧
    AdmitsDimension 8 4 ∧ AdmitsDimension 9 4 :=
  ⟨⟨_, _, CycleMatrices.two.full⟩, ⟨_, _, endpoint_two.full⟩,
   ⟨_, _, CycleMatrices.four.full⟩, dim_three (Or.inl rfl),
   ⟨_, _, CycleMatrices.six.full⟩, dim_three (Or.inr rfl),
   ⟨_, _, CycleMatrices.eight.full⟩, ⟨_, _, CycleMatrices.nine.full⟩⟩

end WState
