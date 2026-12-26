import WCycleFour

noncomputable section
namespace WState.CycleMatrices

theorem eight_family (f : ℂ) (hf : 4 * f ^ 2 + 8 * f + 1 = 0) :
    exactTrace (companion4 f 0 0 1) (edge 0 2 f⁻¹) 8 := by
  have hn : f ≠ 0 := by
    intro he
    rw [he] at hf
    norm_num at hf
  have h0 := col_zero (companion4 f 0 0 1)
  have h1 : column (companion4 f 0 0 1) 1 0 1 0 0 :=
    col_step h0 (by ring) (by ring) (by ring) (by ring)
  have h2 : column (companion4 f 0 0 1) 2 0 0 1 0 :=
    col_step h1 (by ring) (by ring) (by ring) (by ring)
  have h3 : column (companion4 f 0 0 1) 3 0 0 0 1 :=
    col_step h2 (by ring) (by ring) (by ring) (by ring)
  have h4 : column (companion4 f 0 0 1) 4 f 0 0 1 :=
    col_step h3 (by ring) (by ring) (by ring) (by ring)
  have h5 : column (companion4 f 0 0 1) 5 f f 0 1 :=
    col_step h4 (by ring) (by ring) (by ring) (by ring)
  have h6 : column (companion4 f 0 0 1) 6 f f f 1 :=
    col_step h5 (by ring) (by ring) (by ring) (by ring)
  have h7 : column (companion4 f 0 0 1) 7 f f f (f+1) :=
    col_step h6 (by ring) (by ring) (by ring) (by ring)
  have h8 : column (companion4 f 0 0 1) 8 (f^2+f) f f (2*f+1) :=
    col_step h7 (by ring) (by ring) (by ring) (by ring)
  have h9 : column (companion4 f 0 0 1) 9 (2*f^2+f) (f^2+f) f (3*f+1) :=
    col_step h8 (by ring) (by ring) (by ring) (by ring)
  have h10 : column (companion4 f 0 0 1) 10 (3*f^2+f) (2*f^2+f) (f^2+f) (4*f+1) :=
    col_step h9 (by ring) (by ring) (by ring) (by ring)
  have h11 : column (companion4 f 0 0 1) 11 (4*f^2+f) (3*f^2+f) (2*f^2+f) (f^2+5*f+1) :=
    col_step h10 (by ring) (by ring) (by ring) (by ring)

  apply edge_certificate _ _ _ _ (fun j => j = 3 ∨ j = 6 ∨ j = 7 ∨ j = 8)
  · rw [companion4_trace]
    simp only [show 8 + 1 = (9 : ℕ) by decide, show 8 + 2 = (10 : ℕ) by decide, show 8 + 3 = (11 : ℕ) by decide]
    rw [h8.1, h9.2.1, h10.2.2.1, h11.2.2.2]
    convert hf using 1
    ring
  · change f⁻¹ * (companion4 f 0 0 1 ^ 7) 2 0 = 1
    rw [h7.2.2.1, inv_mul_cancel₀ hn]
  · intro m hm hh
    interval_cases m <;> simp [h0.2.2.1, h1.2.2.1, h2.2.2.1, h3.2.2.1,
      h4.2.2.1,h5.2.2.1] at hh ⊢
  · intro j k hj hk hsum
    omega

theorem eight :
    exactTrace (companion4 (-1 + (Real.sqrt 3 : ℂ) / 2) 0 0 1)
      (edge 0 2 (-1 + (Real.sqrt 3 : ℂ) / 2)⁻¹) 8 := by
  apply eight_family
  have h : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  calc
    _ = (Real.sqrt 3 : ℂ) ^ 2 - 3 := by ring
    _ = 0 := by rw [h,sub_self]

theorem nine :
    exactTrace (companion4 (-2/3) 1 1 0) (edge 0 3 (1/2)) 9 := by
  have h0 := col_zero (companion4 (-2/3) 1 1 0)
  have h1 : column (companion4 (-2/3) 1 1 0) 1 0 1 0 0 :=
    col_step h0 (by ring) (by ring) (by ring) (by ring)
  have h2 : column (companion4 (-2/3) 1 1 0) 2 0 0 1 0 :=
    col_step h1 (by ring) (by ring) (by ring) (by ring)
  have h3 : column (companion4 (-2/3) 1 1 0) 3 0 0 0 1 :=
    col_step h2 (by ring) (by ring) (by ring) (by ring)
  have h4 : column (companion4 (-2/3) 1 1 0) 4 (-2/3) 1 1 0 :=
    col_step h3 (by ring) (by ring) (by ring) (by ring)
  have h5 : column (companion4 (-2/3) 1 1 0) 5 0 (-2/3) 1 1 :=
    col_step h4 (by ring) (by ring) (by ring) (by ring)
  have h6 : column (companion4 (-2/3) 1 1 0) 6 (-2/3) 1 (1/3) 1 :=
    col_step h5 (by ring) (by ring) (by ring) (by ring)
  have h7 : column (companion4 (-2/3) 1 1 0) 7 (-2/3) (1/3) 2 (1/3) :=
    col_step h6 (by ring) (by ring) (by ring) (by ring)
  have h8 : column (companion4 (-2/3) 1 1 0) 8 (-2/9) (-1/3) (2/3) 2 :=
    col_step h7 (by ring) (by ring) (by ring) (by ring)
  have h9 : column (companion4 (-2/3) 1 1 0) 9 (-4/3) (16/9) (5/3) (2/3) :=
    col_step h8 (by ring) (by ring) (by ring) (by ring)
  have h10 : column (companion4 (-2/3) 1 1 0) 10 (-4/9) (-2/3) (22/9) (5/3) :=
    col_step h9 (by ring) (by ring) (by ring) (by ring)
  have h11 : column (companion4 (-2/3) 1 1 0) 11 (-10/9) (11/9) 1 (22/9) :=
    col_step h10 (by ring) (by ring) (by ring) (by ring)
  have h12 : column (companion4 (-2/3) 1 1 0) 12 (-44/27) (4/3) (11/3) 1 :=
    col_step h11 (by ring) (by ring) (by ring) (by ring)

  apply edge_certificate _ _ _ _ (fun j => j = 4 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9)
  · rw [companion4_trace]
    simp only [show 9 + 1 = (10 : ℕ) by decide, show 9 + 2 = (11 : ℕ) by decide, show 9 + 3 = (12 : ℕ) by decide]
    rw [h9.1, h10.2.1, h11.2.2.1, h12.2.2.2]
    norm_num
  · change (1/2) * (companion4 (-2/3) 1 1 0 ^ 8) 3 0 = 1
    rw [h8.2.2.2]
    norm_num
  · intro m hm hh
    interval_cases m <;> simp [h0.2.2.2, h1.2.2.2, h2.2.2.2, h3.2.2.2,
      h4.2.2.2] at hh ⊢
  · intro j k hj hk hsum
    omega

end WState.CycleMatrices
