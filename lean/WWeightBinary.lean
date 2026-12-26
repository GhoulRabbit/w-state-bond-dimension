import WWeightUpper

/-! A witness at every length for taking actual minima. For n ≥ 3 use
a cycle of length n-1 with one extra vertex. For n=2 the two
opposite matrix units suffice. -/
noncomputable section
namespace WState.Weight
open CycleMatrices Matrix

theorem two_binary : ∃ A B : Mat 2 ℕ, binary A ∧ binary B ∧ exactTrace A B 2 := by
  let A : Mat 2 ℕ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let B : Mat 2 ℕ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨A,B,?_,?_,?_⟩
  · intro i j
    simp only [A,of_apply]
    split <;> simp
  · intro i j
    simp only [B,of_apply]
    split <;> simp
  intro l hl
  cases l with
  | nil => simp at hl
  | cons x l =>
    cases l with
    | nil => simp at hl
    | cons y l =>
      have h0 : l = [] := by simpa using hl
      subst l
      cases x <;> cases y <;>
        simp [product,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,A,B]

theorem binary_all (R : Type*) [Semiring R] {n : ℕ} (hn : 2 ≤ n) :
    ∃ A B : Mat n R, binary A ∧ binary B ∧ exactTrace A B n := by
  suffices ∃ A B : Mat n ℕ, binary A ∧ binary B ∧ exactTrace A B n by
    obtain ⟨A,B,ha,hb,ht⟩ := this
    exact base_change R ha hb ht
  by_cases h : n = 2
  · subst n
    exact two_binary
  have hp : 2 ≤ n-1 := by omega
  have hh : n-1+1 = n := by omega
  have hm : n ≡ 1 [MOD n-1] :=
    ((Nat.modEq_iff_dvd' (by omega : 1 ≤ n)).mpr (dvd_refl _)).symm
  have hc : n.Coprime (n-1) :=
    (Nat.coprime_self_sub_right (by omega : 1 ≤ n)).mpr (Nat.coprime_one_right _)
  have hg : n < (n-1+1) * (n-1+1) := by
    rw [hh]
    have h2 := Nat.mul_le_mul_right n hn
    rw [two_mul] at h2
    omega
  have he := cycle_representation hp (show 1 ≤ 1 from le_rfl) hm hc hh.le hg
  rw [hh] at he
  obtain ⟨A,B,ha,hb,ht,_⟩ := he
  exact nat_trace ha hb (matrix_trace ht)

theorem binary_nn {D : ℕ} {A : Mat D ℝ} (h : binary A) : NN A := by
  intro i j
  rcases h i j with he|he <;> simp [he]

end WState.Weight
