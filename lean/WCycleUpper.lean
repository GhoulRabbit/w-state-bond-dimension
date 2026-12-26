import WCycle
import WPeriod

open Module Filter
noncomputable section
namespace WState

/-- The all-length upper bound in the endomorphism notation of WBase.
All words, even the vacuum, are covered by the first representation condition. -/
theorem eventually_zero_one {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ D : ℕ, Real.sqrt n < (D : ℝ) ∧
      (D : ℝ) ≤ Real.sqrt n + (n : ℝ) ^ (1 / 4 + ε) ∧
      ∃ A B : End ℂ (Fin D → ℂ), ZeroOne A ∧ ZeroOne B ∧
        FullRepresentation A B n ∧ Represents A B n := by
  filter_upwards [eventually_period hε] with n hn
  obtain ⟨p, a, hp, ha, hcong, hc, _, hlo, hhi, hr, hd⟩ := hn
  refine ⟨p + a, ?_, hd, cycle_representation hp ha hcong hc hlo hhi⟩
  exact hr.trans_le (Nat.cast_le.mpr (Nat.le_add_right p a))

/-- Endpoint dimensions. -/
theorem endpoint_zero_one {D : ℕ} (hD : 3 ≤ D) :
    ∃ A B : End ℂ (Fin D → ℂ), ZeroOne A ∧ ZeroOne B ∧
      FullRepresentation A B (D * (D - 1) + 1) ∧ Represents A B (D * (D - 1) + 1) := by
  have hp : 2 ≤ D - 1 := by omega
  have he : D - 1 + 1 = D := by omega
  have hm : D * (D - 1) + 1 ≡ 1 [MOD D - 1] := by
    change (D * (D - 1) + 1) % (D - 1) = 1 % (D - 1)
    rw [add_comm, Nat.add_mul_mod_self_right]
  have hc : Nat.Coprime (D * (D - 1) + 1) (D - 1) := by
    rw [add_comm, Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left _
  have hlo : D - 1 + 1 ≤ D * (D - 1) + 1 := by
    have hx := Nat.mul_le_mul_right (D - 1) (show 1 ≤ D by omega)
    rw [one_mul] at hx
    omega
  have hhi : D * (D - 1) + 1 < (D - 1 + 1) * (D - 1 + 1) := by
    rw [he]
    have ht : D * (D - 1) + D = D * D := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, he]
    omega
  have h := cycle_representation hp (by decide : 1 ≤ 1) hm hc hlo hhi
  rwa [he] at h

/-! Actual matrices, with no implicit representation or basis changes. -/
namespace CycleMatrices

variable {D : ℕ}

abbrev Mat (D : ℕ) (R : Type*) := Matrix (Fin D) (Fin D) R

def product {R : Type*} [Semiring R] (A B : Mat D R) (l : List Bool) : Mat D R :=
  (l.map (fun b => if b then B else A)).prod

def binary {R : Type*} [Semiring R] (A : Mat D R) : Prop :=
  ∀ i j : Fin D, A i j = 0 ∨ A i j = 1

def exactTrace {R : Type*} [Semiring R] (A B : Mat D R) (n : ℕ) : Prop :=
  ∀ l : List Bool, l.length = n →
    Matrix.trace (product A B l) = if l.count true = 1 then 1 else 0

theorem matrix_word (A B : End ℂ (Fin D → ℂ)) (l : List Bool) :
    LinearMap.toMatrix' (word A B l) =
      product (LinearMap.toMatrix' A) (LinearMap.toMatrix' B) l := by
  induction l with
  | nil => exact LinearMap.toMatrix'_one
  | cons b l ih =>
    cases b
    · rw [word_false, LinearMap.toMatrix'_mul, ih]
      rfl
    · rw [word_true, LinearMap.toMatrix'_mul, ih]
      rfl

theorem matrix_trace {A B : End ℂ (Fin D → ℂ)} {n : ℕ} (h : FullRepresentation A B n) :
    exactTrace (LinearMap.toMatrix' A) (LinearMap.toMatrix' B) n := by
  intro l hl
  rw [← matrix_word, ← LinearMap.toMatrix_eq_toMatrix', ← LinearMap.trace_eq_matrix_trace]
  exact h l hl

theorem trace_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (A B : Mat D R) (l : List Bool) :
    f (Matrix.trace (product A B l)) =
      Matrix.trace (product (f.mapMatrix A) (f.mapMatrix B) l) := by
  have h : f.mapMatrix (product A B l) = product (f.mapMatrix A) (f.mapMatrix B) l := by
    unfold product
    rw [map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left (fun b _ => by cases b <;> rfl)
  rw [← h]
  simp only [Matrix.trace, Matrix.diag_apply, map_sum, RingHom.mapMatrix_apply, Matrix.map_apply]

private def naturalEntries (A : Mat D ℂ) : Mat D ℕ :=
  A.map (fun z => if z = 0 then 0 else 1)

private theorem natural_binary (A : Mat D ℂ) : binary (naturalEntries A) := by
  intro i j
  simp only [naturalEntries, Matrix.map_apply]
  split <;> simp

private theorem natural_cast {A : Mat D ℂ} (h : binary A) :
    (Nat.castRingHom ℂ).mapMatrix (naturalEntries A) = A := by
  apply Matrix.ext
  intro i j
  simp only [naturalEntries, RingHom.mapMatrix_apply, Matrix.map_apply]
  rcases h i j with hz | hz <;> simp [hz]

/-- Descent to the natural numbers makes the unique closed-path count explicit. -/
theorem nat_trace {A B : Mat D ℂ} {n : ℕ}
    (ha : binary A) (hb : binary B) (h : exactTrace A B n) :
    ∃ X Y : Mat D ℕ, binary X ∧ binary Y ∧ exactTrace X Y n := by
  refine ⟨naturalEntries A, naturalEntries B, natural_binary A, natural_binary B, ?_⟩
  intro l hl
  apply Nat.cast_injective (R := ℂ)
  change Nat.castRingHom ℂ _ = Nat.castRingHom ℂ _
  rw [trace_map, natural_cast ha, natural_cast hb, h l hl]
  split <;> simp

/-- The trace and binary-entry conditions persist over every coefficient semiring. -/
theorem base_change (R : Type*) [Semiring R] {A B : Mat D ℕ} {n : ℕ}
    (ha : binary A) (hb : binary B) (h : exactTrace A B n) :
    ∃ X Y : Mat D R, binary X ∧ binary Y ∧ exactTrace X Y n := by
  let f := Nat.castRingHom R
  have hb' (Z : Mat D ℕ) (hz : binary Z) : binary (f.mapMatrix Z) := by
    intro i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    rcases hz i j with h0 | h1
    · exact Or.inl (by rw [h0, map_zero])
    · exact Or.inr (by rw [h1, map_one])
  refine ⟨f.mapMatrix A, f.mapMatrix B, hb' A ha, hb' B hb, ?_⟩
  intro l hl
  rw [← trace_map, h l hl]
  split <;> simp

end CycleMatrices


/-- At every sufficiently large length the bound has a binary matrix witness
over any semiring. In particular this includes both real and complex matrices. -/
theorem eventually_binary_matrices (R : Type*) [Semiring R] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ D : ℕ, Real.sqrt n < (D : ℝ) ∧
      (D : ℝ) ≤ Real.sqrt n + (n : ℝ) ^ (1 / 4 + ε) ∧
      ∃ A B : Matrix (Fin D) (Fin D) R,
        CycleMatrices.binary A ∧ CycleMatrices.binary B ∧ CycleMatrices.exactTrace A B n := by
  filter_upwards [eventually_zero_one hε] with n hn
  obtain ⟨D, hl, hu, A, B, ha, hb, he, _⟩ := hn
  obtain ⟨X, Y, hx, hy, ht⟩ := CycleMatrices.nat_trace ha hb (CycleMatrices.matrix_trace he)
  exact ⟨D, hl, hu, CycleMatrices.base_change R hx hy ht⟩

/-- Entrywise nonnegative real matrices, with the product and trace written out. -/
theorem eventually_nonnegative_matrices {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ D : ℕ, Real.sqrt n < (D : ℝ) ∧
      (D : ℝ) ≤ Real.sqrt n + (n : ℝ) ^ (1 / 4 + ε) ∧
      ∃ A B : Matrix (Fin D) (Fin D) ℝ, (∀ i j, 0 ≤ A i j) ∧ (∀ i j, 0 ≤ B i j) ∧
        ∀ l : List Bool, l.length = n →
          Matrix.trace ((l.map (fun b => if b then B else A)).prod) =
            if l.count true = 1 then 1 else 0 := by
  filter_upwards [eventually_binary_matrices ℝ hε] with n hn
  obtain ⟨D, hl, hu, A, B, ha, hb, ht⟩ := hn
  refine ⟨D, hl, hu, A, B, ?_, ?_, ht⟩
  · intro i j
    rcases ha i j with h | h <;> simp [h]
  · intro i j
    rcases hb i j with h | h <;> simp [h]

end WState
