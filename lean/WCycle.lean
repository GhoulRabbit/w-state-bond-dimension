import WBase
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith

open Module
noncomputable section
namespace WState.Cycle

/-! Columns follow the arrows backwards. Each column is zero or one basis vector.
A nonzero path from column i to row j records an exact distance modulo p.
The same identity before reduction gives the lower bound on its length. -/

variable {D p : ℕ}

abbrev V (D : ℕ) := Fin D → ℂ

abbrev basis (D : ℕ) := Pi.basisFun ℂ (Fin D)

def last (hD : 0 < D) : Fin D := ⟨D - 1, by omega⟩

def step (hp : 0 < p) (hpd : p ≤ D) (i : Fin D) : Fin D :=
  ⟨if i.val = 0 then p - 1 else i.val - 1, by split <;> omega⟩

/-- The adjacency matrix of the p-cycle with its attached directed path. -/
def vacuum (hp : 0 < p) (hpd : p ≤ D) : End ℂ (V D) :=
  (basis D).constr ℂ fun j => basis D (step hp hpd j)

/-- The return edge from the last vertex to the first. -/
def mark (hD : 0 < D) : End ℂ (V D) :=
  (basis D).constr ℂ fun j => if j.val = 0 then basis D (last hD) else 0

@[simp] theorem vacuum_basis (hp : 0 < p) (hpd : p ≤ D) (j : Fin D) :
    vacuum hp hpd (basis D j) = basis D (step hp hpd j) :=
  Basis.constr_basis _ _ _ _

@[simp] theorem mark_basis (hD : 0 < D) (j : Fin D) :
    mark hD (basis D j) = if j.val = 0 then basis D (last hD) else 0 :=
  Basis.constr_basis _ _ _ _

theorem vacuum_entry (hp : 0 < p) (hpd : p ≤ D) (i j : Fin D) :
    LinearMap.toMatrix' (vacuum hp hpd) i j =
      if i = step hp hpd j then 1 else 0 := by
  rw [← LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix_apply, Pi.basisFun_repr,
    vacuum_basis, Pi.basisFun_apply, Pi.single_apply]

theorem mark_entry (hD : 0 < D) (i j : Fin D) :
    LinearMap.toMatrix' (mark hD) i j =
      if i = last hD ∧ j.val = 0 then 1 else 0 := by
  rw [← LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix_apply, Pi.basisFun_repr, mark_basis]
  by_cases hj : j.val = 0
  · simp only [hj, ite_true, and_true, basis, Pi.basisFun_apply, Pi.single_apply]
  · simp [hj]

theorem trace_basis (X : End ℂ (V D)) :
    LinearMap.trace ℂ (V D) X = ∑ i : Fin D, X (basis D i) i := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (basis D)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, basis, Pi.basisFun_repr]

private theorem step_distance (hp : 0 < p) (hpd : p ≤ D) (j : Fin D) :
    j.val ≤ 1 + (step hp hpd j).val ∧
    1 + (step hp hpd j).val ≡ j.val [MOD p] ∧
    (1 + (step hp hpd j).val = j.val ∨ (step hp hpd j).val < p) := by
  simp only [step]
  by_cases hj : j.val = 0
  · rw [ite_eq_left hj, hj, show 1 + (p - 1) = p by omega]
    exact ⟨Nat.zero_le _, Nat.modEq_zero_iff_dvd.mpr (dvd_refl _), Or.inr (by omega)⟩
  · rw [ite_eq_right hj, show 1 + (j.val - 1) = j.val by omega]
    exact ⟨le_rfl, Nat.ModEq.rfl, Or.inl rfl⟩

/-- The column indexed by i is killed only if a mark occurs. For any surviving
column j, every mark contributes D steps to the adjusted length, and every
turn around the cycle contributes another p. -/
theorem path (hp : 0 < p) (hpd : p ≤ D) (l : List Bool) (i : Fin D) :
    (word (vacuum hp hpd) (mark (hp.trans_le hpd)) l (basis D i) = 0 ∧ 0 < l.count true) ∨
    ∃ j : Fin D,
      word (vacuum hp hpd) (mark (hp.trans_le hpd)) l (basis D i) = basis D j ∧
      l.count true * D + i.val ≤ l.length + j.val ∧
      l.length + j.val ≡ l.count true * D + i.val [MOD p] ∧
      (l.count true = 0 → l.length + j.val = i.val ∨ j.val < p) := by
  induction l with
  | nil => exact Or.inr ⟨i, by simp [Nat.ModEq]⟩
  | cons b l ih =>
    rcases ih with ⟨hz,hk⟩ | ⟨j,he,hle,hmod,hend⟩
    · left
      cases b <;> simp only [word_false, word_true, mul_apply_eq_comp, hz, map_zero, true_and]
      · exact (List.count_cons_of_ne (by decide : false ≠ true)).symm ▸ hk
      · rw [List.count_cons_self]; exact Nat.succ_pos _
    cases b with
    | false =>
      obtain ⟨h1, h2, h3⟩ := step_distance hp hpd j
      right
      refine ⟨step hp hpd j, ?_, ?_, ?_, ?_⟩
      · rw [word_false, mul_apply_eq_comp, he, vacuum_basis]
      · rw [List.count_cons_of_ne (by decide : false ≠ true), List.length_cons]
        omega
      · rw [List.count_cons_of_ne (by decide : false ≠ true), List.length_cons, add_assoc]
        exact (h2.add_left l.length).trans hmod
      · rw [List.count_cons_of_ne (by decide : false ≠ true), List.length_cons]
        intro hk
        have := hend hk
        omega
    | true =>
      by_cases hj : j.val = 0
      · right
        refine ⟨last (hp.trans_le hpd), ?_, ?_, ?_, ?_⟩
        · rw [word_true, mul_apply_eq_comp, he, mark_basis, ite_eq_left hj]
        · rw [List.count_cons_self, List.length_cons, add_mul, one_mul]
          simp only [last]
          omega
        · rw [List.count_cons_self, List.length_cons, add_mul, one_mul]
          simp only [last]
          rw [show l.length + 1 + (D - 1) = l.length + D by omega,
              show l.count true * D + D + i.val = l.count true * D + i.val + D by omega]
          rw [hj, add_zero] at hmod
          exact hmod.add_right D
        · simp
      · left
        rw [word_true, mul_apply_eq_comp, he, mark_basis, ite_eq_right hj, List.count_cons_self]
        exact ⟨rfl, Nat.succ_pos _⟩


private theorem forced_count {k n : ℕ} (hp : 2 ≤ p) (hcong : n ≡ D [MOD p])
    (hc : n.Coprime p) (hupper : n < (p + 1) * D) (hsize : k * D ≤ n)
    (hclosed : n ≡ k * D [MOD p]) : k = 1 := by
  have hkn : k * n ≡ 1 * n [MOD p] := by
    rw [one_mul]
    exact (hcong.mul_left k).trans hclosed.symm
  have hk : k ≡ 1 [MOD p] :=
    Nat.ModEq.cancel_right_of_coprime hc.symm.gcd_eq_one hkn
  have hkl : k < p + 1 := Nat.lt_of_mul_lt_mul_right (hsize.trans_lt hupper)
  have hkp : k < p := by
    by_contra h
    have he : k = p := by omega
    rw [he] at hk
    have hd := Nat.modEq_zero_iff_dvd.mp
      (hk.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
    have := Nat.le_of_dvd (by decide : 0 < 1) hd
    omega
  exact hk.eq_of_lt_of_lt hkp (by omega)

private theorem trace_zero {n : ℕ} (hp : 2 ≤ p) (hpd : p ≤ D)
    (hcong : n ≡ D [MOD p]) (hc : n.Coprime p) (hupper : n < (p + 1) * D)
    (l : List Bool) (hlen : l.length = n) (hcount : l.count true ≠ 1) :
    LinearMap.trace ℂ (V D) (word (vacuum (by omega : 0 < p) hpd)
      (mark (by omega : 0 < D)) l) = 0 := by
  rw [trace_basis]
  apply Finset.sum_eq_zero
  intro i _
  rcases path (by omega : 0 < p) hpd l i with ⟨hz, _⟩ | ⟨j, he, hsize, hmod, _⟩
  · rw [hz]; rfl
  have hij : i ≠ j := by
    intro hij
    subst j
    rw [hlen] at hsize hmod
    exact hcount (forced_count hp hcong hc hupper
      (Nat.le_of_add_le_add_right hsize) (Nat.ModEq.add_right_cancel' i.val hmod))
  rw [he, Pi.basisFun_apply, Pi.single_eq_of_ne hij]


private theorem trace_return (hp : 0 < p) (hpd : p ≤ D) (l : List Bool)
    (hzero : l.count true = 0) (hlen : D ≤ l.length + 1)
    (hcong : l.length + 1 ≡ D [MOD p]) :
    LinearMap.trace ℂ (V D) (mark (hp.trans_le hpd) *
      word (vacuum hp hpd) (mark (hp.trans_le hpd)) l) = 1 := by
  let z := last (hp.trans_le hpd)
  have hz : z.val + 1 = D := by simp only [z, last]; omega
  rw [trace_basis, Finset.sum_eq_single_of_mem z (Finset.mem_univ z)]
  · rcases path hp hpd l z with ⟨_, h⟩ | ⟨j, he, _, hm, hend⟩
    · omega
    rw [hzero, zero_mul, zero_add] at hm
    have hsmall : j.val < p := by
      have := hend hzero
      omega
    have hcong' : l.length + 0 ≡ z.val [MOD p] := by
      apply Nat.ModEq.add_right_cancel' 1
      rw [hz, add_zero]
      exact hcong
    have hj := (Nat.ModEq.add_left_cancel' l.length
      (hm.trans hcong'.symm)).eq_of_lt_of_lt hsmall hp
    rw [mul_apply_eq_comp, he, mark_basis, ite_eq_left hj]
    change basis D z z = 1
    rw [Pi.basisFun_apply, Pi.single_eq_same]
  · intro i _ hiz
    rcases path hp hpd l i with ⟨_, h⟩ | ⟨j, he, _, _, _⟩
    · omega
    rw [mul_apply_eq_comp, he, mark_basis]
    split
    · change basis D z i = 0
      rw [Pi.basisFun_apply, Pi.single_eq_of_ne hiz]
    · rfl

private theorem trace_one {n : ℕ} (hp : 0 < p) (hpd : p ≤ D)
    (hcong : n ≡ D [MOD p]) (hlower : D ≤ n)
    (l : List Bool) (hlen : l.length = n) (hcount : l.count true = 1) :
    LinearMap.trace ℂ (V D) (word (vacuum hp hpd) (mark (hp.trans_le hpd)) l) = 1 := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem (List.count_pos_iff.mp
    (show 0 < l.count true by omega))
  rw [List.count_append, List.count_cons_self] at hcount
  rw [List.length_append, List.length_cons] at hlen
  have hc : (t ++ s).count true = 0 := by rw [List.count_append]; omega
  have hl : (t ++ s).length + 1 = n := by rw [List.length_append]; omega
  rw [word_append, word_true, LinearMap.trace_mul_comm, mul_assoc, ← word_append]
  apply trace_return hp hpd (t ++ s) hc
  · rwa [hl]
  · rwa [hl]

/-- Trace for every word, including the vacuum word. -/
theorem trace_word {n : ℕ} (hp : 2 ≤ p) (hpd : p ≤ D) (hcong : n ≡ D [MOD p])
    (hc : n.Coprime p) (hlower : D ≤ n) (hupper : n < (p + 1) * D)
    (l : List Bool) (hlen : l.length = n) :
    LinearMap.trace ℂ (V D) (word (vacuum (by omega : 0 < p) hpd)
      (mark (by omega : 0 < D)) l) = if l.count true = 1 then 1 else 0 := by
  split
  · exact trace_one (by omega : 0 < p) hpd hcong hlower l hlen (by assumption)
  · exact trace_zero hp hpd hcong hc hupper l hlen (by assumption)

end WState.Cycle

namespace WState

/-- Zero-one coefficients in the standard basis, over the complex numbers. -/
def ZeroOne {D : ℕ} (X : End ℂ (Fin D → ℂ)) : Prop :=
  ∀ i j : Fin D, LinearMap.toMatrix' X i j = 0 ∨ LinearMap.toMatrix' X i j = 1

/-- Exact representation, with the all-zero word included. -/
def FullRepresentation {D : ℕ} (A B : End ℂ (Fin D → ℂ)) (n : ℕ) : Prop :=
  ∀ l : List Bool, l.length = n →
    LinearMap.trace ℂ (Fin D → ℂ) (word A B l) = if l.count true = 1 then 1 else 0

theorem FullRepresentation.represents {D n : ℕ} {A B : End ℂ (Fin D → ℂ)}
    (h : FullRepresentation A B n) : Represents A B n :=
  fun l hl _ => h l hl

/-- A cycle with a terminal path. This is the finite construction of Proposition 3.1. -/
theorem cycle_representation {n p a : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a)
    (hcong : n ≡ a [MOD p]) (hc : n.Coprime p) (hlower : p + a ≤ n)
    (hupper : n < (p + 1) * (p + a)) :
    ∃ A B : End ℂ (Fin (p + a) → ℂ), ZeroOne A ∧ ZeroOne B ∧
      FullRepresentation A B n ∧ Represents A B n := by
  have hpd : p ≤ p + a := by omega
  have hp0 : 0 < p := by omega
  have hD : 0 < p + a := by omega
  have hd : n ≡ p + a [MOD p] := by
    have hpa : p + a ≡ a [MOD p] := by
      simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)).add_right a
    exact hcong.trans hpa.symm
  have hf : FullRepresentation (Cycle.vacuum hp0 hpd) (Cycle.mark hD) n :=
    Cycle.trace_word hp hpd hd hc hlower hupper
  refine ⟨Cycle.vacuum hp0 hpd, Cycle.mark hD, ?_, ?_, hf, hf.represents⟩
  · intro i j
    rw [Cycle.vacuum_entry]
    split <;> simp
  · intro i j
    rw [Cycle.mark_entry]
    split <;> simp

end WState
