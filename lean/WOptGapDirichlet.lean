import WOptBase
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic

namespace WState.Bounds.Gap

/-- Pigeonholing the residues of floors makes the simultaneous error at most one. -/
theorem simultaneous {L J : ℕ} (hL : 0 < L) (f : Fin J → ℝ) :
    ∃ v : ℕ, 1 ≤ v ∧ v ≤ L ^ J ∧
      ∀ j : Fin J, ∃ k : ℤ, |(v : ℝ) * f j - (L : ℝ) * k| ≤ 1 := by
  letI : NeZero L := ⟨hL.ne'⟩
  let F : Fin (L ^ J + 1) → Fin J → ZMod L :=
    fun i j => (⌊(i.val : ℝ) * f j⌋ : ℤ)
  have hcard : Fintype.card (Fin J → ZMod L) < Fintype.card (Fin (L ^ J + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    omega
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F hcard
  have hpair : ∃ i j : Fin (L ^ J + 1), i.val < j.val ∧ F i = F j := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i,j,h,he⟩
    · exact ⟨j,i,h,he.symm⟩
  obtain ⟨u,w,hu,hw⟩ := hpair
  refine ⟨w.val - u.val, by omega, by omega, ?_⟩
  intro r
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub
    ⌊(u.val : ℝ) * f r⌋ ⌊(w.val : ℝ) * f r⌋ L).mp (congrFun hw r)
  have hr : (⌊(w.val : ℝ) * f r⌋ : ℝ) - (⌊(u.val : ℝ) * f r⌋ : ℝ) =
      (L : ℝ) * k := by exact_mod_cast hk
  refine ⟨k, ?_⟩
  rw [Nat.cast_sub hu.le, ← hr, abs_le]
  constructor
  · linarith only [Int.floor_le ((w.val : ℝ) * f r),
      Int.lt_floor_add_one ((u.val : ℝ) * f r)]
  · linarith only [Int.floor_le ((u.val : ℝ) * f r),
      Int.lt_floor_add_one ((w.val : ℝ) * f r)]


/-- The approximation is made at an even multiple of L. -/
theorem simultaneous_sqrt {L : ℕ} (hL : 0 < L) (J : ℕ) :
    ∃ v : ℕ, 1 ≤ v ∧ v ≤ L ^ J ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ J → ∃ k : ℤ,
        |(↑(2 * (L * v)) : ℝ) * Real.sqrt ((j : ℝ) - 1 / 2) - (L : ℝ) * k| ≤ 1 := by
  let f : Fin J → ℝ := fun i => 2 * (L : ℝ) * Real.sqrt ((↑(i.val + 1) : ℝ) - 1 / 2)
  obtain ⟨v,hv,hv',h⟩ := simultaneous hL f
  refine ⟨v,hv,hv',?_⟩
  intro j hj hj'
  obtain ⟨k,hk⟩ := h ⟨j-1,by omega⟩
  simp only [f, Nat.sub_add_cancel hj] at hk
  refine ⟨k, ?_⟩
  push_cast
  rw [show 2 * ((L : ℝ) * v) * Real.sqrt ((j : ℝ) - 1 / 2) =
    v * (2 * (L : ℝ) * Real.sqrt ((j : ℝ) - 1 / 2)) by ring]
  exact hk

end WState.Bounds.Gap
