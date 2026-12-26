import WBase
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! Eventual images, the nilpotence length on the discarded input,
and a pullback inside a stable finite-dimensional image. -/
noncomputable section
namespace WState
open Module LinearMap
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def eventual (A : Module.End ℂ V) := LinearMap.range (A ^ finrank ℂ V)
def rank (A : Module.End ℂ V) := finrank ℂ (eventual A)
omit [FiniteDimensional ℂ V] in
theorem lengthProof (A : Module.End ℂ V) :
    ∃ j : ℕ, LinearMap.ker (A ^ j) = LinearMap.ker (A ^ finrank ℂ V) :=
  ⟨_,rfl⟩
def nu (A : Module.End ℂ V) : ℕ := by
  classical
  exact Nat.find (lengthProof A)

omit [FiniteDimensional ℂ V] in
theorem nu_eq (A : Module.End ℂ V) : ker (A ^ nu A) = ker (A ^ finrank ℂ V) := by
  classical
  exact Nat.find_spec (lengthProof A)

omit [FiniteDimensional ℂ V] in
theorem nu_le (A : Module.End ℂ V) {j : ℕ}
    (h : ker (A ^ j) = ker (A ^ finrank ℂ V)) : nu A ≤ j := by
  classical
  exact Nat.find_min' (lengthProof A) h

theorem ker_stable (A : Module.End ℂ V) {j : ℕ} (hj : nu A ≤ j) :
    ker (A ^ j) = ker (A ^ finrank ℂ V) := by
  apply le_antisymm (Module.End.ker_pow_le_ker_pow_finrank A _)
  rw [← nu_eq A]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_comm,pow_add]
  exact LinearMap.ker_le_ker_comp _ _

theorem range_stable (A : Module.End ℂ V) {j : ℕ} (hj : nu A ≤ j) :
    range (A ^ j) = eventual A := by
  have h (m : ℕ) (hm : nu A ≤ m) : range (A ^ m) = range (A ^ nu A) := by
    have hh := LinearMap.finrank_range_add_finrank_ker (A ^ m)
    rw [ker_stable A hm,← nu_eq A] at hh
    have hq := LinearMap.finrank_range_add_finrank_ker (A ^ nu A)
    refine Submodule.eq_of_le_of_finrank_eq ?_ (Nat.add_right_cancel (hh.trans hq.symm))
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add]
    exact LinearMap.range_comp_le_range _ _
  exact (h j hj).trans (h _ (nu_le A rfl)).symm

theorem nu_bound (A : Module.End ℂ V) : nu A + rank A ≤ finrank ℂ V := by
  have hg (j : ℕ) (hj : j ≤ nu A) : j ≤ finrank ℂ (ker (A^j)) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hl : ker (A^j) < ker (A^(j+1)) := by
        refine lt_of_le_of_ne ?_ ?_
        · rw [pow_succ']
          exact LinearMap.ker_le_ker_comp _ _
        intro he
        have ht := Module.End.ker_pow_constant he (finrank ℂ V)
        rw [Module.End.ker_pow_eq_ker_pow_finrank_of_le (by omega :
          finrank ℂ V ≤ j + finrank ℂ V)] at ht
        exact Nat.not_succ_le_self _ (hj.trans (nu_le A ht))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
        (Submodule.finrank_lt_finrank_of_lt hl))
  have hh := hg _ le_rfl
  rw [nu_eq] at hh
  rw [add_comm]
  exact (Nat.add_le_add_left hh _).trans_eq (LinearMap.finrank_range_add_finrank_ker _)

theorem range_late (A : Module.End ℂ V) {i j : ℕ} (hi : finrank ℂ V ≤ i)
    (hj : finrank ℂ V ≤ j) : range (A^i) = range (A^j) :=
  (range_stable A ((nu_le A rfl).trans hi)).trans (range_stable A ((nu_le A rfl).trans hj)).symm

theorem cancel_late (X : Module.End ℂ V) {d : ℕ} (hd : finrank ℂ V ≤ d)
    {Y : Module.End ℂ V} (h : X^d * Y = X^d) (h' : ∃ Z, Y = X^d * Z) :
    Y * X^d = X^d := by
  obtain ⟨Z,hZ⟩ := h'
  ext v
  have hker : ker (X^(d+d)) ≤ ker (X^d) :=
    (Module.End.ker_pow_le_ker_pow_finrank X _).trans_eq
      (Module.End.ker_pow_eq_ker_pow_finrank_of_le hd).symm
  have hm : Z ((X^d) v) - v ∈ ker (X^(d+d)) := by
    rw [mem_ker,pow_add,map_sub,sub_eq_zero]
    rw [hZ,← mul_assoc] at h
    exact DFunLike.congr_fun h ((X^d) v)
  have hq := LinearMap.mem_ker.mp (hker hm)
  rw [map_sub,sub_eq_zero] at hq
  rw [hZ]
  exact hq

end WState
