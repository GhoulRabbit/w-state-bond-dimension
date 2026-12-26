import WPencilTrace
import WLinearize
import WSchurEnd
import WIrr

/-! The sharp length obstruction for complex periodic W representations.
Only words with a positive number of marks are used. -/

noncomputable section
namespace WState
open Module Filter
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {A B : End ℂ V} {j k m n : ℕ}
local notation "E" => Module.End ℂ V

theorem Represents.test_independent (h : Represents A B (m+1))
    (hj : j + k = m) (hp : 1 ≤ j) :
    ¬ (∀ U ∈ allWords A {B} j, ∀ W ∈ allWords A {B} j,
      vacuumTest A B k U * markTest A k W = vacuumTest A B k W * markTest A k U) := by
  intro e
  let W := B * A^(j-1)
  have hw : W ∈ marked A {B} j := by
    have hw' := marked_pad (marked_one A (Set.mem_singleton B)) (j-1)
    rwa [Nat.add_sub_cancel' hp] at hw'
  have hv : vacuumTest A B k (A^j) = 1 := by
    change LinearMap.trace ℂ V (B * (A^j * A^k)) = 1
    rw [← pow_add, hj, h.one]
  have ht : markTest A k W = 1 := by
    change LinearMap.trace ℂ V (B * A^(j-1) * A^(k+1)) = 1
    rw [mul_assoc, ← pow_add, show j-1+(k+1)=m by omega, h.one]
  have he := e _ (vacuum_mem A {B} j) _ (marked_le_all A {B} j hw)
  rw [hv, ht, h.vacuum_zero hj hw, one_mul, zero_mul] at he
  exact one_ne_zero he

variable [FiniteDimensional ℂ V]

theorem pencil_linearize (ha : IsUnit A)
    {F : E →ₗ[ℂ] ℂ}
    (hs : ∀ t : ℂ, IsUnit (A + t • B) → ¬ escapes (A + t • B) (marked A {B} j))
    (hf : ∀ t : ℂ, ∀ Y ∈ marked A {B} j, ∀ Z ∈ marked A {B} j,
      Z * (A + t • B) = (A + t • B) * Y → F Z = F Y)
    (i : ℕ) (Y : E) (hY : Y ∈ allWords A {B} j) :
    orbitMark A B ha i * Y - Y * orbitMark A B ha i ∈ allWords A {B} j ∧
      F (orbitMark A B ha i * Y - Y * orbitMark A B ha i) = 0 := by
  have h0 : IsUnit (A + (0 : ℂ) • B) := by simpa
  refine linearize_orbit ha _ F ?_ ?_ i Y hY
  · simpa only [zero_smul, add_zero] using lift_invariance 0 (hs 0 h0) (hf 0)
  · have hX : Param (fun t : ℂ => A + t • B) := .add (.const A) (.step (.const B))
    filter_upwards [generic_unit hX (a:=0) h0] with t ht
    exact lift_invariance t (hs t ht) (hf t)

theorem Represents.pencil_escape (h : Represents A B (m+1))
    (hn : finrank ℂ V * (finrank ℂ V - 1) + 1 < m+1)
    (hp : 1 ≤ j) (hj : j < m+1) :
    ∃ t : ℂ, IsUnit (A + t • B) ∧ escapes (A + t • B) (marked A {B} j) := by
  by_contra! hs
  let k := m - j
  have hk : j + k = m := Nat.add_sub_of_le (Nat.le_of_lt_succ hj)
  have hf := pencil_linearize (h.unit hn) (F := vacuumTest A B k) hs
    (fun _ _ hy _ hz _ => (h.vacuum_zero hk hz).trans (h.vacuum_zero hk hy).symm)
  have hg := pencil_linearize (h.unit hn) (F := markTest A k) hs
    (fun t _ hy _ hz he => h.test_eq hk t hy hz he)
  let P (i : Fin m) := orbitMark A B (h.unit hn) i.val
  apply h.test_independent hk hp
  exact irreducible_functionals_end P (h.orbit_irreducible_prefix hn)
    (allWords A {B} j) (fun a Y hY => (hf a.val Y hY).1)
    (vacuumTest A B k) (markTest A k)
    (fun a Y hY => (hf a.val Y hY).2) (fun a Y hY => (hg a.val Y hY).2)

/-- Sharp bound, with no condition on the all-zero word. -/
theorem Represents.sharp (h : Represents A B n) :
    n ≤ finrank ℂ V * (finrank ℂ V - 1) + 1 := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ m =>
    by_contra! hn
    have hX : Param (fun t : ℂ => A + t • B) := .add (.const A) (.step (.const B))
    have hu : IsUnit (A + (0 : ℂ) • B) := by simpa using h.unit hn
    exact (not_le_of_gt hn) (pencil_bound hX hu (marked A {B}) (Nat.succ_pos m)
      (fun t _ _ hy => pencil_right t hy) (fun t _ _ hy => pencil_left t hy)
      (fun _ hp hj => h.pencil_escape hn hp hj))

end WState
