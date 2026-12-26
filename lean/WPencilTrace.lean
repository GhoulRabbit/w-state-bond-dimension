import WGeneric
import WDimension

/-! Two trace functionals on the span of length-j words. The first
one vanishes on the marked subspace. On that subspace we may replace
every copy of the unmarked letter in the second by a pencil member. -/
noncomputable section
namespace WState
open Module
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
local notation "E" => Module.End ℂ V
variable {A B Y Z : End ℂ V} {j k m : ℕ}

theorem pencil_right (t : ℂ) (hY : Y ∈ marked A {B} j) :
    Y * (A + t • B) ∈ marked A {B} (j+1) := by
  rw [mul_add, mul_smul_comm]
  exact Submodule.add_mem _ (marked_right hY (.inl rfl))
    (Submodule.smul_mem _ t (marked_right hY (.inr (Set.mem_singleton B))))

theorem pencil_left (t : ℂ) (hY : Y ∈ marked A {B} j) :
    (A + t • B) * Y ∈ marked A {B} (j+1) := by
  rw [add_mul, smul_mul_assoc]
  exact Submodule.add_mem _ (marked_left (.inl rfl) hY)
    (Submodule.smul_mem _ t (marked_left (.inr (Set.mem_singleton B)) hY))

theorem pencil_diff (A B : E) (t : ℂ) (j : ℕ) :
    (A + t • B)^j - A^j ∈ marked A {B} j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hm := Submodule.add_mem _ (pencil_right t ih)
      (Submodule.smul_mem _ t (show A^j * B ∈ marked A {B} (j+1) from by
        rw [Nat.add_comm]
        exact marked_pad_left (marked_one A (Set.mem_singleton B)) j))
    rw [sub_mul, mul_add (A^j), mul_smul_comm, sub_add_eq_sub_sub,
      sub_add_cancel] at hm
    simpa only [pow_succ] using hm

local notation "tr" => LinearMap.trace ℂ V

theorem Represents.swap (h : Represents A B (m+1)) (t : ℂ)
    (hY : Y ∈ marked A {B} j) (hj : j + k = m+1) :
    tr (Y * (A + t • B)^k) = tr (Y * A^k) := by
  induction k generalizing j Y with
  | zero => simp
  | succ k ih =>
    have hm : A^k * Y ∈ marked A {B} m := by
      have h' : j+k = m := by omega
      rw [← h']
      exact marked_pad_left hY k
    have he : tr (Y * B * A^k) = 0 := by
      rw [LinearMap.trace_mul_comm ℂ (Y*B) (A^k), ← mul_assoc,
        LinearMap.trace_mul_comm ℂ (A^k*Y) B]
      exact h.zero hm
    rw [pow_succ', ← mul_assoc, ih (pencil_right t hY) (by omega), mul_add,
      mul_smul_comm, add_mul, smul_mul_assoc, map_add, map_smul, he, smul_zero,
      add_zero, mul_assoc, ← pow_succ']

def vacuumTest (A B : E) (k : ℕ) : E →ₗ[ℂ] ℂ :=
  tr ∘ₗ ((LinearMap.mulLeft ℂ B).comp (LinearMap.mulRight ℂ (A^k)))

def markTest (A : E) (k : ℕ) : E →ₗ[ℂ] ℂ :=
  tr ∘ₗ LinearMap.mulRight ℂ (A^(k+1))

theorem Represents.vacuum_zero (h : Represents A B (m+1)) (hj : j + k = m)
    (hY : Y ∈ marked A {B} j) : vacuumTest A B k Y = 0 := by
  apply h.zero
  rw [← hj]
  exact marked_pad hY k



theorem Represents.test_eq (h : Represents A B (m+1)) (hj : j + k = m)
    (t : ℂ) (hy : Y ∈ marked A {B} j) (hz : Z ∈ marked A {B} j)
    (he : Z * (A + t • B) = (A + t • B) * Y) :
    markTest A k Z = markTest A k Y := by
  change tr (Z * A^(k+1)) = tr (Y * A^(k+1))
  rw [← h.swap t hz (by omega), ← h.swap t hy (by omega),
    pow_succ', ← mul_assoc, he, mul_assoc,
    LinearMap.trace_mul_comm ℂ (A+t•B) (Y * _), mul_assoc, ← pow_succ, pow_succ']

theorem pencil_in_all (A B : E) (j : ℕ) (t : ℂ) :
    (A + t • B)^j ∈ allWords A {B} j := by
  have hx := marked_le_all A {B} j (pencil_diff A B t j)
  simpa only [sub_add_cancel] using (allWords A {B} j).add_mem hx (vacuum_mem A {B} j)

theorem lift_invariance {F : E →ₗ[ℂ] ℂ} (t : ℂ)
    (hs : ¬ escapes (A + t • B) (marked A {B} j))
    (hf : ∀ Y ∈ marked A {B} j, ∀ Z ∈ marked A {B} j,
      Z * (A + t • B) = (A + t • B) * Y → F Z = F Y) :
    ∀ Y ∈ allWords A {B} j, ∃ Z ∈ allWords A {B} j,
      Z * (A + t • B) = (A + t • B) * Y ∧ F Z = F Y := by
  intro Y hy
  rw [allWords_eq] at hy
  obtain ⟨U,hU,R,hR,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hR
  let X := A + t • B
  let Y' := U - c • (X^j - A^j)
  have hy' : Y' ∈ marked A {B} j :=
    Submodule.sub_mem _ hU (Submodule.smul_mem _ c (pencil_diff A B t j))
  have he : ∃ Z ∈ marked A {B} j, Z * X = X * Y' := by
    by_contra hn
    exact hs ⟨Y', hy', fun Z hZ hz => hn ⟨Z,hZ,hz⟩⟩
  obtain ⟨Z,hz,he⟩ := he
  have hyx : U + c • A^j = Y' + c • X^j := by
    unfold Y'
    rw [smul_sub, sub_sub_eq_add_sub, sub_add_cancel]
  refine ⟨Z + c • X^j, Submodule.add_mem _ (marked_le_all A {B} j hz)
    (Submodule.smul_mem _ c (pencil_in_all A B j t)), ?_, ?_⟩
  · change (Z + c • X^j) * X = X * _
    rw [hyx, add_mul, he, mul_add X Y', smul_mul_assoc, mul_smul_comm,
      ← pow_succ, ← pow_succ']
  · rw [hyx, map_add, map_add, hf _ hy' _ hz he]
end WState
