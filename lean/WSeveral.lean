import WPencilTrace
import WLinearize
import WSchurEnd
import WIrr

/-!
# Escape for several marked letters

Use the common space of all length-j words for every pencil. The finite
family of normalized letters, indexed by the alphabet and the position,
acts irreducibly whenever the isolated length exceeds the dimension bound.
-/

noncomputable section
namespace WState
open Module Filter
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A B M : End ℂ V} {S : Set (End ℂ V)} {m l j : ℕ}

namespace Several

theorem normalized (ha : IsUnit A) (U : Submodule ℂ V)
    (hU : ∀ a : ↥S × Fin m, ∀ x ∈ U, orbitMark A a.1.val ha a.2.val x ∈ U)
    (L : List (End ℂ V)) (hlen : L.length ≤ m)
    (hL : ∀ X ∈ L, X = A ∨ X ∈ S) :
    L.prod * (vacuumInv A ha)^L.length ∈ stab U := by
  induction L using List.reverseRecOn with
  | nil =>
    rw [List.prod_nil, List.length_nil, pow_zero, one_mul]
    exact stab_iff.mpr fun _ hx => hx
  | append_singleton L X ih =>
    rw [List.length_append, List.length_singleton] at hlen
    have hp := ih (by omega) (fun Y hy => hL Y (List.mem_append.mpr (Or.inl hy)))
    have hx := hL X (List.mem_append.mpr (Or.inr (List.mem_singleton_self _)))
    rw [List.length_append, List.length_singleton, List.prod_append, List.prod_singleton]
    rcases hx with rfl | hX
    · rwa [append_vacuum]
    rw [append_mark]
    exact stab_mul hp (stab_iff.mpr (hU (⟨X,hX⟩,⟨L.length,hlen⟩)))

theorem common_irr [FiniteDimensional ℂ V]
    (hM : M ∈ marked A S l) (h : Isolated A S M m)
    (ha : IsUnit A) (hn : finrank ℂ V * (finrank ℂ V - 1) < m)
    (U : Submodule ℂ V)
    (hU : ∀ a : ↥S × Fin m, ∀ x ∈ U, orbitMark A a.1.val ha a.2.val x ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  by_contra! hp
  let r := LinearMap.mulRight ℂ ((vacuumInv A ha)^m)
  have hi : Function.Injective r :=
    fun _ _ hxy => ((vacuumInv_unit A ha).pow m).mul_right_cancel hxy
  have hs : (allWords A S m).map r ≤ stab U := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨L,hl,hL,rfl⟩
    change L.prod * (vacuumInv A ha)^m ∈ stab U
    rw [← hl]
    exact normalized ha U hU L hl.le hL
  have hd := h.dimension hM ha (le_refl m) (allWords A S m)
    (marked_le_all A S m) (vacuum_mem A S m)
  rw [((allWords A S m).equivMapOfInjective r hi).finrank_eq] at hd
  exact (not_le.mpr hn) (Nat.le_of_succ_le_succ
    (hd.trans ((Submodule.finrank_mono hs).trans (stab_bound hp.1 hp.2))))

theorem diff (A : End ℂ V) (hB : B ∈ S) (t : ℂ) (j : ℕ) :
    (A + t • B)^j - A^j ∈ marked A S j := by
  have hi : marked A {B} j ≤ marked A S j := by
    apply Submodule.span_le.mpr
    rintro _ ⟨L,hl,⟨hL,Y,hy,hy'⟩,rfl⟩
    have hs : ({B} : Set (End ℂ V)) ⊆ S := Set.singleton_subset_iff.mpr hB
    exact Submodule.subset_span ⟨L,hl,⟨fun X hx => (hL X hx).imp_right (fun h => hs h),Y,hy,hs hy'⟩,rfl⟩
  exact hi (pencil_diff A B t j)

theorem lifted {F : End ℂ V →ₗ[ℂ] ℂ} (hB : B ∈ S) (t : ℂ)
    (hs : ¬ escapes (A + t • B) (marked A S j))
    (hf : ∀ Y ∈ marked A S j, ∀ Z ∈ marked A S j,
      Z * (A + t • B) = (A + t • B) * Y → F Z = F Y) :
    ∀ Y ∈ allWords A S j, ∃ Z ∈ allWords A S j,
      Z * (A + t • B) = (A + t • B) * Y ∧ F Z = F Y := by
  let X := A + t • B
  have hd : X^j - A^j ∈ marked A S j := diff A hB t j
  have hx : X^j ∈ allWords A S j := by
    simpa only [sub_add_cancel] using
      (allWords A S j).add_mem (marked_le_all _ _ _ hd) (vacuum_mem A S j)
  intro Y hy
  rw [allWords_eq] at hy
  obtain ⟨U,hU,W,hW,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hW
  let Y' := U - c • (X^j - A^j)
  have hy' : Y' ∈ marked A S j := Submodule.sub_mem _ hU (Submodule.smul_mem _ c hd)
  have he : ∃ Z ∈ marked A S j, Z * X = X * Y' := by
    by_contra hn
    exact hs ⟨Y', hy', fun Z hZ hz => hn ⟨Z,hZ,hz⟩⟩
  obtain ⟨Z,hz,he⟩ := he
  have hyx : U + c • A^j = Y' + c • X^j := by
    unfold Y'
    rw [smul_sub, sub_sub_eq_add_sub, sub_add_cancel]
  refine ⟨Z + c • X^j, Submodule.add_mem _ (marked_le_all A S j hz)
    (Submodule.smul_mem _ c hx), ?_, ?_⟩
  · change (Z + c • X^j) * X = X * _
    rw [hyx, add_mul, he, mul_add X Y', smul_mul_assoc, mul_smul_comm,
      ← pow_succ, ← pow_succ']
  · rw [hyx, map_add, map_add, hf _ hy' _ hz he]

theorem linearized [FiniteDimensional ℂ V] (ha : IsUnit A) (hB : B ∈ S)
    {F : End ℂ V →ₗ[ℂ] ℂ}
    (hs : ∀ t : ℂ, IsUnit (A + t • B) → ¬ escapes (A + t • B) (marked A S j))
    (hf : ∀ t : ℂ, ∀ Y ∈ marked A S j, ∀ Z ∈ marked A S j,
      Z * (A + t • B) = (A + t • B) * Y → F Z = F Y)
    (i : ℕ) (Y : End ℂ V) (hY : Y ∈ allWords A S j) :
    orbitMark A B ha i * Y - Y * orbitMark A B ha i ∈ allWords A S j ∧
      F (orbitMark A B ha i * Y - Y * orbitMark A B ha i) = 0 := by
  have h0 : IsUnit (A + (0 : ℂ) • B) := by simpa
  refine linearize_orbit ha _ F ?_ ?_ i Y hY
  · simpa only [zero_smul, add_zero] using lifted hB 0 (hs 0 h0) (hf 0)
  · have hX : Param (fun t : ℂ => A + t • B) := .add (.const A) (.step (.const B))
    filter_upwards [generic_unit hX (a:=0) h0] with t ht
    exact lifted hB t (hs t ht) (hf t)

end Several

variable [FiniteDimensional ℂ V]

/-- At least one pencil escapes the common marked space. -/
theorem several_escape (hs : S.Finite) (hM : M ∈ marked A S l) (h : Isolated A S M m)
    (ha : IsUnit A) (hn : finrank ℂ V * (finrank ℂ V - 1) < m)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ m) (F : End ℂ V →ₗ[ℂ] ℂ)
    (hf : ∃ Y ∈ marked A S j, F Y ≠ 0)
    (ht : ∀ B ∈ S, ∀ t : ℂ, ∀ Y ∈ marked A S j, ∀ Z ∈ marked A S j,
      Z * (A + t • B) = (A + t • B) * Y → F Z = F Y) :
    ∃ B ∈ S, ∃ t : ℂ, IsUnit (A + t • B) ∧ escapes (A + t • B) (marked A S j) := by
  by_contra! hstay
  letI := hs.fintype
  let P (a : ↥S × Fin m) := orbitMark A a.1.val ha a.2.val
  let G := vacuumTest A M (m-j)
  have hk : j + (m-j) = m := by
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hj
    rw [hq] at hj' ⊢
    exact Nat.add_sub_of_le hj'
  have hzero (Y : End ℂ V) (hy : Y ∈ marked A S j) : G Y = 0 := by
    apply h.2
    have hp := marked_pad hy (m-j)
    rwa [hk] at hp
  have hne : G (A^j) ≠ 0 := by
    change LinearMap.trace ℂ V (M * (A^j * A^(m-j))) ≠ 0
    rw [← pow_add, hk]
    exact h.1
  have hG (a : ↥S × Fin m) :=
    Several.linearized ha a.1.property (F:=G) (hstay _ a.1.property)
      (fun _ _ hy _ hz _ => (hzero _ hz).trans (hzero _ hy).symm) a.2.val
  have hF (a : ↥S × Fin m) :=
    Several.linearized ha a.1.property (F:=F) (hstay _ a.1.property)
      (ht _ a.1.property) a.2.val
  obtain ⟨Y,hY,hy⟩ := hf
  have e := irreducible_functionals_end P (Several.common_irr hM h ha hn)
    (allWords A S j) (fun a Z hZ => (hG a Z hZ).1) G F
    (fun a Z hZ => (hG a Z hZ).2) (fun a Z hZ => (hF a Z hZ).2)
    (A^j) (vacuum_mem A S j) Y (marked_le_all A S j hY)
  rw [hzero Y hY, zero_mul] at e
  exact mul_ne_zero hne hy e

end WState
