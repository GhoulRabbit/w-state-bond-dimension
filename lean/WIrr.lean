import WDimension
import WOrbit
import WStabilizer

/-! The normalized words are ordered products of the orbit marks.
An invariant subspace for these marks would force all these products
into a stabilizer of dimension at most D(D-1)+1. -/
noncomputable section
namespace WState
open Module
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {A B : End ℂ V}
    {n j : ℕ} {U : Submodule ℂ V}

theorem normalized_product (ha : IsUnit A)
    (hU : ∀ i : Fin n, ∀ x ∈ U, orbitMark A B ha i.val x ∈ U)
    (L : List (End ℂ V)) (hn : L.length ≤ n)
    (hL : ∀ X ∈ L, X = A ∨ X ∈ ({B} : Set (End ℂ V))) :
    L.prod * (vacuumInv A ha)^L.length ∈ stab U := by
  induction L using List.reverseRecOn with
  | nil =>
    rw [List.prod_nil,List.length_nil,pow_zero,one_mul]
    exact stab_iff.mpr fun _ h => h
  | append_singleton L X ih =>
    rw [List.length_append,List.length_singleton] at hn
    have h := ih (by omega) (fun Y hy => hL Y (List.mem_append.mpr (Or.inl hy)))
    have hx := hL X (List.mem_append.mpr (Or.inr (List.mem_singleton_self _)))
    rw [List.length_append,List.length_singleton,List.prod_append,List.prod_singleton]
    rcases hx with rfl|hB
    · rwa [append_vacuum]
    have he : X = B := hB
    rw [he,append_mark]
    exact stab_mul h (stab_iff.mpr (hU ⟨L.length,hn⟩))

def normalizedWords (A B : End ℂ V) (ha : IsUnit A) (j : ℕ) : Submodule ℂ (End ℂ V) :=
  (allWords A {B} j).map (LinearMap.mulRight ℂ ((vacuumInv A ha)^j))

theorem normalized_le_stab (ha : IsUnit A)
    (hU : ∀ i : Fin n, ∀ x ∈ U, orbitMark A B ha i.val x ∈ U)
    (hj : j ≤ n) : normalizedWords A B ha j ≤ stab U := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨L,rfl,hL,rfl⟩
  exact normalized_product ha hU L hj hL

variable [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem normalized_dimension (A B : End ℂ V) (ha : IsUnit A) (j : ℕ) :
    finrank ℂ (normalizedWords A B ha j) = finrank ℂ (allWords A {B} j) := by
  have hi : Function.Injective (LinearMap.mulRight ℂ ((vacuumInv A ha)^j)) :=
    fun _ _ h => ((vacuumInv_unit A ha).pow j).mul_right_cancel h
  exact ((allWords A {B} j).equivMapOfInjective _ hi).finrank_eq.symm

theorem Represents.orbit_dim (h : Represents A B n) (ha : IsUnit A)
    (hj : j < n) : j+1 ≤ finrank ℂ (normalizedWords A B ha j) := by
  rw [normalized_dimension]
  exact h.all_growth ha hj

theorem Represents.orbit_stab_bound (h : Represents A B n) (ha : IsUnit A)
    (hU : ∀ i : Fin n, ∀ x ∈ U, orbitMark A B ha i.val x ∈ U) :
    n ≤ finrank ℂ (stab U) := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ m =>
    exact (h.orbit_dim ha (Nat.lt_succ_self m)).trans
      (Submodule.finrank_mono (normalized_le_stab ha hU (Nat.le_succ m)))

theorem Represents.orbit_irreducible (h : Represents A B n)
    (hn : finrank ℂ V * (finrank ℂ V - 1) + 1 < n) (U : Submodule ℂ V)
    (hU : ∀ i : Fin n, ∀ x ∈ U, orbitMark A B (h.unit hn) i.val x ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  by_contra! hp
  exact (not_le_of_gt hn) ((h.orbit_stab_bound _ hU).trans (stab_bound hp.1 hp.2))

theorem Represents.orbit_irreducible_prefix (h : Represents A B n)
    (hn : finrank ℂ V * (finrank ℂ V - 1) + 1 < n) (U : Submodule ℂ V)
    (hU : ∀ i : Fin (n-1), ∀ x ∈ U, orbitMark A B (h.unit hn) i.val x ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  by_contra! hp
  have hj : n-1 < n := by omega
  have hb := (h.orbit_dim (h.unit hn) hj).trans
    (Submodule.finrank_mono (normalized_le_stab _ hU le_rfl))
  exact (not_le_of_gt hn) ((show n ≤ n-1+1 by omega).trans
    (hb.trans (stab_bound hp.1 hp.2)))

end WState
