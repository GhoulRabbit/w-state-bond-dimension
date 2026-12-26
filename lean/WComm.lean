import WBase
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! For a fixed invertible X, measure the part of each space of words
lying in the image of Y ↦ XY-YX. Right multiplication by X preserves
this image. Failure of conjugation invariance forces strict growth. -/
noncomputable section
namespace WState
open Module
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
local notation "E" => Module.End ℂ V

def commMap (X : E) : E →ₗ[ℂ] E :=
  LinearMap.mulLeft ℂ X - LinearMap.mulRight ℂ X

theorem commMap_apply (X Y : E) : commMap X Y = X * Y - Y * X := rfl

def imagePart (X : E) (M : Submodule ℂ E) : Submodule ℂ E :=
  M ⊓ LinearMap.range (commMap X)

theorem imagePart_right {X Y : E} {M P : Submodule ℂ E}
    (hr : ∀ Z ∈ M, Z * X ∈ P) (hy : Y ∈ imagePart X M) :
    Y * X ∈ imagePart X P := by
  refine ⟨hr Y hy.1, ?_⟩
  obtain ⟨Z, hz⟩ := hy.2
  refine ⟨Z * X, ?_⟩
  rw [← hz, commMap_apply, commMap_apply, sub_mul, ← mul_assoc X Z X]

variable [FiniteDimensional ℂ V]

theorem imagePart_lt {X : E} {M P : Submodule ℂ E}
    (hu : IsUnit X)
    (hr : ∀ Z ∈ M, Z * X ∈ P)
    (hl : ∀ Z ∈ M, X * Z ∈ P)
    (hw : ∃ Y ∈ M, ∀ Z ∈ M, Z * X ≠ X * Y) :
    finrank ℂ (imagePart X M) < finrank ℂ (imagePart X P) := by
  let f := (LinearMap.mulRight ℂ X).comp (imagePart X M).subtype
  have hf : Function.Injective f := by
    intro y z h
    apply Subtype.ext
    exact hu.mul_left_inj.mp h
  rw [← LinearMap.finrank_range_of_inj hf]
  apply Submodule.finrank_lt_finrank_of_lt
  constructor
  · rintro _ ⟨z, rfl⟩
    exact imagePart_right hr z.property
  · intro h
    obtain ⟨Y, hy, hn⟩ := hw
    have hY : X * Y - Y * X ∈ imagePart X P :=
      ⟨P.sub_mem (hl Y hy) (hr Y hy), ⟨Y, rfl⟩⟩
    obtain ⟨Z, hZ⟩ := h hY
    change (Z : E) * X = X * Y - Y * X at hZ
    apply hn (Z.val + Y) (M.add_mem Z.property.1 hy)
    rw [add_mul, hZ, sub_add_cancel]

theorem comm_length_bound {X : E} {n : ℕ} (W : ℕ → Submodule ℂ E)
    (hu : IsUnit X) (hn : 1 ≤ n)
    (hr : ∀ j, ∀ Z ∈ W j, Z * X ∈ W (j+1))
    (hl : ∀ j, ∀ Z ∈ W j, X * Z ∈ W (j+1))
    (hw : ∀ j, 1 ≤ j → j < n → ∃ Y ∈ W j, ∀ Z ∈ W j, Z * X ≠ X * Y) :
    n - 1 + finrank ℂ (LinearMap.ker (commMap X)) ≤ finrank ℂ V * finrank ℂ V := by
  have hb (j : ℕ) (hp : 1 ≤ j) (hj : j ≤ n) :
      j - 1 ≤ finrank ℂ (imagePart X (W j)) := by
    induction j with
    | zero => omega
    | succ i ih =>
      by_cases h0 : i = 0
      · subst i; exact Nat.zero_le _
      have h1 : 1 ≤ i := by omega
      have less := imagePart_lt hu (hr i) (hl i) (hw i h1 hj)
      have prev := ih h1 (by omega)
      omega
  have hlr : imagePart X (W n) ≤ LinearMap.range (commMap X) := inf_le_right
  have hh := (hb n hn le_rfl).trans (Submodule.finrank_mono hlr)
  have hd := LinearMap.finrank_range_add_finrank_ker (commMap X)
  rw [Module.finrank_linearMap] at hd
  omega

end WState
