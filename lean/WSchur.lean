import WBal
import WMin
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! A balanced change of coordinates and Schur's lemma for a finite
matrix family. All functionals in the last result are evaluated on the
original matrices, before the common change of basis. -/
noncomputable section
namespace WState
open scoped Matrix

variable {d : ℕ} {ι : Type*}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- The common centralizer of an irreducible complex matrix family consists of scalars. -/
theorem irreducible_centralizer_scalar (P : ι → Mat)
    (hirr : ∀ U : Submodule ℂ (Fin d → ℂ),
      (∀ a x, x ∈ U → (P a).mulVec x ∈ U) → U = ⊥ ∨ U = ⊤)
    (Z : Mat) (hc : ∀ a, P a * Z = Z * P a) : ∃ c : ℂ, Z = c • (1 : Mat) := by
  cases isEmpty_or_nonempty (Fin d) with
  | inl _ => exact ⟨0, Subsingleton.elim _ _⟩
  | inr _ =>
    obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue (Matrix.toLin' Z)
    let U := Module.End.eigenspace (Matrix.toLin' Z) c
    have hU : ∀ a x, x ∈ U → (P a).mulVec x ∈ U := by
      intro a x hx
      have he := Module.End.mem_eigenspace_iff.mp hx
      apply Module.End.mem_eigenspace_iff.mpr
      change Z *ᵥ x = c • x at he
      change Z *ᵥ (P a *ᵥ x) = c • (P a *ᵥ x)
      rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul]
    have ht : U = ⊤ := (hirr U hU).resolve_left (Module.End.hasEigenvalue_iff.mp hc')
    refine ⟨c, Matrix.toLin'.injective ?_⟩
    rw [map_smul]
    apply LinearMap.ext
    intro x
    have hx : x ∈ U := by rw [ht]; exact Submodule.mem_top
    change Z *ᵥ x = c • ((1 : Mat) *ᵥ x)
    rw [Matrix.one_mulVec]
    exact Module.End.mem_eigenspace_iff.mp hx

private def shift (S : Mat) : Mat →ₗ[ℂ] Mat :=
  (LinearMap.mulRight ℂ (Ring.inverse S)).comp (LinearMap.mulLeft ℂ S)

variable [Fintype ι]

/-- The decomposition descends through a simultaneous similarity. -/
theorem conjugate_decomposition (P Q : ι → Mat) (S : Mat)
    (hu : IsUnit S) (hi : ∀ a, Q a * S = S * P a)
    (hb : ∑ a, (Q a * (Q a)ᴴ - (Q a)ᴴ * Q a) = 0)
    (M : Submodule ℂ Mat) (hs : ∀ a Y, Y ∈ M → P a * Y - Y * P a ∈ M) :
    M = Submodule.span ℂ {Z | ∃ a Y, Y ∈ M ∧ P a * Y - Y * P a = Z} ⊔
      (M ⊓ balancedCentralizer P) := by
  let C := shift S
  have he (Y : Mat) : C Y * S = S * Y := by
    change S * Y * Ring.inverse S * S = _
    rw [mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]
  have hinj : Function.Injective C := by
    intro X Y h
    apply hu.mul_right_inj.mp
    rw [← he, ← he, h]
  have heq (a : ι) (Y : Mat) :
      Q a * C Y - C Y * Q a = C (P a * Y - Y * P a) := by
    apply hu.mul_left_inj.mp
    rw [sub_mul, he, mul_assoc (Q a), he, ← mul_assoc (Q a), hi,
      mul_assoc (C Y), hi, ← mul_assoc (C Y), he, mul_sub, mul_assoc, mul_assoc]
  let N := Submodule.span ℂ {Z | ∃ a Y, Y ∈ M ∧ P a * Y - Y * P a = Z}
  have hn : N ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, Y, hY, rfl⟩
    exact hs a Y hY
  have ht (a : ι) (Z : Mat) (hZ : Z ∈ M.map C) : Q a * Z - Z * Q a ∈ N.map C := by
    obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.mp hZ
    exact Submodule.mem_map.mpr ⟨_, Submodule.subset_span ⟨a, Y, hY, rfl⟩, (heq a Y).symm⟩
  have hle : Submodule.span ℂ {Z | ∃ a Y, Y ∈ M.map C ∧ Q a * Y - Y * Q a = Z}
      ≤ N.map C := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, Y, hY, rfl⟩
    exact ht a Y hY
  apply le_antisymm _ (sup_le hn inf_le_left)
  intro X hX
  have hx : C X ∈ M.map C := Submodule.mem_map.mpr ⟨X, hX, rfl⟩
  rw [balanced_decomposition Q (M.map C) hb
    (fun a Y hY => Submodule.map_mono hn (ht a Y hY))] at hx
  obtain ⟨u, hu', v, hv, huv⟩ := Submodule.mem_sup.mp hx
  obtain ⟨U, hU, rfl⟩ := Submodule.mem_map.mp (hle hu')
  obtain ⟨V, hV, rfl⟩ := Submodule.mem_map.mp hv.1
  refine Submodule.mem_sup.mpr ⟨U, hU, V, ⟨hV, ?_⟩, hinj ((map_add C U V).trans huv)⟩
  apply (mem_balancedCentralizer P V).mpr
  intro a
  apply sub_eq_zero.mp
  apply hinj
  rw [map_zero, ← heq, (mem_balancedCentralizer Q _).mp hv.2 a, sub_self]

/-- Every pair of annihilating functionals has dependent restrictions to the invariant space. -/
theorem irreducible_functionals (P : ι → Mat)
    (hirr : ∀ U : Submodule ℂ (Fin d → ℂ),
      (∀ a x, x ∈ U → (P a).mulVec x ∈ U) → U = ⊥ ∨ U = ⊤)
    (M : Submodule ℂ Mat)
    (hs : ∀ a Y, Y ∈ M → P a * Y - Y * P a ∈ M)
    (f g : Mat →ₗ[ℂ] ℂ)
    (hf : ∀ a Y, Y ∈ M → f (P a * Y - Y * P a) = 0)
    (hg : ∀ a Y, Y ∈ M → g (P a * Y - Y * P a) = 0) :
    ∀ x ∈ M, ∀ y ∈ M, f x * g y = f y * g x := by
  obtain ⟨S, Q, hu, hi, hb⟩ := exists_balanced P hirr
  have hn : Submodule.span ℂ {Z | ∃ a Y, Y ∈ M ∧ P a * Y - Y * P a = Z}
      ≤ LinearMap.ker f ⊓ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, Y, hY, rfl⟩
    exact ⟨hf a Y hY, hg a Y hY⟩
  have rep (X : Mat) (hX : X ∈ M) : ∃ c : ℂ, f X = c * f 1 ∧ g X = c * g 1 := by
    rw [conjugate_decomposition P Q S hu hi hb M hs] at hX
    obtain ⟨U, hU, V, hV, rfl⟩ := Submodule.mem_sup.mp hX
    obtain ⟨c, rfl⟩ := irreducible_centralizer_scalar P hirr V
      ((mem_balancedCentralizer P V).mp hV.2)
    have hf' : f U = 0 := (hn hU).1
    have hg' : g U = 0 := (hn hU).2
    exact ⟨c, by simp only [map_add, hf', zero_add, map_smul, smul_eq_mul],
      by simp only [map_add, hg', zero_add, map_smul, smul_eq_mul]⟩
  intro x hx y hy
  obtain ⟨c, hfx, hgx⟩ := rep x hx
  obtain ⟨e, hfy, hgy⟩ := rep y hy
  rw [hfx, hgx, hfy, hgy]
  ac_rfl

end WState
