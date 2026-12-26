import WSchur

/-! Transport the result to the endomorphism algebra without any chosen
inner product or coordinate system on the input space. -/
noncomputable section
namespace WState
open Module

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem irreducible_functionals_end (P : ι → End ℂ V)
    (hirr : ∀ U : Submodule ℂ V,
      (∀ a x, x ∈ U → P a x ∈ U) → U = ⊥ ∨ U = ⊤)
    (M : Submodule ℂ (End ℂ V))
    (hs : ∀ a Y, Y ∈ M → P a * Y - Y * P a ∈ M)
    (f g : End ℂ V →ₗ[ℂ] ℂ)
    (hf : ∀ a Y, Y ∈ M → f (P a * Y - Y * P a) = 0)
    (hg : ∀ a Y, Y ∈ M → g (P a * Y - Y * P a) = 0) :
    ∀ x ∈ M, ∀ y ∈ M, f x * g y = f y * g x := by
  let b := finBasis ℂ V
  let A := LinearMap.toMatrixAlgEquiv b
  let Q := fun a => A (P a)
  let e := b.equivFun
  have he (a : ι) (x : V) : (Q a).mulVec (e x) = e (P a x) :=
    LinearMap.toMatrix_mulVec_repr b b (P a) x
  have hQ (U : Submodule ℂ (Fin (finrank ℂ V) → ℂ))
      (hU : ∀ a x, x ∈ U → (Q a).mulVec x ∈ U) : U = ⊥ ∨ U = ⊤ := by
    have hw (a : ι) (x : V) (hx : x ∈ U.comap e.toLinearMap) :
        P a x ∈ U.comap e.toLinearMap := by
      change e (P a x) ∈ U
      rw [← he]
      exact hU a _ hx
    rcases hirr _ hw with h | h
    · left
      apply eq_bot_iff.mpr
      intro y hy
      obtain ⟨x, rfl⟩ := e.surjective y
      have hx : x ∈ U.comap e.toLinearMap := hy
      rw [h, Submodule.mem_bot] at hx
      rw [hx, map_zero]
      exact Submodule.zero_mem _
    · right
      apply eq_top_iff.mpr
      intro y _
      obtain ⟨x, rfl⟩ := e.surjective y
      change x ∈ U.comap e.toLinearMap
      rw [h]
      exact Submodule.mem_top
  let N := M.comap A.symm.toLinearMap
  have hc (a : ι) (Y) : A.symm (Q a * Y - Y * Q a) =
      P a * A.symm Y - A.symm Y * P a := by
    simp only [Q, map_sub, map_mul, AlgEquiv.symm_apply_apply]
  have hn (a : ι) (Y) (hY : Y ∈ N) : Q a * Y - Y * Q a ∈ N := by
    change A.symm (Q a * Y - Y * Q a) ∈ M
    rw [hc]
    exact hs a _ hY
  have transfer (l : End ℂ V →ₗ[ℂ] ℂ)
      (hl : ∀ a Y, Y ∈ M → l (P a * Y - Y * P a) = 0)
      (a : ι) (Y) (hY : Y ∈ N) :
      (l.comp A.symm.toLinearMap) (Q a * Y - Y * Q a) = 0 := by
    change l (A.symm (Q a * Y - Y * Q a)) = 0
    rw [hc]
    exact hl a _ hY
  have mem (x : End ℂ V) (hx : x ∈ M) : A x ∈ N := by
    change A.symm (A x) ∈ M
    rwa [AlgEquiv.symm_apply_apply]
  intro x hx y hy
  have h := irreducible_functionals Q hQ N hn
    (f.comp A.symm.toLinearMap) (g.comp A.symm.toLinearMap)
    (transfer f hf) (transfer g hg) (A x) (mem x hx) (A y) (mem y hy)
  change f (A.symm (A x)) * g (A.symm (A y)) =
    f (A.symm (A y)) * g (A.symm (A x)) at h
  simpa only [AlgEquiv.symm_apply_apply] using h

end WState
