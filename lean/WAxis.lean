import WRange

/-! The inverse on the eventual input image. No projection on the
output is used in the dimension count. -/
noncomputable section
namespace WState
open Module
variable {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] {A : End ℂ V}

structure Axis (A : End ℂ V) (E : Type*) [AddCommGroup E] [Module ℂ E] where
  incl : E →ₗ[ℂ] V
  g : End ℂ E
  l : End ℂ E
  gl : g * l = 1
  lg : l * g = 1
  intertwine : ∀ v, A (incl v) = incl (g v)

namespace Axis
variable (p : Axis A E)

theorem l_unit : IsUnit p.l := ⟨⟨p.l,p.g,p.lg,p.gl⟩,rfl⟩

theorem gl_apply (v : E) : p.g (p.l v) = v := DFunLike.congr_fun p.gl v

theorem lg_apply (v : E) : p.l (p.g v) = v := DFunLike.congr_fun p.lg v

theorem lg_pow (j : ℕ) (v : E) : (p.l^j) ((p.g^j) v) = v := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ,pow_succ',Module.End.mul_apply,Module.End.mul_apply,p.lg_apply,ih]

theorem lift_pow (j : ℕ) (v : E) : (A^j) (p.incl v) = p.incl ((p.g^j) v) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih,p.intertwine]

end Axis

variable [FiniteDimensional ℂ V]

def core (A : End ℂ V) : Axis A (eventual A) := by
  let E := eventual A
  let d := finrank ℂ V
  have h (x : V) (hx : x ∈ E) : A x ∈ E := by
    obtain ⟨y,rfl⟩ := hx
    refine ⟨A y,?_⟩
    change (A^d * A) y = (A * A^d) y
    rw [← pow_succ,← pow_succ']
  let g := A.restrict (p:=E) (q:=E) h
  have hs : Function.Surjective g := by
    intro x
    have h₁ : x.val ∈ LinearMap.range (A^(d+1)) := by
      rw [range_stable A ((nu_le A rfl).trans (Nat.le_succ _))]
      exact x.property
    obtain ⟨y,hy⟩ := h₁
    refine ⟨⟨(A^d) y,y,rfl⟩,Subtype.ext ?_⟩
    rw [pow_succ',Module.End.mul_apply] at hy
    exact hy
  let e := LinearEquiv.ofBijective g ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩
  refine ⟨E.subtype,g,e.symm.toLinearMap,?_,?_,fun _ => rfl⟩
  · apply LinearMap.ext
    intro x
    exact e.apply_symm_apply x
  · apply LinearMap.ext
    intro x
    exact e.symm_apply_apply x

def ontoCore (A : End ℂ V) {j : ℕ} (hj : nu A ≤ j) : V →ₗ[ℂ] (eventual A) :=
  (A^j).codRestrict (eventual A) (fun x => by
    rw [← range_stable A hj]
    exact ⟨x,rfl⟩)

theorem ontoCore_apply (A : End ℂ V) {j : ℕ} (hj : nu A ≤ j) (x : V) :
    (core A).incl (ontoCore A hj x) = (A^j) x := rfl

end WState
