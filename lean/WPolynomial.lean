import WBase
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Filter.Cofinite

/-! A vector family is built from constants by addition and multiplication
by the parameter. A finite independent family stays independent except at
finitely many parameter values. -/
noncomputable section
namespace WState
open Module Filter Polynomial
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
inductive Param : (ℂ → V) → Prop where
  | const (v : V) : Param (fun _ => v)
  | add {f g} : Param f → Param g → Param (fun t => f t + g t)
  | step {f} : Param f → Param (fun t => t • f t)

theorem Param.map {U : Type*} [AddCommGroup U] [Module ℂ U]
    {f : ℂ → V} (h : Param f) (l : V →ₗ[ℂ] U) : Param (fun t => l (f t)) := by
  induction h with
  | const v => exact .const _
  | add _ _ i j => simp only [map_add]; exact .add i j
  | step _ i => simp only [map_smul]; exact .step i

theorem Param.eval {f : ℂ → V} (h : Param f) (l : V →ₗ[ℂ] ℂ) :
    ∃ p : ℂ[X], ∀ t : ℂ, Polynomial.eval t p = l (f t) := by
  induction h with
  | const v => exact ⟨C (l v), fun _ => eval_C⟩
  | add _ _ i j =>
    obtain ⟨p, hp⟩ := i
    obtain ⟨q, hq⟩ := j
    exact ⟨p+q, fun t => by rw [eval_add, hp, hq, map_add]⟩
  | step _ i =>
    obtain ⟨p,hp⟩ := i
    exact ⟨X*p, fun t => by rw [eval_mul, eval_X, hp, map_smul, smul_eq_mul]⟩

theorem Param.endMul {f g : ℂ → Module.End ℂ V} (h : Param f) (k : Param g) :
    Param (fun t => f t * g t) := by
  induction h with
  | const a => exact k.map (LinearMap.mulLeft ℂ a)
  | add _ _ i j => simp only [add_mul]; exact .add i j
  | step _ i => simp only [smul_mul_assoc]; exact .step i

theorem Param.endPow {f : ℂ → Module.End ℂ V} (h : Param f) (n : ℕ) :
    Param (fun t => (f t)^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .const _
  | succ n ih => simp only [pow_succ]; exact ih.endMul h

theorem generic_independent {ι : Type*} [Fintype ι]
    (u : ℂ → ι → V) (h : ∀ i, Param (fun t => u t i))
    {a : ℂ} (ha : LinearIndependent ℂ (u a)) :
    ∀ᶠ t in cofinite, LinearIndependent ℂ (u t) := by
  classical
  let U := Submodule.span ℂ (Set.range (u a))
  obtain ⟨r, hr⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  let b : Basis ι ℂ U := Basis.span ha
  let l : V →ₗ[ℂ] (ι → ℂ) := LinearMap.pi fun i => (b.coord i).comp r
  have hev (i j : ι) : l (u a i) j = if i = j then 1 else 0 := by
    have hri : r (u a i) = b i := by
      have hi := LinearMap.congr_fun hr (b i)
      have hbi : U.subtype (b i) = u a i := congrArg (fun w : U => (w : V)) (Basis.span_apply ha i)
      rw [LinearMap.comp_apply, hbi] at hi
      exact hi
    change (b.coord j) (r (u a i)) = _
    rw [hri, Basis.coord_apply, Basis.repr_self]
    simp [Finsupp.single_apply, eq_comm]
  choose p hp using fun (i j : ι) => (h i).eval ((LinearMap.proj j).comp l)
  let M : Matrix ι ι ℂ[X] := Matrix.of p
  let N (t : ℂ) : Matrix ι ι ℂ := Matrix.of fun i j => l (u t i) j
  have deteq (t : ℂ) : Polynomial.eval t M.det = (N t).det := by
    change evalRingHom t M.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact hp i j t
  have h1 : N a = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact hev i j
  have hdet : M.det ≠ 0 := by
    intro h0
    have hd := deteq a
    rw [h0, eval_zero, h1, Matrix.det_one] at hd
    exact zero_ne_one hd
  have hp' : ∀ᶠ t in cofinite, Polynomial.eval t M.det ≠ 0 :=
    eventually_cofinite.mpr (by simpa only [not_ne_iff] using! Polynomial.finite_setOfPred_isRoot hdet)
  filter_upwards [hp'] with t ht
  rw [deteq] at ht
  exact LinearIndependent.of_comp l (Matrix.linearIndependent_rows_of_det_ne_zero ht)
end WState
