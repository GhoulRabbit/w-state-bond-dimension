import WComm
import WPolynomial

/-! The centralizer of a complex endomorphism has dimension at least
the dimension of its underlying space. Compare along the line to a
cyclic shift, away from the finitely many bad parameters. -/
noncomputable section
namespace WState
open Module Filter
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
local notation "E" => Module.End ℂ V

theorem cyclic_powers (hd : 0 < finrank ℂ V) :
    ∃ T : E, LinearIndependent ℂ (fun i : Fin (finrank ℂ V) => T ^ i.val) := by
  let d := finrank ℂ V
  let b := finBasis ℂ V
  let u (i : Fin d) : V := if h : i.val + 1 < d then b ⟨i.val + 1, h⟩ else 0
  let T := b.constr ℂ u
  let v : V := b ⟨0, hd⟩
  have hp (i : ℕ) (hi : i < d) : (T ^ i) v = b ⟨i, hi⟩ := by
    induction i with
    | zero => rw [pow_zero]; rfl
    | succ i ih =>
      have hi' : i < d := by omega
      rw [pow_succ', Module.End.mul_apply, ih hi']
      change (b.constr ℂ u) (b ⟨i, hi'⟩) = _
      rw [Basis.constr_basis]
      exact dif_pos hi
  refine ⟨T, LinearIndependent.of_comp (LinearMap.applyₗ v) ?_⟩
  have he : (LinearMap.applyₗ v : E →ₗ[ℂ] V) ∘ (fun i : Fin d => T ^ i.val) = b := by
    funext i
    exact hp i.val i.isLt
  rw [he]
  exact b.linearIndependent

theorem rank_ge_of_family {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {r : ℕ} {M : Submodule ℂ U} {v : Fin r → U}
    (hi : LinearIndependent ℂ v) (hm : ∀ i, v i ∈ M) : r ≤ finrank ℂ M := by
  let w (i : Fin r) : M := ⟨v i, hm i⟩
  have hw : LinearIndependent ℂ w := LinearIndependent.of_comp M.subtype hi
  simpa using hw.fintype_card_le_finrank


theorem generic_comm_rank (X : ℂ → E) (hx : Param X) (a : ℂ) :
    ∀ᶠ t in cofinite, finrank ℂ (LinearMap.range (commMap (X a))) ≤
      finrank ℂ (LinearMap.range (commMap (X t))) := by
  let M := LinearMap.range (commMap (X a))
  let r := finrank ℂ M
  let b := finBasis ℂ M
  have he (i : Fin r) : ∃ Z : E, commMap (X a) Z = (b i : E) := (b i).property
  choose Z hZ using he
  have hc (i : Fin r) : Param (fun t => commMap (X t) (Z i)) :=
    hx.map (LinearMap.mulRight ℂ (Z i) - LinearMap.mulLeft ℂ (Z i))
  have hi : LinearIndependent ℂ (fun i : Fin r => commMap (X a) (Z i)) := by
    simp only [hZ]
    exact b.linearIndependent.map' M.subtype M.ker_subtype
  have hq := generic_independent (fun t (i : Fin r) => commMap (X t) (Z i)) hc (a:=a) hi
  filter_upwards [hq] with t ht
  exact rank_ge_of_family (r:=r) ht fun i => ⟨Z i, rfl⟩

theorem generic_power_rank (X : ℂ → E) (hx : Param X) (b : ℂ)
    (h : LinearIndependent ℂ (fun i : Fin (finrank ℂ V) => X b ^ i.val)) :
    ∀ᶠ t in cofinite, finrank ℂ V ≤ finrank ℂ (LinearMap.ker (commMap (X t))) := by
  have hp := generic_independent (fun t (i : Fin (finrank ℂ V)) => X t ^ i.val)
      (fun i => hx.endPow i.val) (a := b) h
  filter_upwards [hp] with t ht
  refine rank_ge_of_family ht fun i => ?_
  rw [LinearMap.mem_ker, commMap_apply, sub_eq_zero]
  exact (Commute.self_pow (X t) i.val).eq

theorem comm_kernel_bound (A : E) :
    finrank ℂ V ≤ finrank ℂ (LinearMap.ker (commMap A)) := by
  by_cases hd : 0 < finrank ℂ V
  swap
  · omega
  obtain ⟨T, hT⟩ := cyclic_powers hd
  let X (t : ℂ) := A + t • (T - A)
  have hx : Param X := .add (.const A) (.step (.const (T-A)))
  have h1 : X 1 = T := by simp [X, add_comm]
  have h0 : X 0 = A := by simp [X]
  have hk := generic_power_rank X hx 1 (by rw [h1]; exact hT)
  letI : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨t, ht, hr⟩ := (hk.and (generic_comm_rank X hx 0)).exists
  rw [h0] at hr
  have he := LinearMap.finrank_range_add_finrank_ker (commMap A)
  have he' := LinearMap.finrank_range_add_finrank_ker (commMap (X t))
  omega
end WState
