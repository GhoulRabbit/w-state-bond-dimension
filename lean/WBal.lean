import WBalMatrix

/-! Decomposition on a stable matrix subspace. The common centralizer
is retained explicitly, so the result also applies to reducible families. -/
noncomputable section
namespace WState
open _root_.WState.Balanced
open scoped Matrix

variable {d : ℕ} {ι : Type*}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

def balancedCentralizer (Q : ι → Mat) : Submodule ℂ Mat :=
  ⨅ a, LinearMap.ker (deriv (Q a))

@[simp] theorem mem_balancedCentralizer (Q : ι → Mat) (Y : Mat) :
    Y ∈ balancedCentralizer Q ↔ ∀ a, Q a * Y = Y * Q a := by
  simp only [balancedCentralizer, Submodule.mem_iInf, LinearMap.mem_ker,
    deriv_apply, sub_eq_zero]

variable [Fintype ι]

theorem balanced_decomposition (Q : ι → Mat) (M : Submodule ℂ Mat)
    (hb : ∑ a, (Q a * (Q a)ᴴ - (Q a)ᴴ * Q a) = 0)
    (hs : ∀ a Y, Y ∈ M → Q a * Y - Y * Q a ∈ M) :
    M = Submodule.span ℂ {Z | ∃ a Y, Y ∈ M ∧ Q a * Y - Y * Q a = Z} ⊔
      (M ⊓ balancedCentralizer Q) := by
  let N := Submodule.span ℂ {Z | ∃ a Y, Y ∈ M ∧ Q a * Y - Y * Q a = Z}
  have hn : N ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, Y, hY, rfl⟩
    exact hs a Y hY
  apply le_antisymm _ (sup_le hn inf_le_left)
  let e := flatten d
  have had (a : ι) (x) (hx : x ∈ M.map e.toLinearMap) :
      hsDeriv (Q a) x ∈ N.map e.toLinearMap := by
    obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.mp hx
    refine Submodule.mem_map.mpr ⟨deriv (Q a) Y, ?_, (hsDeriv_apply (Q a) Y).symm⟩
    exact Submodule.subset_span ⟨a, Y, hY, rfl⟩
  intro Y hY
  have hy' : e Y ∈ M.map e.toLinearMap := Submodule.mem_map.mpr ⟨Y, hY, rfl⟩
  obtain ⟨u, hu, v, hv, hfix, he⟩ :=
    Balanced.split (fun a => hsDeriv (Q a)) (fun a => hsDeriv (Q a)ᴴ)
      (fun a => hsDeriv_adj (Q a)) (hsDeriv_balance Q hb)
      (M.map e.toLinearMap) (N.map e.toLinearMap) (Submodule.map_mono hn) had hy'
  obtain ⟨U, hU, rfl⟩ := Submodule.mem_map.mp hu
  obtain ⟨V, hV, rfl⟩ := Submodule.mem_map.mp hv
  refine Submodule.mem_sup.mpr ⟨U, hU, V, ⟨hV, ?_⟩, ?_⟩
  · apply (mem_balancedCentralizer Q V).mpr
    intro a
    apply sub_eq_zero.mp
    apply e.injective
    rw [map_zero]
    exact (hsDeriv_apply (Q a) V).symm.trans (hfix a)
  · apply e.injective
    rw [map_add]
    exact he

theorem balanced_functional_zero (Q : ι → Mat) (M : Submodule ℂ Mat)
    (hb : ∑ a, (Q a * (Q a)ᴴ - (Q a)ᴴ * Q a) = 0)
    (hs : ∀ a Y, Y ∈ M → Q a * Y - Y * Q a ∈ M)
    (f : Mat →ₗ[ℂ] ℂ)
    (hf : ∀ a Y, Y ∈ M → f (Q a * Y - Y * Q a) = 0)
    (hk : ∀ Y ∈ M, (∀ a, Q a * Y = Y * Q a) → f Y = 0) :
    ∀ Y ∈ M, f Y = 0 := by
  suffices M ≤ LinearMap.ker f from fun _ hY => this hY
  rw [balanced_decomposition Q M hb hs]
  refine sup_le (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨a, Y, hY, rfl⟩
    exact hf a Y hY
  · intro Y hY
    exact hk Y hY.1 ((mem_balancedCentralizer Q Y).mp hY.2)

theorem balanced_restriction_zero (Q : ι → Mat) (M : Submodule ℂ Mat)
    (hb : ∑ a, (Q a * (Q a)ᴴ - (Q a)ᴴ * Q a) = 0)
    (hs : ∀ a Y, Y ∈ M → Q a * Y - Y * Q a ∈ M)
    (f : M →ₗ[ℂ] ℂ)
    (hf : ∀ a Y (hY : Y ∈ M), f ⟨Q a * Y - Y * Q a, hs a Y hY⟩ = 0)
    (hk : ∀ Y : M, (∀ a, Q a * Y.val = Y.val * Q a) → f Y = 0) :
    f = 0 := by
  have hle : M ≤ (LinearMap.ker f).map M.subtype := by
    conv_lhs => rw [balanced_decomposition Q M hb hs]
    refine sup_le (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨a, Y, hY, rfl⟩
      exact Submodule.mem_map.mpr ⟨⟨_, hs a Y hY⟩, hf a Y hY, rfl⟩
    · intro Y hY
      exact Submodule.mem_map.mpr
        ⟨⟨Y, hY.1⟩, hk _ ((mem_balancedCentralizer Q Y).mp hY.2), rfl⟩
  apply LinearMap.ext
  intro Y
  obtain ⟨Z, hZ, he⟩ := Submodule.mem_map.mp (hle Y.property)
  have hz : Z = Y := Subtype.ext he
  exact hz ▸ LinearMap.mem_ker.mp hZ

end WState
