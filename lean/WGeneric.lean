import WCentral

/-! A single member of a matrix pencil witnesses all strict inclusions. -/
noncomputable section
namespace WState
open Module Filter
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
local notation "E" => Module.End ℂ V

theorem generic_unit {X : ℂ → E} (hx : Param X) {a : ℂ} (ha : IsUnit (X a)) :
    ∀ᶠ t in cofinite, IsUnit (X t) := by
  let b := finBasis ℂ V
  have hi := b.linearIndependent.map' (X a) ((LinearMap.isUnit_iff_ker_eq_bot _).mp ha)
  have hp := generic_independent (fun t => (X t) ∘ b)
    (fun i => hx.map (LinearMap.applyₗ (b i))) (a := a) hi
  filter_upwards [hp] with t ht
  apply (LinearMap.isUnit_iff_range_eq_top _).mpr
  apply Submodule.eq_top_of_finrank_eq
  exact Nat.le_antisymm (Submodule.finrank_le _) (rank_ge_of_family ht fun i => ⟨b i, rfl⟩)

def escapes (X : E) (M : Submodule ℂ E) : Prop :=
  ∃ Y ∈ M, ∀ Z ∈ M, Z * X ≠ X * Y

theorem generic_escape {X : ℂ → E} (hx : Param X) {a : ℂ} (ha : IsUnit (X a))
    {M : Submodule ℂ E} (he : escapes (X a) M) :
    ∀ᶠ t in cofinite, escapes (X t) M := by
  obtain ⟨Y, hY, hn⟩ := he
  let d := finrank ℂ M
  let b := finBasis ℂ M
  let F (t : ℂ) : M →ₗ[ℂ] E := (LinearMap.mulRight ℂ (X t)).comp M.subtype
  let u (t : ℂ) : Fin (d+1) → E := Fin.cons (X t * Y) (F t ∘ b)
  have hu (i : Fin (d+1)) : Param (fun t => u t i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [u, Fin.cons_zero]
      exact hx.endMul (.const Y)
    · simp only [u, Fin.cons_succ, Function.comp_apply]
      exact (Param.const (b j : E)).endMul hx
  have hs (t : ℂ) : Submodule.span ℂ (Set.range (F t ∘ b)) = LinearMap.range (F t) := by
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]
  have hinj : Function.Injective (F a) := by
    intro v w hvw
    exact Subtype.ext (ha.mul_left_inj.mp hvw)
  have hi : LinearIndependent ℂ (u a) := by
    refine linearIndependent_fin_cons.mpr ⟨b.linearIndependent.map' (F a)
        (LinearMap.ker_eq_bot.mpr hinj), ?_⟩
    rw [hs]
    rintro ⟨Z,hZ⟩
    exact hn Z Z.property hZ
  have hp := generic_independent u hu (a:=a) hi
  filter_upwards [hp] with t ht
  have hc : X t * Y ∉ Submodule.span ℂ (Set.range (F t ∘ b)) :=
    (linearIndependent_fin_cons.mp ht).2
  rw [hs] at hc
  exact ⟨Y,hY,fun Z hZ h => hc ⟨⟨Z,hZ⟩,h⟩⟩

theorem pencil_bound {X : ℂ → E} (hx : Param X) (hu : IsUnit (X 0))
    {n : ℕ} (W : ℕ → Submodule ℂ E) (hn : 1 ≤ n)
    (hr : ∀ t j, ∀ Z ∈ W j, Z * X t ∈ W (j+1))
    (hl : ∀ t j, ∀ Z ∈ W j, X t * Z ∈ W (j+1))
    (hw : ∀ j, 1 ≤ j → j < n → ∃ t, IsUnit (X t) ∧ escapes (X t) (W j)) :
    n ≤ finrank ℂ V * (finrank ℂ V - 1) + 1 := by
  letI : Infinite ℂ := Infinite.of_injective (fun k : ℕ => (k : ℂ)) Nat.cast_injective
  have hev : ∀ᶠ t in cofinite, ∀ i : Fin n, 1 ≤ i.val → escapes (X t) (W i.val) := by
    refine eventually_all.mpr ?_
    intro i
    by_cases hi : 1 ≤ i.val
    · obtain ⟨t, ht, hte⟩ := hw i.val hi i.isLt
      exact (generic_escape hx ht hte).mono fun _ hh _ => hh
    exact Eventually.of_forall fun _ h => (hi h).elim
  obtain ⟨t, ht, he⟩ := ((generic_unit hx hu).and hev).exists
  have h := comm_length_bound W ht hn (hr t) (hl t)
    (fun i hi hj => he ⟨i,hj⟩ hi)
  have hk := comm_kernel_bound (X t)
  rw [Nat.mul_sub, Nat.mul_one]
  omega
end WState
