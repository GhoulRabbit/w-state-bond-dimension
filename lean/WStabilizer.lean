import WRange

/-! Restrict an endomorphism to a subspace and project its output
to the quotient. The kernel is precisely the stabilizer, and
surjectivity gives its exact codimension. -/
noncomputable section
namespace WState
open Module
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def offBlock (U : Submodule ℂ V) : End ℂ V →ₗ[ℂ] (U →ₗ[ℂ] V ⧸ U) where
  toFun X := U.mkQ.comp (X.comp U.subtype)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def stab (U : Submodule ℂ V) := LinearMap.ker (offBlock U)

theorem stab_iff {U : Submodule ℂ V} {X : End ℂ V} :
    X ∈ stab U ↔ ∀ x ∈ U, X x ∈ U := by
  constructor
  · intro h x hx
    have he : offBlock U X = 0 := h
    have h0 := DFunLike.congr_fun he (⟨x,hx⟩ : U)
    exact (Submodule.Quotient.mk_eq_zero U).mp h0
  intro h
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro x
  exact (Submodule.Quotient.mk_eq_zero U).mpr (h x x.property)

theorem stab_mul {U : Submodule ℂ V} {X Y : End ℂ V} (hx : X ∈ stab U) (hy : Y ∈ stab U) :
    X * Y ∈ stab U :=
  stab_iff.mpr fun x h => stab_iff.mp hx _ (stab_iff.mp hy x h)

theorem offBlock_surjective (U : Submodule ℂ V) : Function.Surjective (offBlock U) := by
  obtain ⟨g,hg⟩ := U.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr U.mkQ_surjective)
  intro Z
  obtain ⟨X,hX⟩ := (g.comp Z).exists_extend
  refine ⟨X,?_⟩
  change U.mkQ.comp (X.comp U.subtype) = Z
  rw [hX,← LinearMap.comp_assoc,hg,LinearMap.id_comp]

variable [FiniteDimensional ℂ V]

theorem stab_codimension (U : Submodule ℂ V) :
    finrank ℂ U * finrank ℂ (V ⧸ U) + finrank ℂ (stab U) = finrank ℂ V * finrank ℂ V := by
  have hh := LinearMap.finrank_range_add_finrank_ker (offBlock U)
  rw [LinearMap.range_eq_top.mpr (offBlock_surjective U),finrank_top,
    Module.finrank_linearMap,Module.finrank_linearMap] at hh
  exact hh

theorem stab_bound {U : Submodule ℂ V} (hu : U ≠ ⊥) (ht : U ≠ ⊤) :
    finrank ℂ (stab U) ≤ finrank ℂ V * (finrank ℂ V - 1) + 1 := by
  have h := stab_codimension U
  have hd := U.finrank_quotient_add_finrank
  have hp : finrank ℂ U ≠ 0 := mt Submodule.finrank_eq_zero.mp hu
  have hq := Submodule.finrank_lt ht
  generalize finrank ℂ V = d at *
  generalize finrank ℂ U = u at *
  generalize finrank ℂ (V ⧸ U) = q at *
  have he : d*d = d*(d-1)+d := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  cases u with
  | zero => omega
  | succ u =>
    cases q with
    | zero => omega
    | succ q =>
      rw [Nat.succ_mul, Nat.mul_succ] at h
      omega

end WState
