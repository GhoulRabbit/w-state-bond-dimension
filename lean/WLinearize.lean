import WOrbit
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Order.Filter.Cofinite

/-!
# Linearization of a pencil of conjugations

The difference quotients are controlled algebraically. A vector outside a
fixed subspace can lie in its image under `1 + t • R` at only finitely many
parameters. A projection killing that vector converts every nonzero such
parameter into the reciprocal of an eigenvalue of a single operator.
-/

noncomputable section
namespace WState
open Module Filter

namespace Linearization

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The value at zero belongs to the fixed subspace, without a topology on V. -/
theorem specialize (H : Submodule ℂ V) (R : End ℂ V) (x : V)
    (h : ∀ᶠ t : ℂ in cofinite, ∃ z ∈ H, z + t • R z = x) : x ∈ H := by
  by_contra hx
  obtain ⟨φ, hp, hk⟩ := H.exists_dual_map_eq_bot_of_notMem hx inferInstance
  let π : End ℂ V := LinearMap.id - φ.smulRight ((φ x)⁻¹ • x)
  have hπ : π x = 0 := by
    change x - φ x • (φ x)⁻¹ • x = 0
    rw [smul_inv_smul₀ hp, sub_self]
  have hid (z : V) (hz : z ∈ H) : π z = z := by
    have hm : φ z ∈ H.map φ := ⟨z, hz, rfl⟩
    rw [hk, Submodule.mem_bot] at hm
    change z - φ z • (φ x)⁻¹ • x = z
    rw [hm, zero_smul, sub_zero]
  let T : End ℂ V := -(π.comp R)
  let : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  have hev := (T.finite_spectrum.image (fun v : ℂ => v⁻¹)).eventually_cofinite_notMem
  obtain ⟨t, ⟨z, hz, hz'⟩, ht, hne⟩ := (h.and (hev.and (eventually_cofinite_ne 0))).exists
  have hn : z ≠ 0 := by
    intro he
    rw [he, map_zero, smul_zero, add_zero] at hz'
    exact hx (hz' ▸ H.zero_mem)
  have he : T z = t⁻¹ • z := by
    have heq := congrArg π hz'
    rw [map_add, map_smul, hid z hz, hπ, add_comm] at heq
    change -(π (R z)) = t⁻¹ • z
    rw [eq_inv_smul_iff₀ hne, smul_neg, neg_eq_iff_add_eq_zero]
    exact heq
  have hs : t⁻¹ ∈ spectrum ℂ T := End.hasEigenvalue_iff_mem_spectrum.mp
    (End.hasEigenvalue_of_hasEigenvector (x := z) ⟨End.mem_eigenspace_iff.mpr he, hn⟩)
  exact ht ⟨t⁻¹, hs, inv_inv t⟩

variable {A B C : End ℂ V} {M : Submodule ℂ (End ℂ V)} {f : End ℂ V →ₗ[ℂ] ℂ}

omit [FiniteDimensional ℂ V] in
theorem forward (hAC : A * C = 1)
    (h0 : ∀ Y ∈ M, ∃ Z ∈ M, Z * A = A * Y ∧ f Z = f Y)
    (Y : End ℂ V) (hY : Y ∈ M) : A * Y * C ∈ M ∧ f (A * Y * C) = f Y := by
  obtain ⟨Z, hZ, he, hf⟩ := h0 Y hY
  rw [← he, mul_assoc, hAC, mul_one]
  exact ⟨hZ, hf⟩

theorem preimage (hAC : A * C = 1) (hCA : C * A = 1)
    (h0 : ∀ Y ∈ M, ∃ Z ∈ M, Z * A = A * Y ∧ f Z = f Y)
    (Y : End ℂ V) (hY : Y ∈ M) : ∃ X ∈ M, A * X * C = Y := by
  let T := (LinearMap.mulRight ℂ C).comp (LinearMap.mulLeft ℂ A)
  have hT : ∀ X ∈ M, T X ∈ M := fun X hx => (forward hAC h0 X hx).1
  have hU : IsUnit A := ⟨⟨A,C,hAC,hCA⟩,rfl⟩
  have hV : IsUnit C := ⟨⟨C,A,hCA,hAC⟩,rfl⟩
  have hinj : Function.Injective (T.restrict hT) := by
    intro x y hxy
    have he : A * x.val * C = A * y.val * C := congrArg Subtype.val hxy
    exact Subtype.ext (hU.mul_left_cancel (hV.mul_right_cancel he))
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hinj ⟨Y,hY⟩
  exact ⟨x.val, x.property, congrArg Subtype.val hx⟩

omit [FiniteDimensional ℂ V] in
theorem difference {N Y Z : End ℂ V} {t : ℂ} (ht : t ≠ 0)
    (h : Z * (1 + t • N) = (1 + t • N) * Y) :
    t⁻¹ • (Z - Y) + t • ((t⁻¹ • (Z - Y)) * N) = N * Y - Y * N := by
  calc
    _ = (t⁻¹ • (Z - Y)) * (1 + t • N) := by rw [mul_add, mul_one, mul_smul_comm]
    _ = t⁻¹ • ((1 + t • N) * Y - Y * (1 + t • N)) := by rw [smul_mul_assoc, sub_mul, h]
    _ = _ := by
      rw [add_mul, mul_add, one_mul, mul_one, add_sub_add_left_eq_sub,
        smul_mul_assoc, mul_smul_comm, ← smul_sub, inv_smul_smul₀ ht]

theorem seed (hAC : A * C = 1) (hCA : C * A = 1)
    (h0 : ∀ Y ∈ M, ∃ Z ∈ M, Z * A = A * Y ∧ f Z = f Y)
    (ht : ∀ᶠ t : ℂ in cofinite, ∀ Y ∈ M, ∃ Z ∈ M,
      Z * (A + t • B) = (A + t • B) * Y ∧ f Z = f Y)
    (Y : End ℂ V) (hY : Y ∈ M) :
    B * C * Y - Y * (B * C) ∈ M ⊓ LinearMap.ker f := by
  obtain ⟨X, hx, rfl⟩ := preimage hAC hCA h0 Y hY
  refine specialize _ (LinearMap.mulRight ℂ (B * C)) _ ?_
  filter_upwards [ht, eventually_cofinite_ne 0] with t h he
  obtain ⟨Z, hz, heq, hf⟩ := h X hx
  have hunit : (A + t • B) * C = 1 + t • (B * C) := by
    rw [add_mul, hAC, smul_mul_assoc]
  have hr : Z * (1 + t • (B * C)) = (1 + t • (B * C)) * (A * X * C) := by
    rw [← hunit, ← mul_assoc, heq]
    simp only [mul_assoc, ← mul_assoc C A, hCA, one_mul]
  refine ⟨t⁻¹ • (Z - A * X * C), ⟨M.smul_mem _ (M.sub_mem hz hY), ?_⟩, difference he hr⟩
  change f (t⁻¹ • (Z - A * X * C)) = 0
  rw [map_smul, map_sub, hf, (forward hAC h0 X hx).2, sub_self, smul_zero]

omit [FiniteDimensional ℂ V] in
theorem conj_product (hCA : C * A = 1) (X Y : End ℂ V) :
    A * X * C * (A * Y * C) = A * (X * Y) * C := by
  rw [← mul_assoc (A * X * C) (A * Y), ← mul_assoc (A * X * C) A,
    mul_assoc (A * X) C A, hCA, mul_one, mul_assoc A X Y]

end Linearization

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Linearization for all forward translates, with the inverse supplied explicitly. -/
theorem linearize {A B C : End ℂ V} (hAC : A * C = 1) (hCA : C * A = 1)
    (M : Submodule ℂ (End ℂ V)) (f : End ℂ V →ₗ[ℂ] ℂ)
    (h0 : ∀ Y ∈ M, ∃ Z ∈ M, Z * A = A * Y ∧ f Z = f Y)
    (ht : ∀ᶠ t : ℂ in cofinite, ∀ Y ∈ M, ∃ Z ∈ M,
      Z * (A + t • B) = (A + t • B) * Y ∧ f Z = f Y)
    (i : ℕ) (Y : End ℂ V) (hY : Y ∈ M) :
    let P := A^i * B * C * C^i
    P * Y - Y * P ∈ M ∧ f (P * Y - Y * P) = 0 := by
  induction i generalizing Y with
  | zero =>
    simp only [pow_zero, one_mul, mul_one]
    exact Linearization.seed hAC hCA h0 ht Y hY
  | succ i ih =>
    obtain ⟨X, hx, rfl⟩ := Linearization.preimage hAC hCA h0 Y hY
    let P := A^i * B * C * C^i
    have hp : A^(i+1) * B * C * C^(i+1) = A * P * C := by
      rw [pow_succ' A, pow_succ C]
      simp only [P, mul_assoc]
    have hi := ih X hx
    have hz := Linearization.forward hAC h0 _ hi.1
    dsimp only
    rw [hp, Linearization.conj_product hCA, Linearization.conj_product hCA,
      ← sub_mul, ← mul_sub]
    exact ⟨hz.1, hz.2.trans hi.2⟩

/-- Orbit notation used for the right-normalized word spaces. -/
theorem linearize_orbit {A B : End ℂ V} (ha : IsUnit A)
    (M : Submodule ℂ (End ℂ V)) (f : End ℂ V →ₗ[ℂ] ℂ)
    (h0 : ∀ Y ∈ M, ∃ Z ∈ M, Z * A = A * Y ∧ f Z = f Y)
    (ht : ∀ᶠ t : ℂ in cofinite, ∀ Y ∈ M, ∃ Z ∈ M,
      Z * (A + t • B) = (A + t • B) * Y ∧ f Z = f Y)
    (i : ℕ) (Y : End ℂ V) (hY : Y ∈ M) :
    orbitMark A B ha i * Y - Y * orbitMark A B ha i ∈ M ∧
      f (orbitMark A B ha i * Y - Y * orbitMark A B ha i) = 0 :=
  linearize (mul_vacuumInv A ha) (vacuumInv_mul A ha) M f h0 ht i Y hY

end WState
