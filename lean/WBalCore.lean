import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A balanced finite family of complex operators reduces every invariant
subspace. The proof compares the two sums of squared matrix coefficients
after orthogonal projection to the subspace. -/
noncomputable section
namespace WState.Balanced
open Module
open scoped InnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem norm_balance (D F : ι → End ℂ E)
    (adj : ∀ a x y, ⟪D a x, y⟫_ℂ = ⟪x, F a y⟫_ℂ)
    (bal : ∀ x, ∑ a, D a (F a x) = ∑ a, F a (D a x))
    (x : E) : ∑ a, ‖D a x‖ ^ 2 = ∑ a, ‖F a x‖ ^ 2 := by
  have adj' (a : ι) (u v : E) : ⟪F a u, v⟫_ℂ = ⟪u, D a v⟫_ℂ := by
    rw [← inner_conj_symm, ← adj, inner_conj_symm]
  have h := congrArg (fun y : E => ⟪x, y⟫_ℂ) (bal x).symm
  have h1 (a : ι) : ⟪x, F a (D a x)⟫_ℂ = ⟪D a x, D a x⟫_ℂ := (adj a x _).symm
  have h2 (a : ι) : ⟪x, D a (F a x)⟫_ℂ = ⟪F a x, F a x⟫_ℂ := (adj' a x _).symm
  simp only [inner_sum, h1, h2] at h
  simpa only [map_sum, ← InnerProductSpace.norm_sq_eq_re_inner] using congrArg (RCLike.re (K := ℂ)) h

variable [FiniteDimensional ℂ E]

theorem compression (M : Submodule ℂ E)
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℂ M)
    (D F : End ℂ E) (adj : ∀ x y, ⟪D x, y⟫_ℂ = ⟪x, F y⟫_ℂ)
    (stable : ∀ x ∈ M, D x ∈ M) :
    ∑ i, ‖M.orthogonalProjectionOnto (F (b i))‖ ^ 2 = ∑ j, ‖D (b j)‖ ^ 2 := by
  calc
    _ = ∑ i, ∑ j, ‖⟪b j, M.orthogonalProjectionOnto (F (b i))⟫_ℂ‖ ^ 2 := by
      simp only [b.sum_sq_norm_inner_right]
    _ = ∑ j, ∑ i, ‖⟪b i, (⟨D (b j), stable _ (b j).property⟩ : M)⟫_ℂ‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [M.inner_orthogonalProjectionOnto_eq_of_mem_left, ← adj, norm_inner_symm, M.coe_inner]
    _ = _ := by
      simp only [b.sum_sq_norm_inner_right]
      rfl

theorem adjoint_stable (D F : ι → End ℂ E)
    (adj : ∀ a x y, ⟪D a x, y⟫_ℂ = ⟪x, F a y⟫_ℂ)
    (bal : ∀ x, ∑ a, D a (F a x) = ∑ a, F a (D a x))
    (M : Submodule ℂ E) (stable : ∀ a x, x ∈ M → D a x ∈ M) :
    ∀ a x, x ∈ M → F a x ∈ M := by
  let b := stdOrthonormalBasis ℂ M
  let z (a : ι) (i : Fin (finrank ℂ M)) := F a (b i)
  have hsq (y : E) : ‖y‖ ^ 2 =
      ‖y - (M.orthogonalProjectionOnto y : E)‖ ^ 2 + ‖M.orthogonalProjectionOnto y‖ ^ 2 := by
    change ‖y‖ ^ 2 = ‖y - M.starProjection y‖ ^ 2 + ‖M.starProjection y‖ ^ 2
    rw [← Submodule.starProjection_orthogonal_val, add_comm]
    exact M.norm_sq_eq_add_norm_sq_starProjection y
  have hsum : ∑ a, ∑ i, ‖M.orthogonalProjectionOnto (z a i)‖ ^ 2 =
      ∑ a, ∑ i, ‖z a i‖ ^ 2 := by
    calc
      _ = ∑ a, ∑ i, ‖D a (b i)‖ ^ 2 :=
        Finset.sum_congr rfl fun a _ => compression M b _ _ (adj a) (stable a)
      _ = _ := by
        rw [Finset.sum_comm, Finset.sum_comm (f := fun a i => ‖z a i‖ ^ 2)]
        exact Finset.sum_congr rfl fun i _ => norm_balance D F adj bal (b i)
  have hle (a : ι) (i : Fin (finrank ℂ M)) :
      ‖M.orthogonalProjectionOnto (z a i)‖ ^ 2 ≤ ‖z a i‖ ^ 2 := by
    rw [hsq (z a i)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hmem (a : ι) (i : Fin (finrank ℂ M)) : z a i ∈ M := by
    have ha := (Finset.sum_eq_sum_iff_of_le
      (fun a _ => Finset.sum_le_sum (fun i _ => hle a i))).mp hsum a (Finset.mem_univ _)
    have hi := (Finset.sum_eq_sum_iff_of_le (fun i _ => hle a i)).mp ha i (Finset.mem_univ _)
    have hz := hsq (z a i)
    rw [← hi] at hz
    have hzero : ‖z a i - (M.orthogonalProjectionOnto (z a i) : E)‖ ^ 2 = 0 :=
      add_right_cancel (hz.symm.trans (zero_add _).symm)
    exact Submodule.starProjection_eq_self_iff.mp
      (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))).symm
  intro a x hx
  let u : M := ⟨x, hx⟩
  change F a (u : E) ∈ M
  rw [← b.sum_repr' u, Submodule.coe_sum, map_sum]
  apply M.sum_mem
  intro i _
  rw [Submodule.coe_smul, map_smul]
  exact M.smul_mem _ (hmem a i)

theorem split (D F : ι → End ℂ E)
    (adj : ∀ a x y, ⟪D a x, y⟫_ℂ = ⟪x, F a y⟫_ℂ)
    (bal : ∀ x, ∑ a, D a (F a x) = ∑ a, F a (D a x))
    (M N : Submodule ℂ E) (hn : N ≤ M) (hm : ∀ a x, x ∈ M → D a x ∈ N)
    {x : E} (hx : x ∈ M) :
    ∃ u ∈ N, ∃ v ∈ M, (∀ a, D a v = 0) ∧ u + v = x := by
  let u : E := N.orthogonalProjectionOnto x
  let v := x - u
  have hu : u ∈ N := (N.orthogonalProjectionOnto x).property
  have hv : v ∈ M := M.sub_mem hx (hn hu)
  have ho : v ∈ Nᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hf (a : ι) : F a v = 0 := by
    have hf' := adjoint_stable D F adj bal M (fun a y hy => hn (hm a y hy)) a v hv
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [← adj]
    exact ho _ (hm a _ hf')
  refine ⟨u, hu, v, hv, ?_, add_sub_cancel ..⟩
  intro a
  have h := norm_balance D F adj bal v
  simp only [hf, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero] at h
  have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖D i v‖)).mp h
    a (Finset.mem_univ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ha)

end WState.Balanced
