import WWeightMinima

/-! Section 4, with the ceiling and square root interpreted over
the reals and both dimensions defined by their attained minima. -/
noncomputable section
namespace WState.Weight
open CycleMatrices Filter
variable {n k q : ℕ}

theorem sites_eq_ceil (k : ℕ) (hq : 1 ≤ q) : sites k q = ⌈(k:ℝ)/q⌉₊ := by
  apply eq_of_forall_ge_iff
  intro m
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q from hq)
  rw [sites_le hq,Nat.ceil_le,div_le_iff₀ hp]
  exact_mod_cast (Iff.rfl : k ≤ m*q ↔ k ≤ m*q)

theorem weight (hn : 2 ≤ n) (hq : 1 ≤ q) (hk : 1 ≤ k) (hu : k < n*q) :
    Real.sqrt ((n:ℝ) - ⌈(smaller k q n : ℝ)/q⌉₊ + 1) ≤ d k q n ∧
    d k q n ≤ smaller k q n * w n ∧
    d k q n ≤ dPlus k q n ∧
    dPlus k q n ≤ smaller k q n * wPlus n := by
  refine ⟨?_,minimum_upper hn hk hu,complex_le_nonneg hn hk hu,
    minimum_nonneg_upper hn hk hu⟩
  have hs : sites (smaller k q n) q ≤ n :=
    (sites_le hq).mpr ((min_le_left _ _).trans hu.le)
  rw [← sites_eq_ceil _ hq,Real.sqrt_le_left (by positivity),← Nat.cast_sub hs]
  exact_mod_cast minimum_lower hn hq hk hu

/-- The binary weight alphabet gives the Dicke state. -/
theorem dicke (hn : 2 ≤ n) (hk : 1 ≤ k) (hu : k < n) :
    Real.sqrt ((n:ℝ) - (min k (n-k) : ℕ) + 1) ≤ d k 1 n ∧
    d k 1 n ≤ min k (n-k) * w n ∧
    d k 1 n ≤ dPlus k 1 n ∧
    dPlus k 1 n ≤ min k (n-k) * wPlus n := by
  have he := weight hn (show 1 ≤ 1 from le_rfl) hk (by rwa [mul_one])
  rw [← sites_eq_ceil _ le_rfl,sites_one,smaller,mul_one] at he
  exact he

theorem sites_half (hq : 1 ≤ q) (hu : k < n*q) :
    sites (smaller k q n) q ≤ (n+1)/2 := by
  apply (sites_le hq).mpr
  have hl : 2 * smaller k q n ≤ n*q := by
    unfold smaller
    omega
  have hh : n*q ≤ (2*((n+1)/2))*q :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_assoc] at hh
  omega

theorem global_lower (hn : 2 ≤ n) (hq : 1 ≤ q) (hk : 1 ≤ k) (hu : k < n*q) :
    Real.sqrt (((n:ℝ)+1)/2) ≤ d k q n := by
  have hh := sites_half hq hu
  have hl := minimum_lower hn hq hk hu
  have he : n+1 ≤ 2 * (d k q n)^2 := by omega
  rw [Real.sqrt_le_left (by positivity),div_le_iff₀ (by norm_num : (0:ℝ)<2),
    mul_comm _ (2:ℝ)]
  exact_mod_cast he

theorem eventual_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ q k : ℕ, 1 ≤ k → k < n*q →
    (dPlus k q n : ℝ) ≤ (smaller k q n : ℝ) *
      (Real.sqrt n + (n:ℝ) ^ (1/4+ε)) := by
  filter_upwards [eventually_nonnegative_matrices hε] with n h
  obtain ⟨D,_,hd,A,B,ha,hb,ht⟩ := h
  intro q k hk hu
  obtain ⟨T,hT,he⟩ := nonnegative_upper (A:=A) (B:=B) (n:=n) ht ha hb hk hu
  have hl : (dPlus k q n:ℝ) ≤ (smaller k q n:ℝ)*D := by
    exact_mod_cast dPlus_le hT he
  exact hl.trans (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))

/-- One threshold works for all legal alphabets and all legal weights. -/
theorem uniform_bounds :
    ∀ᶠ n : ℕ in atTop, ∀ q k : ℕ, 1 ≤ q → 1 ≤ k → k < n*q →
      Real.sqrt (((n:ℝ)+1)/2) ≤ d k q n ∧ d k q n ≤ dPlus k q n ∧
      (dPlus k q n : ℝ) ≤ 2*(smaller k q n : ℝ)*Real.sqrt n := by
  filter_upwards [eventually_ge_atTop 2,eventual_upper (show (0:ℝ)<1/4 by norm_num)]
    with n hn he
  intro q k hq hk hu
  refine ⟨global_lower hn hq hk hu,complex_le_nonneg hn hk hu,?_⟩
  have hh := he q k hk hu
  rw [show (1:ℝ)/4+1/4 = 1/2 by norm_num,← Real.sqrt_eq_rpow] at hh
  exact hh.trans_eq (by ring)

/-- For fixed k the two-sided constants and the threshold do not
depend on the local alphabet size q. -/
theorem uniform_fixed (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 1 ≤ q →
      Real.sqrt n / 2 ≤ d k q n ∧ d k q n ≤ dPlus k q n ∧
      (dPlus k q n : ℝ) ≤ 2*(k:ℝ)*Real.sqrt n := by
  filter_upwards [eventually_gt_atTop k,uniform_bounds] with n hn h
  intro q hq
  have hu : k < n*q := hn.trans_le (by simpa using Nat.mul_le_mul_left n hq)
  obtain ⟨hl,hm,hr⟩ := h q k hq hk hu
  refine ⟨le_trans ?_ hl,hm,hr.trans ?_⟩
  · have hs := Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
    have h2 := Real.sq_sqrt (show (0:ℝ) ≤ (n+1)/2 by positivity)
    nlinarith [Real.sqrt_nonneg (((n:ℝ)+1)/2)]
  have h₁ : (smaller k q n : ℝ) ≤ k := by
    exact_mod_cast (show smaller k q n ≤ k from min_le_left _ _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by norm_num))
    (Real.sqrt_nonneg _)

end WState.Weight
