import WOptCost
import WSharp

/-! Only the dense-range necessity direction is an input. The sharp length
obstruction and the all-length upper bound put the minimizing dimension
inside that range for every sufficiently large length. -/
open Filter Topology
noncomputable section
namespace WState.Bounds

/-- Interface for the graph-theoretic necessity argument. -/
def CoinNecessary : Prop :=
  ∀ {n D : ℕ}, 200 ≤ D → 100 * n ≥ 99 * D ^ 2 → AdmitsNonnegative n D → Coin n D

private theorem optSharp : SharpBound := by
  intro n D _ h
  obtain ⟨A,B,H⟩ := h
  simpa using H.represents.sharp

theorem eventually_dense_minimum :
    ∀ᶠ n : ℕ in atTop, 200 ≤ dPlus n ∧ 100 * n ≥ 99 * (dPlus n) ^ 2 := by
  have hlim := (limits optSharp).2
  have hu := hlim.eventually (gt_mem_nhds (show (1 : ℝ) < 201 / 200 by norm_num))
  filter_upwards [eventually_ge_atTop 40000, hu] with n hn h
  constructor
  · have h2 : 2 ≤ n := by omega
    have hlen := optSharp h2 (complex_of_nonnegative (dPlus_witness h2))
    by_contra hl
    have ha : dPlus n ≤ 199 := by omega
    have hb := Nat.mul_le_mul ha ((Nat.sub_le (dPlus n) 1).trans ha)
    omega
  · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    change (dPlus n : ℝ) / Real.sqrt n < 201 / 200 at h
    have hs := (div_lt_iff₀ (Real.sqrt_pos_of_pos hpos)).mp h
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (dPlus n)) hs.le 2
    rw [mul_pow, Real.sq_sqrt hpos.le] at hsq
    have he : 100 * (n : ℝ) ≥ 99 * (dPlus n : ℝ) ^ 2 := by linarith
    exact_mod_cast he

theorem CoinNecessary.dense_iff (h : CoinNecessary) {n D : ℕ}
    (hD : 200 ≤ D) (hd : 100 * n ≥ 99 * D ^ 2) :
    AdmitsNonnegative n D ↔ Coin n D :=
  ⟨h hD hd, Coin.nonnegative⟩

theorem CoinNecessary.eventually_minimum (h : CoinNecessary) :
    ∀ᶠ n : ℕ in atTop, Coin n (dPlus n) := by
  filter_upwards [eventually_ge_atTop 2, eventually_dense_minimum] with n hn hd
  exact h hd.1 hd.2 (dPlus_witness hn)

/-- Once the minimum lies in the dense range, the criterion is exact in
*every* dimension at the same length, by monotonicity of the witnesses. -/
theorem CoinNecessary.eventually_iff (h : CoinNecessary) :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, AdmitsNonnegative n D ↔ Coin n D := by
  filter_upwards [h.eventually_minimum] with n hc
  intro D
  exact ⟨fun ha => hc.mono (dPlus_le ha), Coin.nonnegative⟩

theorem CoinNecessary.eventually_least (h : CoinNecessary) :
    ∀ᶠ n : ℕ in atTop,
      IsLeast {m : ℕ | ∃ p : ℕ, 2 ≤ p ∧ n.Coprime p ∧
        m = max p (n - p * ((n - 1) / (p + 1)))} (dPlus n) := by
  filter_upwards [eventually_ge_atTop 1, h.eventually_minimum] with n hn hc
  exact hc.least hn

/-- Exact minimum and an attaining period, with integer division. -/
theorem CoinNecessary.formula (h : CoinNecessary) :
    ∀ᶠ n : ℕ in atTop,
      dPlus n = sInf {m : ℕ | ∃ p : ℕ, 2 ≤ p ∧ n.Coprime p ∧
        m = max p (n - p * ((n - 1) / (p + 1)))} ∧
      ∃ p : ℕ, 2 ≤ p ∧ n.Coprime p ∧
        dPlus n = max p (n - p * ((n - 1) / (p + 1))) := by
  filter_upwards [h.eventually_least] with n hl
  exact ⟨hl.csInf_eq.symm, hl.1⟩


/-- A minimizing period can be found by a finite search up to n. -/
theorem CoinNecessary.finite_search (h : CoinNecessary) :
    ∀ᶠ n : ℕ in atTop,
      IsLeast {m : ℕ | ∃ p : ℕ, 2 ≤ p ∧ p ≤ n ∧ n.Coprime p ∧
        m = max p (n - p * ((n - 1) / (p + 1)))} (dPlus n) := by
  filter_upwards [eventually_ge_atTop 2, h.eventually_least] with n hn hl
  obtain ⟨p,hp,hc,he⟩ := hl.1
  have hpD : p ≤ dPlus n := he.symm ▸ le_max_left _ _
  refine ⟨⟨p, hp, hpD.trans (dPlus_le (at_own_dimension hn)), hc, he⟩, ?_⟩
  rintro m ⟨r,hr,_,hcr,hm⟩
  exact hl.2 ⟨r,hr,hcr,hm⟩

/-- Every minimizing nonnegative dimension in the eventual range admits
a zero-one realization, over any semiring. -/
theorem CoinNecessary.eventually_binary_minimum (h : CoinNecessary) (R : Type*) [Semiring R] :
    ∀ᶠ n : ℕ in atTop, ∃ A B : CycleMatrices.Mat (dPlus n) R,
      CycleMatrices.binary A ∧ CycleMatrices.binary B ∧ CycleMatrices.exactTrace A B n := by
  filter_upwards [h.eventually_minimum] with n hc
  exact hc.binary_matrices R

end WState.Bounds
