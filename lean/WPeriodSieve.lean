import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open Filter Finset
noncomputable section
namespace WState.Period

/-! A uniform bound for gaps between integers relatively prime to a given modulus.
We sieve an interval directly, allowing both end points to move under division. -/

private def sift (S : Finset ℕ) (x y : ℕ) : Finset ℕ :=
  (Ioc x y).filter fun n => ∀ q ∈ S, ¬ q ∣ n

private theorem sift_insert (S : Finset ℕ) {p : ℕ} (hp : p.Prime) (hps : p ∉ S)
    (hS : ∀ q ∈ S, Nat.Prime q) (x y : ℕ) :
    (sift S (x / p) (y / p)).card + (sift (insert p S) x y).card =
      (sift S x y).card := by
  have he : ((sift S x y).filter fun n => ¬ p ∣ n) = sift (insert p S) x y := by
    ext n
    simp only [sift, mem_filter, forall_mem_insert]
    exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
  have hm : (sift S (x / p) (y / p)).card =
      ((sift S x y).filter fun n => p ∣ n).card := by
    refine card_bij (fun n _ => n * p) ?_ ?_ ?_
    · intro n hn
      simp only [sift, mem_filter, mem_Ioc] at hn ⊢
      refine ⟨⟨⟨(Nat.div_lt_iff_lt_mul hp.pos).mp hn.1.1,
        (Nat.le_div_iff_mul_le hp.pos).mp hn.1.2⟩, ?_⟩, Nat.dvd_mul_left p n⟩
      intro q hq hd
      rcases (hS q hq).dvd_mul.mp hd with hqn | hqp
      · exact hn.2 q hq hqn
      rcases (Nat.dvd_prime hp).mp hqp with hq1 | hqp'
      · exact (hS q hq).ne_one hq1
      · exact hps (hqp' ▸ hq)
    · intro a _ b _ hab
      exact Nat.mul_right_cancel hp.pos hab
    · intro n hn
      simp only [sift, mem_filter, mem_Ioc] at hn
      rcases hn with ⟨⟨⟨hl, hu⟩, hs⟩, hd⟩
      refine ⟨n / p, ?_, Nat.div_mul_cancel hd⟩
      simp only [sift, mem_filter, mem_Ioc]
      refine ⟨⟨(Nat.div_lt_iff_lt_mul hp.pos).mpr ?_, Nat.div_le_div_right hu⟩, ?_⟩
      · rwa [Nat.div_mul_cancel hd]
      · intro q hq hqn
        apply hs q hq
        rw [← Nat.div_mul_cancel hd]
        exact dvd_mul_of_dvd_left hqn _
  rw [hm, ← he]
  exact filter_card_add_filter_neg_card_eq_card (fun n => p ∣ n)

private theorem div_error (m p : ℕ) (hp : 0 < p) :
    (↑(m / p) : ℝ) ≤ m / (p : ℝ) ∧ m / (p : ℝ) ≤ ↑(m / p) + 1 := by
  have h : (0 : ℝ) < p := by exact_mod_cast hp
  constructor
  · apply (le_div_iff₀ h).mpr
    exact_mod_cast Nat.div_mul_le_self m p
  · apply (div_le_iff₀ h).mpr
    rw [add_mul, one_mul]
    exact_mod_cast (Nat.lt_div_mul_add (a := m) hp).le

private theorem sift_bound (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ 1 ≤ ρ * 2 ^ S.card ∧
    ∀ x y : ℕ, x ≤ y →
      |((sift S x y).card : ℝ) - ρ * ((y : ℝ) - x)| ≤ 2 ^ S.card - 1 := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, by norm_num, by norm_num, by norm_num, ?_⟩
    intro x y hxy
    simp [sift, Nat.card_Ioc, Nat.cast_sub hxy]
  | @insert p S hps ih =>
    obtain ⟨hp,hS'⟩ := (forall_mem_insert p S Nat.Prime).mp hS
    obtain ⟨ρ, hρ, hρ1, hρ2, he⟩ := ih hS'
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hlo : ρ / p ≤ ρ / 2 := by
      exact div_le_div_of_nonneg_left hρ (by norm_num) hp2
    have hhi : (0 : ℝ) ≤ ρ / p := div_nonneg hρ hp0.le
    rw [card_insert_of_not_mem hps, pow_succ]
    refine ⟨ρ - ρ / p, by linarith, by linarith, ?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_right hlo (show (0 : ℝ) ≤ 2 ^ S.card by positivity)]
    intro x y hxy
    obtain ⟨hx,hx'⟩ := div_error x p hp.pos
    obtain ⟨hy,hy'⟩ := div_error y p hp.pos
    obtain ⟨h1,h2⟩ := abs_le.mp (he x y hxy)
    obtain ⟨h3,h4⟩ := abs_le.mp (he (x / p) (y / p) (Nat.div_le_div_right hxy))
    have hc := congrArg (Nat.cast : ℕ → ℝ) (sift_insert S hp hps hS' x y)
    rw [Nat.cast_add] at hc
    have hd : ρ / p * ((y : ℝ) - x) = ρ * (y / (p : ℝ) - x / (p : ℝ)) := by ring
    rw [sub_mul, hd]
    have mx := mul_le_mul_of_nonneg_left hx hρ
    have mx' := mul_le_mul_of_nonneg_left hx' hρ
    have my := mul_le_mul_of_nonneg_left hy hρ
    have my' := mul_le_mul_of_nonneg_left hy' hρ
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A Jacobsthal-type bound in terms of the number of distinct prime factors. -/
theorem coprime_interval (n : ℕ) (hn : 0 < n) (x : ℕ) :
    ∃ p : ℕ, x < p ∧ p ≤ x + (4 ^ n.primeFactors.card + 1) ∧ n.Coprime p := by
  let w := n.primeFactors.card
  let y := x + (4 ^ w + 1)
  obtain ⟨ρ, hρ, _, h2, he⟩ := sift_bound n.primeFactors
    (fun _ h => Nat.prime_of_mem_primeFactors h)
  have h := (abs_le.mp (he x y (Nat.le_add_right x _))).1
  have hlen : (y : ℝ) - x = 2 ^ w * 2 ^ w + 1 := by
    unfold y
    push_cast
    rw [← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num]
    ring
  rw [hlen] at h
  have hc : 0 < ((sift n.primeFactors x y).card : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 2 ^ w by positivity)
    change 1 * 2 ^ w ≤ ρ * 2 ^ w * 2 ^ w at hm
    change -(2 ^ w - 1) ≤ _ at h
    linarith
  obtain ⟨p, hp⟩ := card_pos.mp (Nat.cast_pos.mp hc)
  simp only [sift, mem_filter, mem_Ioc] at hp
  refine ⟨p, hp.1.1, hp.1.2, ?_⟩
  apply Classical.byContradiction
  intro hnp
  obtain ⟨q, hq, hqn, hqp⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnp
  exact hp.2 q (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.ne'⟩) hqp


/-- Uniformly in positive n, a fixed exponential of the prime-factor count
is dominated by every positive power of n, up to a constant. -/
theorem sieve_power_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ n : ℕ, 0 < n → (4 : ℝ) ^ n.primeFactors.card ≤ 4 ^ K * (n : ℝ) ^ δ := by
  have htop : Tendsto (fun n : ℕ => (n : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨K, hK⟩ := eventually_atTop.1 (htop.eventually (eventually_ge_atTop 4))
  refine ⟨K, ?_⟩
  intro n hn
  let A := n.primeFactors.filter fun p => p < K
  let B := n.primeFactors.filter fun p => ¬ p < K
  have hA : A.card ≤ K := by
    have hsub : A ⊆ range K := fun p hp => mem_range.mpr (mem_filter.mp hp).2
    simpa only [card_range] using card_le_card hsub
  have hB : (4 : ℝ) ^ B.card ≤ (n : ℝ) ^ δ := by
    have hd : (∏ p ∈ B, p) ∣ n :=
      dvd_trans (prod_dvd_prod_of_subset B n.primeFactors id (filter_subset _ _))
        (Nat.prod_primeFactors_dvd n)
    calc
      (4 : ℝ) ^ B.card = ∏ _p ∈ B, (4 : ℝ) := by simp
      _ ≤ ∏ p ∈ B, (p : ℝ) ^ δ :=
        prod_le_prod (fun _ _ => by norm_num)
          (fun p hp => hK p (le_of_not_gt (mem_filter.mp hp).2))
      _ = (∏ p ∈ B, (p : ℝ)) ^ δ :=
        Real.finset_prod_rpow B (fun p => (p : ℝ)) (fun p _ => Nat.cast_nonneg p) _
      _ ≤ (n : ℝ) ^ δ := by
        apply Real.rpow_le_rpow (by positivity) _ hδ.le
        simpa only [Nat.cast_prod] using
          (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_dvd hn hd)
  have he : A.card + B.card = n.primeFactors.card :=
    filter_card_add_filter_neg_card_eq_card (fun p => p < K)
  rw [← he, pow_add]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hA) hB (by positivity) (by positivity)


/-- The interval length, including any fixed positive prefactor, is subpolynomial. -/
theorem sieve_subpower {ε : ℝ} (hε : 0 < ε) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, C * ((4 ^ n.primeFactors.card + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ ε := by
  have hδ : 0 < ε / 2 := by linarith
  obtain ⟨K, hK⟩ := sieve_power_bound hδ
  have htop : Tendsto (fun n : ℕ => (n : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    htop.eventually (eventually_ge_atTop (C * (4 ^ K + 1)))] with n hn hlarge
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hpow := Real.one_le_rpow hn1 hδ.le
  have hmain := hK n hn
  change C * (4 ^ K + 1) ≤ (n : ℝ) ^ (ε / 2) at hlarge
  push_cast
  calc
    C * (4 ^ n.primeFactors.card + 1) ≤ C * ((4 ^ K + 1) * (n : ℝ) ^ (ε / 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hC
    _ = C * (4 ^ K + 1) * (n : ℝ) ^ (ε / 2) := by ring
    _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) :=
      mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = (n : ℝ) ^ ε := by rw [← Real.rpow_add hn0, add_halves]

end WState.Period
