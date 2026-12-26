import WPeriodSieve

/-! Choosing an almost-square period with a small positive coprime remainder.
The midpoint is the integer c = ceil(sqrt n). We compare n with
(c+u)(c-u), using the first admissible u above sqrt(c²-n). -/

open Filter
noncomputable section
namespace WState.Period

private theorem root_bound (r t c : ℝ) (hr : 0 ≤ r) (ht : 5 ≤ t)
    (ht2 : t ^ 2 = r) (hc : r ≤ c) (hc' : c < r + 1) :
    Real.sqrt (c ^ 2 - r ^ 2) ≤ 2 * t := by
  have hbase : 0 ≤ c ^ 2 - r ^ 2 := by nlinarith
  have hsq := Real.sq_sqrt hbase
  have hh : c ^ 2 ≤ (r + 1) ^ 2 := by nlinarith
  nlinarith [Real.sqrt_nonneg (c ^ 2 - r ^ 2)]

private theorem off_center (r t c s u L : ℝ) (ht : 5 ≤ t)
    (ht2 : t ^ 2 = r) (hc : r ≤ c) (hc' : c < r + 1)
    (hs : 0 ≤ s) (hs' : s ≤ 2 * t) (hu : s < u) (hu' : u ≤ s + L)
    (hL : 1 ≤ L) (hL' : L ≤ t) :
    u < c ∧ r < c + u ∧ c + u ≤ r + 4 * t ∧
    0 < u ^ 2 - s ^ 2 ∧ u ^ 2 - s ^ 2 ≤ 5 * L * t ∧
    c + u + (u ^ 2 - s ^ 2) ≤ r + 9 * L * t := by
  have h1 : u < c := by nlinarith
  have h2 : r < c + u := by linarith
  have h3 : c + u ≤ r + 4 * t := by linarith
  have h4 : 0 < u ^ 2 - s ^ 2 := by nlinarith
  have h5 : u ^ 2 - s ^ 2 ≤ 5 * L * t := by
    have hprod := mul_le_mul (show u - s ≤ L by linarith)
      (show u + s ≤ 5 * t by linarith) (by linarith) (by linarith)
    nlinarith only [hprod]
  have htL := mul_le_mul_of_nonneg_right hL (show 0 ≤ t by linarith)
  exact ⟨h1, h2, h3, h4, h5, by linarith⟩

/-- Quantitative finite form. The stated interval length is explicit. -/
theorem balanced_product (n : ℕ) (hn : 0 < n)
    (ht : 5 ≤ (n : ℝ) ^ (1 / 4 : ℝ))
    (hL : ((4 ^ n.primeFactors.card + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ)) :
    ∃ p q a : ℕ, 2 ≤ p ∧ 1 ≤ q ∧ 1 ≤ a ∧ n = p * q + a ∧ n.Coprime p ∧
      Real.sqrt n < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt n + 4 * (n : ℝ) ^ (1 / 4 : ℝ) ∧
      (a : ℝ) ≤ 5 * ((4 ^ n.primeFactors.card + 1 : ℕ) : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ∧
      ((p + a : ℕ) : ℝ) ≤ Real.sqrt n +
        9 * ((4 ^ n.primeFactors.card + 1 : ℕ) : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
  let r := Real.sqrt (n : ℝ)
  let t := (n : ℝ) ^ (1 / 4 : ℝ)
  let c := ⌈r⌉₊
  let s := Real.sqrt ((c : ℝ) ^ 2 - r ^ 2)
  let L := 4 ^ n.primeFactors.card + 1
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have ht2 : t ^ 2 = r := by
    dsimp [t,r]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), Real.sqrt_eq_rpow]
    norm_num
  have hc : r ≤ (c : ℝ) := Nat.le_ceil r
  have hc' : (c : ℝ) < r + 1 := Nat.ceil_lt_add_one hr
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = (c : ℝ) ^ 2 - r ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs' : s ≤ 2 * t := root_bound r t c hr ht ht2 hc hc'
  obtain ⟨p, hp, hp', hcop⟩ := coprime_interval n hn (c + ⌊s⌋₊)
  let u := p - c
  have hpu : p = c + u := (Nat.add_sub_of_le (by omega)).symm
  have hu : s < (u : ℝ) := by
    have hz : ⌊s⌋₊ + 1 ≤ u := by omega
    exact (Nat.lt_floor_add_one s).trans_le (by exact_mod_cast hz)
  have hu' : (u : ℝ) ≤ s + L := by
    have hz : u ≤ ⌊s⌋₊ + L := by change p ≤ c + ⌊s⌋₊ + L at hp'; omega
    exact (show (u : ℝ) ≤ (⌊s⌋₊ : ℝ) + L by exact_mod_cast hz).trans
      (add_le_add_right (Nat.floor_le hs) _)
  have hL1 : (1 : ℝ) ≤ L := by
    exact_mod_cast (show 1 ≤ L from Nat.succ_pos _)
  obtain ⟨huc, hpr, hpt, hapos, hab, htotal⟩ :=
    off_center r t c s u L ht ht2 hc hc' hs hs' hu hu' hL1 hL
  have huc' : u < c := by exact_mod_cast huc
  let q := c - u
  have hq : 1 ≤ q := Nat.sub_pos_of_lt huc'
  have hqr : (q : ℝ) = c - (u : ℝ) := Nat.cast_sub huc'.le
  have hpr' : (p : ℝ) = c + (u : ℝ) := by exact_mod_cast hpu
  have hmul : (p : ℝ) * q + ((u : ℝ) ^ 2 - s ^ 2) = (n : ℝ) := by
    rw [hpr', hqr, hs2, ← hr2]
    ring
  have hpqn : p * q < n := by
    exact_mod_cast (show (p : ℝ) * q < (n : ℝ) by linarith only [hapos, hmul])
  let a := n - p * q
  have ha : 1 ≤ a := Nat.sub_pos_of_lt hpqn
  have har : (a : ℝ) = (u : ℝ) ^ 2 - s ^ 2 := by
    rw [show (a : ℝ) = n - ((p * q : ℕ) : ℝ) from Nat.cast_sub hpqn.le, Nat.cast_mul]
    linarith only [hmul]
  have hp2 : 2 ≤ p := by
    change 5 ≤ t at ht
    exact_mod_cast (show (2 : ℝ) ≤ p by nlinarith only [ht, ht2, hpr, hpr'])
  refine ⟨p, q, a, hp2, hq, ha, (Nat.add_sub_of_le hpqn.le).symm, hcop, ?_, ?_, ?_, ?_⟩
  · rw [hpr']; exact hpr
  · rw [hpr']; exact hpt
  · rw [har]; exact hab
  · rw [Nat.cast_add, hpr', har]; exact htotal


/-- The three integral parameters, with the error exponent quantified. -/
theorem eventually_balanced {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ p q a : ℕ, 2 ≤ p ∧ 1 ≤ q ∧ 1 ≤ a ∧
      n = p * q + a ∧ n.Coprime p ∧ Real.sqrt n < (p : ℝ) ∧
      (p : ℝ) ≤ Real.sqrt n + 4 * (n : ℝ) ^ (1 / 4 : ℝ) ∧
      (a : ℝ) ≤ (n : ℝ) ^ (1 / 4 + ε) ∧
      ((p + a : ℕ) : ℝ) ≤ Real.sqrt n + (n : ℝ) ^ (1 / 4 + ε) := by
  have htop : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, htop.eventually (eventually_ge_atTop 5),
    sieve_subpower (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) ≤ 1),
    sieve_subpower hε (by norm_num : (0 : ℝ) ≤ 9)] with n hn ht hL h9
  rw [one_mul] at hL
  obtain ⟨p, q, a, hp, hq, ha, he, hc, hpr, hpt, hab, htot⟩ := balanced_product n hn ht hL
  have hr : (0 : ℝ) < n := by exact_mod_cast hn
  have h9' := mul_le_mul_of_nonneg_right h9 (Real.rpow_nonneg hr.le (1 / 4 : ℝ))
  rw [mul_comm ((n : ℝ) ^ ε), ← Real.rpow_add hr] at h9'
  refine ⟨p,q,a,hp,hq,ha,he,hc,hpr,hpt,?_,htot.trans (add_le_add_left h9' _)⟩
  exact hab.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (5 : ℝ) ≤ 9) (Nat.cast_nonneg _))
    (Real.rpow_nonneg hr.le _)).trans h9')

end WState.Period

/-- The arithmetic input to the cycle construction, with an explicit
quantifier over the exponent loss. -/
theorem WState.eventually_period {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ p a : ℕ,
      2 ≤ p ∧ 1 ≤ a ∧ n ≡ a [MOD p] ∧ n.Coprime p ∧ a.Coprime p ∧
      p + a ≤ n ∧ n < (p + 1) * (p + a) ∧
      Real.sqrt n < (p : ℝ) ∧
      ((p + a : ℕ) : ℝ) ≤ Real.sqrt n + (n : ℝ) ^ (1 / 4 + ε) := by
  filter_upwards [WState.Period.eventually_balanced hε] with n hn
  obtain ⟨p, q, a, hp, hq, ha, he, hc, hpr, _, _, htot⟩ := hn
  have hmod : n ≡ a [MOD p] := by
    change n % p = a % p
    rw [he, add_comm, Nat.add_mul_mod_self_left]
  have hcop : a.Coprime p := by
    rw [he, add_comm, mul_comm] at hc
    exact (Nat.coprime_add_mul_right_left a p q).mp hc
  have hlo : p + a ≤ n := by
    rw [he]
    exact add_le_add_right (by simpa only [mul_one] using Nat.mul_le_mul_left p hq) a
  have hsq : n < p ^ 2 := by
    have hh : (n : ℝ) < (p : ℝ) ^ 2 := by
      nlinarith only [hpr, Real.sqrt_nonneg (n : ℝ), Real.sq_sqrt (Nat.cast_nonneg n)]
    exact_mod_cast hh
  have hhi : n < (p + 1) * (p + a) := by
    rw [sq] at hsq
    exact hsq.trans_le (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  exact ⟨p, a, hp, ha, hmod, hc, hcop, hlo, hhi, hpr, htot⟩
