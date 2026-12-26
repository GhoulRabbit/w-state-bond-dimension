import WZeroEstimate
import WOptBase

namespace WState.Bounds

/-- Write r as kp modulo b. Either k or b-k costs at most D/2 copies of p.
The short representatives 0 and 1 require their own endpoint checks. -/
private lemma no_exception {b D p r : ℕ} (hD : 200 ≤ D) (hb : 0 < b)
    (hbD : b ≤ D) (hrD : r ≤ D) (hb' : 96*D ≤ 100*b) (hp : 9*D ≤ 10*p)
    (hcop : Nat.Coprime b p) (hr : r ≠ p)
    (hbad : ∀ i : ℕ, 2*i ≤ D → (¬ b ∣ r + i*p) ∧ (r < i*p → ¬ b ∣ i*p - r)) :
    False := by
  have hex : ∃ k < b, r ≡ k * p [MOD b] := by
    obtain ⟨z, hz, hz'⟩ := Nat.chineseRemainder hcop r 0
    obtain ⟨u, hu⟩ := Nat.modEq_zero_iff_dvd.mp hz'
    refine ⟨u % b, Nat.mod_lt _ hb, ?_⟩
    apply Nat.ModEq.symm
    refine ((Nat.mod_modEq u b).mul_right p).trans ?_
    rw [Nat.mul_comm, ← hu]
    exact hz
  obtain ⟨k, hk, hmod⟩ := hex
  by_cases hhalf : 2*k ≤ D
  · by_cases hk0 : k = 0
    · subst k
      rw [Nat.zero_mul] at hmod
      apply (hbad 0 hhalf).1
      rw [Nat.zero_mul, Nat.add_zero]
      exact Nat.modEq_zero_iff_dvd.mp hmod
    have hlt : r < k*p := by
      by_cases hk1 : k = 1
      · rw [hk1, Nat.one_mul] at hmod ⊢
        exact lt_of_le_of_ne (hmod.le_of_lt_add (by omega)) hr
      have h2 := Nat.mul_le_mul_right p (show 2 ≤ k by omega)
      omega
    exact (hbad k hhalf).2 hlt ((Nat.modEq_iff_dvd' hlt.le).mp hmod)
  · apply (hbad (b-k) (by omega)).1
    apply Nat.modEq_zero_iff_dvd.mp
    refine (hmod.add_right ((b-k)*p)).trans ?_
    rw [← Nat.add_mul, Nat.add_sub_of_le hk.le]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)

/-- Near the maximal size there is a single return length, coprime to the period. -/
theorem arithmetic_coin {n D b : ℕ} {s : Multiset ℕ}
    (hD : 200 ≤ D) (hn : 99 * D^2 ≤ 100*n) (hb : 0 < b) (hbD : b ≤ D)
    (ht : n = b + s.sum) (hL : ∀ r ∈ s, 0 < r ∧ r ≤ D)
    (hbase : ∃ t ≤ s, s.card + b ≤ t.card + D ∧ NoZero b t)
    (hlong : ∀ p ∈ s, ∃ t ≤ s, s.card + p ≤ t.card + D + 1 ∧ NoZero b t)
    (hall : (∀ r ∈ s, D < b+r) → NoZero b s)
    (hswap : ∀ p ∈ s, 9*D ≤ 10*p → 96*D ≤ 100*b → 78*D ≤ 100*(s.count p) →
      (∃ r ∈ s, r ≠ p) → ∃ r ∈ s, r ≠ p ∧ ∀ i : ℕ, 2*i ≤ D →
        (¬ b ∣ r + i*p) ∧ (r < i*p → ¬ b ∣ i*p - r)) :
    Coin n D := by
  obtain ⟨hb', p, hp, hpl, hcount, hcop⟩ :=
    ZeroSum.frequent_length hD hn hb hbD ht (fun i hi => (hL i hi).2) hbase hlong
  have huniform : ∀ r ∈ s, r = p := by
    intro r hr
    by_contra hne
    obtain ⟨x, hx, hxp, hbad⟩ := hswap p hp hpl hb' hcount ⟨r, hr, hne⟩
    exact no_exception hD hb hbD (hL x hx).2 hb' hpl hcop hxp hbad
  have hs := hall (by
    intro i hi
    rw [huniform i hi]
    omega)
  refine ⟨p, b, s.card, by omega, (hL p hp).2, hb, hbD, (many_equal hb hs).1, hcop, ?_⟩
  have hsum : s.sum = s.card * p := by
    exact (congrArg Multiset.sum (Multiset.eq_replicate_card.mpr huniform)).trans
      (Multiset.sum_replicate s.card p)
  exact ht.trans (congrArg (b + ·) hsum)

end WState.Bounds
