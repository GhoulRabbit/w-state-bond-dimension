import WOptGapModulus
import WOptGapRoot
import WOptGapDirichlet

namespace WState.Bounds.Gap

/-- The residue forced by the approximation divides both the period and the length. -/
theorem residue_contradiction {n p z L H : ℕ} (hL : ∀ d : ℕ, 0 < d → d ≤ 60 * H ^ 2 → d ∣ L)
    (hn : L ∣ n) (hz : L ∣ z) (hc : n.Coprime p) {r : ℤ}
    (hlo : 2 ≤ (p : ℝ) - (z : ℝ) ^ 2 - (L : ℝ) * r)
    (hhi : (p : ℝ) - (z : ℝ) ^ 2 - (L : ℝ) * r ≤ 60 * (H : ℝ) ^ 2) : False := by
  let a := (p : ℤ) - (z : ℤ) ^ 2 - (L : ℤ) * r
  have ha : 2 ≤ a := by unfold a; exact_mod_cast hlo
  have hau : a ≤ 60 * (H : ℤ) ^ 2 := by unfold a; exact_mod_cast hhi
  let d := a.toNat
  have hd : (d : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have hd2 : 2 ≤ d := by omega
  have hdu : d ≤ 60 * H ^ 2 := by
    have h : (d : ℤ) ≤ 60 * (H : ℤ) ^ 2 := hd.trans_le hau
    exact_mod_cast h
  have hdL := hL d (by omega) hdu
  have hdz : (d : ℤ) ∣ (z : ℤ) := by exact_mod_cast hdL.trans hz
  have hdp : (d : ℤ) ∣ (p : ℤ) := by
    have hdL' : (d : ℤ) ∣ (L : ℤ) := by exact_mod_cast hdL
    have hv : (p : ℤ) = d + (z : ℤ) ^ 2 + L * r := by rw [hd]; unfold a; ring
    rw [hv]
    exact dvd_add (dvd_add (dvd_refl _) (dvd_pow hdz (by decide))) (dvd_mul_of_dvd_left hdL' _)
  have hdp' : d ∣ p := by exact_mod_cast hdp
  have hg := Nat.dvd_gcd (hdL.trans hn) hdp'
  rw [hc.gcd_eq_one] at hg
  have := Nat.eq_one_of_dvd_one hg
  omega

theorem exclude {H z n m L : ℕ} (hH : 1 ≤ H) (hz : 4096 * H ^ 4 ≤ z)
    (hL : ∀ d : ℕ, 0 < d → d ≤ 60 * H ^ 2 → d ∣ L) (hn : L ∣ n) (hzL : L ∣ z)
    (hm : m = z ^ 2 + 30 * H ^ 2)
    (hn' : (n : ℝ) = (m : ℝ) ^ 2 + (z : ℝ) ^ 2 / 2 - (30 * (H : ℝ) ^ 2) ^ 2)
    (happrox : ∀ j : ℕ, 1 ≤ j → j ≤ 10 * H ^ 2 → ∃ k : ℤ,
      |(z : ℝ) * Real.sqrt ((j : ℝ) - 1 / 2) - (L : ℝ) * k| ≤ 1) :
    ¬ Coin n (m + H * z) := by
  rintro ⟨p,b,q,hp,hpM,_,hbM,hqb,hc,he⟩
  have hc' : n.Coprime p := by rw [he, Nat.coprime_add_mul_right_left]; exact hc
  have hH' : 1 ≤ (H : ℝ) := by exact_mod_cast hH
  have hz' : 4096 * (H : ℝ) ^ 4 ≤ z := by exact_mod_cast hz
  have hm' : (m : ℝ) = (z : ℝ) ^ 2 + 30 * (H : ℝ) ^ 2 := by exact_mod_cast hm
  have he' : (n : ℝ) = b + (q : ℝ) * p := by exact_mod_cast he
  have hp' : (p : ℝ) ≤ m + (H : ℝ) * z := by exact_mod_cast hpM
  have hb' : (b : ℝ) ≤ m + (H : ℝ) * z := by exact_mod_cast hbM
  have ht : (q : ℝ) < b := by exact_mod_cast hqb
  have hz0 : (0 : ℝ) < z := lt_of_lt_of_le (by positivity) hz'
  have hm0 : (0 : ℝ) < m := by rw [hm']; positivity
  have hmn := (square_range hH' hz' rfl hm' hn').1
  obtain ⟨hx,hy,ht'⟩ := window hm0 (by positivity) (Nat.cast_nonneg p) (Nat.cast_nonneg q)
    ht hp' hb' he' hmn
  let x := (p : ℝ) + 1 - m
  let y := (q : ℝ) - m
  have hxy : ((m : ℝ) + x) * ((m : ℝ) + y) =
      (m : ℝ) ^ 2 + (z : ℝ) ^ 2 / 2 - (30 * (H : ℝ) ^ 2) ^ 2 - ((b : ℝ) - q) := by
    unfold x y
    linarith only [he', hn']
  have hpos : 0 ≤ ((m : ℝ) + x) + ((m : ℝ) + y) := by
    unfold x y
    linarith only [Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) q]
  have h0 := sub_nonneg.mpr ht.le
  obtain ⟨hs,hs'⟩ := sum_range hH' hz' rfl hm' hx hy h0 ht' hxy hpos
  let j := p + 1 + q - 2 * m
  have hnats : 2 * m < p + 1 + q := by
    have hh : 2 * (m : ℝ) < (p : ℝ) + 1 + q := by linarith only [hs]
    exact_mod_cast hh
  have hj : (j : ℝ) = x + y := by
    unfold j x y
    rw [Nat.cast_sub hnats.le]
    push_cast
    ring
  have hj1 : 1 ≤ j := by unfold j; omega
  have hj1' : 1 ≤ (j : ℝ) := by exact_mod_cast hj1
  have hju : (j : ℝ) ≤ 10 * (H : ℝ) ^ 2 := hj.trans_le hs'
  have hju' : j ≤ 10 * H ^ 2 := by exact_mod_cast hju
  have hr := root_estimate hH' hz' rfl hm' h0 ht' hxy hj hj1' hju
  obtain ⟨k,hk⟩ := happrox j hj1 hju'
  have hpx : (p : ℝ) = (z : ℝ) ^ 2 + 30 * (H : ℝ) ^ 2 + x - 1 := by
    unfold x
    linarith only [hm']
  obtain ⟨r,hlo,hhi⟩ := residue_interval hH' hpx hj1' hju hr hk
  exact residue_contradiction hL hn hzL hc' hlo hhi

end WState.Bounds.Gap
