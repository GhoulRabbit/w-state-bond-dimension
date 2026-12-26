import WZeroSum
import Mathlib.Tactic.Linarith

namespace WState.Bounds.ZeroSum

open Multiset

variable {n D b p r : ℕ} {s t : Multiset ℕ}

private lemma sum_bound {a c : ℕ} (h : ∀ i ∈ s, a * i ≤ c) :
    a * s.sum ≤ s.card * c := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    have h₁ := h x (mem_cons_self _ _)
    have h₂ := ih (fun i hi => h i (mem_cons_of_mem hi))
    rw [sum_cons, card_cons, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.add_comm _ c]
    exact Nat.add_le_add h₁ h₂

private lemma sum_cap (h : ∀ i ∈ s, i ≤ D) : s.sum ≤ s.card * D := by
  simpa only [Nat.one_mul] using sum_bound (a := 1) (c := D)
    (fun i hi => (Nat.one_mul i).le.trans (h i hi))

/-- The missing length is at most one percent of D².
Each return shorter than 9D/10 uses up at least D/10 of it. -/
private lemma short_count (hD : 200 ≤ D) (hn : 99 * D^2 ≤ 100*n)
    (hbD : b ≤ D) (ht : n = b + s.sum) (hL : ∀ i ∈ s, i ≤ D)
    (hc : s.card + 1 ≤ D) (hle : t ≤ s) (hshort : ∀ i ∈ t, 10*i < 9*D) :
    10*t.card ≤ D := by
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp hle
  have hsub : u ≤ s := Multiset.le_iff_exists_add.mpr ⟨t, hu.trans (add_comm _ _)⟩
  have hu' := sum_cap (s := u) (fun i hi => hL i (mem_of_le hsub hi))
  have ht' := sum_bound (s := t) (a := 10) (c := 9*D) (fun i hi => (hshort i hi).le)
  rw [hu, card_add] at hc
  rw [hu, sum_add] at ht
  apply Nat.le_of_mul_le_mul_right _ (show 0 < D by omega)
  linarith only [hn, hbD, ht, hu', ht', Nat.mul_le_mul_right D hc]

private lemma frequent_coprime (hb : 0 < b) (hs : NoZero b s) (hcount : b < 2*s.count p) :
    Nat.Coprime b p := by
  by_contra h
  change Nat.gcd b p ≠ 1 at h
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left b p
  obtain ⟨v, hv⟩ := Nat.gcd_dvd_right b p
  have hg : 2 ≤ Nat.gcd b p := by
    have hg0 : Nat.gcd b p ≠ 0 := by
      intro hz
      rw [hz, Nat.zero_mul] at hu
      omega
    omega
  have hu0 : u ≠ 0 := by
    intro hz
    rw [hz, Nat.mul_zero] at hu
    omega
  have huc : u ≤ s.count p := by
    have h₂ := Nat.mul_le_mul_right u hg
    omega
  apply hs (replicate u p) (le_count_iff_replicate_le.mp huc)
  · intro hz
    apply hu0
    simpa only [card_replicate, card_zero] using congrArg Multiset.card hz
  rw [sum_replicate, Nat.nsmul_eq_mul]
  refine ⟨v, ?_⟩
  calc
    u * p = u * (Nat.gcd b p * v) := congrArg (u * ·) hv
    _ = Nat.gcd b p * u * v := by rw [Nat.mul_left_comm, Nat.mul_assoc]
    _ = b * v := by rw [← hu]

/-- Intersect a large congruence class in a long zero-sum-free submultiset
with the interval [9D/10,D]. This interval is shorter than the modulus. -/
theorem frequent_length (hD : 200 ≤ D) (hn : 99 * D^2 ≤ 100*n) (hb : 0 < b)
    (hbD : b ≤ D) (ht : n = b + s.sum) (hL : ∀ i ∈ s, i ≤ D)
    (hbase : ∃ t ≤ s, s.card + b ≤ t.card + D ∧ NoZero b t)
    (hlong : ∀ p ∈ s, ∃ t ≤ s, s.card + p ≤ t.card + D + 1 ∧ NoZero b t) :
    96*D ≤ 100*b ∧ ∃ p ∈ s, 9*D ≤ 10*p ∧ 78*D ≤ 100*s.count p ∧ Nat.Coprime b p := by
  obtain ⟨v, _, hv, hv0⟩ := hbase
  have hvc := (many_equal hb hv0).1
  have hc : s.card + 1 ≤ D := by omega
  have hcs : 99 * D ≤ 100 * (s.card + 1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < D by omega)
    linarith only [hn, ht, hbD, sum_cap hL]
  have hex : ∃ x ∈ s, 98*D ≤ 100*x := by
    by_contra h
    have hu := sum_bound (s := s) (a := 100) (c := 98*D)
      (fun i hi => (lt_of_not_ge (fun hg => h ⟨i, hi, hg⟩)).le)
    linarith only [hn, ht, hbD, hu, Nat.mul_le_mul_right D hc,
      Nat.mul_le_mul_right D hD, hD]
  obtain ⟨x, hx, hx'⟩ := hex
  obtain ⟨t, hts, ht', ht0⟩ := hlong x hx
  obtain ⟨htb, a, _, ha⟩ := many_equal hb ht0
  have hbt : 96*D ≤ 100*t.card := by omega
  have hb' : 96*D ≤ 100*b := by omega
  let u := t.filter (fun i => i % b = a)
  let short := fun i : ℕ => 10*i < 9*D
  let w := u.filter (fun i => ¬ short i)
  have hut : u ≤ t := filter_le _ _
  have hwt : w ≤ t := (filter_le _ _).trans hut
  have hm : 88*D ≤ 100*u.card := by
    change 3 * t.card + 2 ≤ u.card + 2 * b at ha
    omega
  have hsmall : 10*(u.filter short).card ≤ D :=
    short_count hD hn hbD ht hL hc ((filter_le short u).trans (hut.trans hts))
      (fun i hi => of_mem_filter (p := short) hi)
  have hwadd : (u.filter short).card + w.card = u.card := by
    exact (card_add _ _).symm.trans (congrArg Multiset.card (filter_add_not short u))
  have hw : 78*D ≤ 100*w.card := by omega
  obtain ⟨p, hp⟩ := card_pos_iff_exists_mem.mp (show 0 < w.card by omega)
  have hmem : ∀ i ∈ w, i ∈ s ∧ 9*D ≤ 10*i ∧ i % b = a := by
    intro i hi
    have h1 : i ∈ u ∧ ¬ short i := mem_filter.mp hi
    exact ⟨mem_of_le (hwt.trans hts) hi, Nat.le_of_not_lt h1.2, of_mem_filter (p := fun r => r % b = a) h1.1⟩
  obtain ⟨hps, hpl, hpa⟩ := hmem p hp
  have hrep : w = replicate w.card p := by
    apply eq_replicate_card.mpr
    intro i hi
    obtain ⟨his, hil, hia⟩ := hmem i hi
    have he : i ≡ p [MOD b] := hia.trans hpa.symm
    have hpu := hL p hps
    have hiu := hL i his
    exact Nat.le_antisymm (he.le_of_lt_add (by omega)) (he.symm.le_of_lt_add (by omega))
  have hcnt : w.card ≤ t.count p := le_count_iff_replicate_le.mpr (hrep.symm.le.trans hwt)
  have hpcount := hcnt.trans (count_le_of_le p hts)
  exact ⟨hb', p, hps, hpl, by omega, frequent_coprime hb ht0 (by omega)⟩

end WState.Bounds.ZeroSum
