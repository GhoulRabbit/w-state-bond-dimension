import WZeroSumBase
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Basic

namespace WState.Bounds

open Multiset

variable {b : ℕ} {s t : Multiset ℕ}

private noncomputable def subsums (b : ℕ) (s : Multiset ℕ) : Finset ℕ := by
  classical
  exact (Finset.range b).filter (fun k => ∃ t ≤ s, t.sum % b = k)

private lemma mem_subsums (hb : 0 < b) (ht : t ≤ s) : t.sum % b ∈ subsums b s := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hb), t, ht, rfl⟩

private lemma subsums_mono (b : ℕ) (ht : t ≤ s) : subsums b t ⊆ subsums b s := by
  classical
  intro k hk
  obtain ⟨h, u, hu, he⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨h, u, hu.trans ht, he⟩

/-- The sum of the whole multiset has a residue absent from all proper submultisets. -/
private lemma fresh_sum (hs : NoZero b s) (ht : t < s) : s.sum % b ∉ subsums b t := by
  classical
  intro h
  obtain ⟨_, u, hu, he⟩ := Finset.mem_filter.mp h
  have hus := lt_of_le_of_lt hu ht
  obtain ⟨v, hv⟩ := Multiset.le_iff_exists_add.mp hus.le
  have hv0 : v ≠ 0 := fun hz => hus.ne (by simpa [hz] using hv.symm)
  have hvs : v ≤ s := Multiset.le_iff_exists_add.mpr ⟨u, hv.trans (add_comm _ _)⟩
  apply hs v hvs hv0
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.add_left_cancel' u.sum
  rw [Nat.add_zero, ← Multiset.sum_add, ← hv]
  exact he.symm

private lemma subsums_card (hb : 0 < b) (hs : NoZero b s) :
    s.card + 1 ≤ (subsums b s).card := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.card_zero, zero_add]
    exact Finset.card_pos.mpr ⟨_, mem_subsums hb le_rfl⟩
  | cons x t ih =>
    have h := Multiset.lt_cons_self t x
    have hg := ih (fun u hu => hs u (hu.trans h.le))
    have hi := Finset.card_lt_card (show subsums b t ⊂ subsums b (x ::ₘ t) from
      ⟨subsums_mono b h.le, fun hz => fresh_sum hs h (hz (mem_subsums hb le_rfl))⟩)
    rw [Multiset.card_cons]
    omega

/-- Two unlike residues yield three new sums: the two single extensions and the pair. -/
private lemma subsums_pair (hb : 0 < b) {x y : ℕ} (hxy : x % b ≠ y % b)
    (hs : NoZero b (x ::ₘ y ::ₘ s)) :
    (subsums b s).card + 3 ≤ (subsums b (x ::ₘ y ::ₘ s)).card := by
  have hx : x ::ₘ s < x ::ₘ y ::ₘ s := cons_lt_cons _ (lt_cons_self _ _)
  have hy : y ::ₘ s < x ::ₘ y ::ₘ s := lt_cons_self _ _
  have hxs : NoZero b (x ::ₘ s) := fun u hu => hs u (hu.trans hx.le)
  have hys : NoZero b (y ::ₘ s) := fun u hu => hs u (hu.trans hy.le)
  have hx0 := fresh_sum hxs (lt_cons_self _ _)
  have hy0 := fresh_sum hys (lt_cons_self _ _)
  have hne : (x ::ₘ s).sum % b ≠ (y ::ₘ s).sum % b := by
    rw [sum_cons, sum_cons]
    exact fun h => hxy (Nat.ModEq.add_right_cancel' s.sum h)
  let A := insert ((x ::ₘ s).sum % b) (insert ((y ::ₘ s).sum % b) (subsums b s))
  have hA : A ⊂ subsums b (x ::ₘ y ::ₘ s) := by
    refine ⟨Finset.insert_subset (mem_subsums hb hx.le)
      (Finset.insert_subset (mem_subsums hb hy.le)
        (subsums_mono b ((le_cons_self _ _).trans hy.le))), ?_⟩
    intro h
    have hf := h (mem_subsums hb le_rfl)
    rcases Finset.mem_insert.mp hf with hf | hf
    · exact fresh_sum hs hx (hf.symm ▸ mem_subsums hb le_rfl)
    rcases Finset.mem_insert.mp hf with hf | hf
    · exact fresh_sum hs hy (hf.symm ▸ mem_subsums hb le_rfl)
    exact fresh_sum hs (lt_trans (lt_cons_self _ _) hy) hf
  have hcard := Finset.card_lt_card hA
  have hn : (x ::ₘ s).sum % b ∉ insert ((y ::ₘ s).sum % b) (subsums b s) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hne, hx0⟩
  unfold A at hcard
  rw [Finset.card_insert_of_not_mem hn, Finset.card_insert_of_not_mem hy0] at hcard
  omega

private lemma subsums_multiplicity (hb : 0 < b) (hs : NoZero b s) :
    ∃ a : ℕ, a < b ∧ 3 * s.card + 2 ≤
      (s.filter (fun i => i % b = a)).card + 2 * (subsums b s).card := by
  induction s using Multiset.case_strongInductionOn with
  | h₀ =>
    have h := subsums_card hb hs
    refine ⟨0, hb, ?_⟩
    rw [Multiset.card_zero] at h ⊢
    omega
  | h₁ x t ih =>
    by_cases hex : ∃ y ∈ t, x % b ≠ y % b
    · obtain ⟨y, hy, hxy⟩ := hex
      obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hy
      have hu := (le_cons_self u y).trans (le_cons_self _ x)
      obtain ⟨a, ha, h⟩ := ih u (le_cons_self _ _) (fun v hv => hs v (hv.trans hu))
      have hp := subsums_pair hb hxy hs
      have hf := Multiset.card_le_card (filter_le_filter (fun i => i % b = a) hu)
      refine ⟨a, ha, ?_⟩
      rw [card_cons, card_cons]
      omega
    · have hall : ∀ i ∈ x ::ₘ t, i % b = x % b := by
        intro i hi
        rcases Multiset.mem_cons.mp hi with rfl | hi
        · rfl
        exact (not_ne_iff.mp (fun h => hex ⟨i, hi, h⟩)).symm
      have h := subsums_card hb hs
      refine ⟨x % b, Nat.mod_lt _ hb, ?_⟩
      rw [(Multiset.filter_eq_self (p := fun i => i % b = x % b)).mpr hall]
      omega

/-- In a zero-sum-free multiset modulo b, each pair of unlike residues costs
one extra place among the b available subsums. -/
theorem many_equal {b : ℕ} {s : Multiset ℕ} (hb : 0 < b) (hs : NoZero b s) :
    s.card < b ∧ ∃ a : ℕ, a < b ∧ 3 * s.card + 2 ≤
      (s.filter (fun i => i % b = a)).card + 2 * b := by
  classical
  have hu : (subsums b s).card ≤ b := by
    simpa only [Finset.card_range] using Finset.card_le_card
      (show subsums b s ⊆ Finset.range b from Finset.filter_subset _ _)
  have hl := subsums_card hb hs
  obtain ⟨a, ha, h⟩ := subsums_multiplicity hb hs
  exact ⟨by omega, a, ha, by omega⟩

end WState.Bounds
