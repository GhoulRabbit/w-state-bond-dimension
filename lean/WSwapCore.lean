import WAttachFacts
import WWalk

/-!
# Removing a last exceptional cycle and pruning ordinary copies

The removed support need not meet the root. All later cycles in the
attachment order have the common length, so they meet the root directly.
Pruning the remaining multiset leaves enough spare copies to modify the
length while retaining the freedom to reinsert the exceptional support.
-/

namespace WState.Bounds
namespace Swaps

variable {D n p i : ℕ}
variable {R T : Finset (Fin D)} {C L W K : Multiset (Finset (Fin D))}

theorem large_meet (h : D < R.card + T.card) : (R ∩ T).Nonempty := by
  have hsize : (R ∪ T).card ≤ D := by simpa using Finset.card_le_univ (R ∪ T)
  have hsum := Finset.card_union_add_card_inter R T
  exact Finset.card_pos.mp (by omega)

theorem all_equal_attach (h : D < R.card + p) (he : ∀ S ∈ C, S.card = p) :
    Attach R C := by
  induction C using Multiset.induction_on with
  | empty => exact .nil _
  | @cons S C ih =>
    have hs := he S (Multiset.mem_cons_self _ _)
    exact .cons (large_meet (by omega))
      ((ih (fun T ht => he T (Multiset.mem_cons_of_mem ht))).mono Finset.subset_union_left)

/-- Choose the last support of exceptional size in one attachment order. -/
theorem remove_last (ha : Attach R C) (h : D < R.card + p)
    (he : ∃ S ∈ C, S.card ≠ p) :
    ∃ T L, C = T ::ₘ L ∧ T.card ≠ p ∧ Attach R L := by
  induction ha with
  | nil => simp at he
  | @cons R S C hi _ ih =>
    by_cases hdiff : ∃ U ∈ C, U.card ≠ p
    · have hle : R.card ≤ (R ∪ S).card := Finset.card_le_card Finset.subset_union_left
      obtain ⟨T, L, rfl, ht, hl⟩ := ih (by omega) hdiff
      exact ⟨T, S ::ₘ L, Multiset.cons_swap _ _ _, ht, .cons hi hl⟩
    · push_neg at hdiff
      obtain ⟨T, ht, htp⟩ := he
      rcases Multiset.mem_cons.mp ht with rfl | htc
      · exact ⟨T, C, rfl, htp, all_equal_attach h hdiff⟩
      · exact (htp (hdiff T htc)).elim

/-- Discard any prescribed number of copies of one size. -/
theorem trim (hi : i ≤ (L.map Finset.card).count p) :
    ∃ W ≤ L, (L.map Finset.card).sum = (W.map Finset.card).sum + i*p := by
  induction i generalizing L with
  | zero => exact ⟨L, le_rfl, by simp⟩
  | succ i ih =>
    have hm : p ∈ L.map Finset.card := Multiset.count_pos.mp (by omega)
    obtain ⟨T, ht, htp⟩ := Multiset.mem_map.mp hm
    obtain ⟨M,rfl⟩ := Multiset.exists_cons_of_mem ht
    rw [Multiset.map_cons, htp, Multiset.count_cons_self] at hi
    obtain ⟨W, hw, he⟩ := ih (L := M) (by omega)
    refine ⟨W, hw.trans (Multiset.le_cons_self _ _), ?_⟩
    rw [Multiset.map_cons, Multiset.sum_cons, htp, he, Nat.succ_mul]
    omega

theorem keep_core (hk : K ≤ L) (hi : i + K.card ≤ (L.map Finset.card).count p) :
    ∃ W, K ≤ W ∧ W ≤ L ∧
      (L.map Finset.card).sum = (W.map Finset.card).sum + i*p := by
  obtain ⟨P, rfl⟩ := Multiset.le_iff_exists_add.mp hk
  have hcnt := Multiset.count_le_card p (K.map Finset.card)
  rw [Multiset.card_map] at hcnt
  rw [Multiset.map_add, Multiset.count_add] at hi
  obtain ⟨M, hm, he⟩ := trim (L := P) (i := i) (p := p) (by omega)
  refine ⟨K + M, Multiset.le_add_right _ _, Multiset.add_le_add_left hm, ?_⟩
  rw [Multiset.map_add, Multiset.sum_add, Multiset.map_add, Multiset.sum_add, he, add_assoc]

theorem both_attachments (ha : Attach R (T ::ₘ L))
    (hne : ∀ S ∈ T ::ₘ L, S.Nonempty) (hkw : K ≤ W) (hwl : W ≤ L)
    (reach : ∀ U, R ⊆ U → Sealed K U → ∀ S ∈ L, S ⊆ U) :
    Attach R W ∧ Attach R (T ::ₘ T ::ₘ W) := by
  have hw : ∀ S ∈ W, S.Nonempty :=
    fun S hs => hne S (Multiset.mem_cons_of_mem (Multiset.mem_of_le hwl hs))
  constructor
  · refine Covers.attach ?_ hw
    intro U hu hc S hs
    exact reach U hu (hc.sub hkw) S (Multiset.mem_of_le hwl hs)
  · apply Covers.attach
    · intro U hu hc S hs
      have hsub := (hkw.trans (Multiset.le_cons_self W T)).trans
        (Multiset.le_cons_self (T ::ₘ W) T)
      have hall := reach U hu (hc.sub hsub)
      have hseal : Sealed (T ::ₘ L) U := by
        intro X hX hh
        rcases Multiset.mem_cons.mp hX with rfl | hX'
        · exact hc X (Multiset.mem_cons_self _ _) hh
        · exact hall X hX'
      apply ha.covers U hu hseal
      rcases Multiset.mem_cons.mp hs with h | h
      · exact Multiset.mem_cons.mpr (Or.inl h)
      rcases Multiset.mem_cons.mp h with h | h
      · exact Multiset.mem_cons.mpr (Or.inl h)
      exact Multiset.mem_cons_of_mem (Multiset.mem_of_le hwl h)
    · intro S hs
      rcases Multiset.mem_cons.mp hs with rfl | hs
      · exact hne S (Multiset.mem_cons_self _ _)
      rcases Multiset.mem_cons.mp hs with rfl | hs
      · exact hne S (Multiset.mem_cons_self _ _)
      exact hw S hs

end Swaps
end WState.Bounds
