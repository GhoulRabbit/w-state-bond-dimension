import WSwapCore

/-!
# Two residues excluded by a length swap

Removing one exceptional support, or doubling it, gives the two signs
of the same residue bound. The witness of exceptional size is chosen
once, before the number of removed ordinary copies.
-/
namespace WState.Bounds

variable {D n : ℕ} {R : Finset (Fin D)} {C : Multiset (Finset (Fin D))}

/-- A strictly shorter attachable family cannot save a positive multiple
of the length of the marked cycle. -/
private theorem saved_length
    (he : n = R.card + (C.map Finset.card).sum)
    (hh : ∀ C' : Multiset (Finset (Fin D)), (∀ S ∈ C', S ∈ C) → Attach R C' →
      ∀ k : ℕ, 1 ≤ k → n = k * R.card + (C'.map Finset.card).sum → k = 1)
    {W : Multiset (Finset (Fin D))} (hw : ∀ S ∈ W, S ∈ C) (ha : Attach R W)
    {d : ℕ} (hd : 0 < d) (hs : (C.map Finset.card).sum = (W.map Finset.card).sum + d) :
    ¬ R.card ∣ d := by
  rintro ⟨j,hj⟩
  have hk := hh W hw ha (j+1) (by omega) (by
    rw [he, hs, hj, Nat.succ_mul, Nat.mul_comm j]
    omega)
  have heq : j = 0 := by omega
  rw [heq, mul_zero] at hj
  omega

theorem cycle_swap (hD : 200 ≤ D) (hR : R.Nonempty) (hC : ∀ S ∈ C, S.Nonempty)
    (ha : Attach R C) (he : n = R.card + (C.map Finset.card).sum)
    (hh : ∀ C' : Multiset (Finset (Fin D)), (∀ S ∈ C', S ∈ C) → Attach R C' →
      ∀ k : ℕ, 1 ≤ k → n = k * R.card + (C'.map Finset.card).sum → k = 1) :
    ∀ p ∈ C.map Finset.card, 9*D ≤ 10*p → 96*D ≤ 100*R.card →
      78*D ≤ 100*((C.map Finset.card).count p) →
      (∃ r ∈ C.map Finset.card, r ≠ p) →
      ∃ r ∈ C.map Finset.card, r ≠ p ∧ ∀ i : ℕ, 2*i ≤ D →
        (¬ R.card ∣ r + i*p) ∧ (r < i*p → ¬ R.card ∣ i*p - r) := by
  intro p _ hp hr hcount hdiff
  have hsize : D < R.card + p := by
    have := Finset.card_pos.mpr hR
    omega
  have hd : ∃ T ∈ C, T.card ≠ p := by
    obtain ⟨r, hmem, hne⟩ := hdiff
    obtain ⟨T, ht, htr⟩ := Multiset.mem_map.mp hmem
    exact ⟨T, ht, htr.symm ▸ hne⟩
  obtain ⟨T,L,rfl,ht,hl⟩ := Swaps.remove_last ha hsize hd
  have htpos := Finset.card_pos.mpr (hC T (Multiset.mem_cons_self _ _))
  refine ⟨T.card, Multiset.mem_map.mpr ⟨T, Multiset.mem_cons_self _ _, rfl⟩, ht, ?_⟩
  intro i hi
  obtain ⟨K,hk,hsizeK,hreach⟩ := hl.prune
  rw [Multiset.map_cons, Multiset.count_cons_of_ne ht.symm] at hcount
  have hroom : i + K.card ≤ (L.map Finset.card).count p := by omega
  obtain ⟨W, hkw, hwl, hlen⟩ := Swaps.keep_core hk hroom
  obtain ⟨hw, htw⟩ := Swaps.both_attachments ha hC hkw hwl hreach
  have hsub : ∀ S ∈ W, S ∈ T ::ₘ L :=
    fun _ h => Multiset.mem_cons_of_mem (Multiset.mem_of_le hwl h)
  constructor
  · refine saved_length he hh hsub hw (by omega) ?_
    rw [Multiset.map_cons, Multiset.sum_cons, hlen]
    omega
  · intro hlt
    have hsub' : ∀ S ∈ T ::ₘ T ::ₘ W, S ∈ T ::ₘ L := by
      intro S hs
      rcases Multiset.mem_cons.mp hs with h | h
      · exact Multiset.mem_cons.mpr (Or.inl h)
      rcases Multiset.mem_cons.mp h with h | h
      · exact Multiset.mem_cons.mpr (Or.inl h)
      exact hsub _ h
    refine saved_length he hh hsub' htw (by omega) ?_
    simp only [Multiset.map_cons, Multiset.sum_cons, hlen]
    omega

end WState.Bounds
