import WWalkReduce
import WWalkTrace

/-!
# The support obstruction for nonnegative representations

A simple cycle carrying the mark supplies the root. Every attached support
admits an ordinary cycle, so supports may be reused with arbitrary
multiplicity whenever they remain attachable.
-/
namespace WState.Bounds
open Walks

theorem walk_supports {n D : ℕ} (hn : 2 ≤ n) (h : AdmitsNonnegative n D) :
    ∃ (R : Finset (Fin D)) (C : Multiset (Finset (Fin D))),
      R.Nonempty ∧ (∀ S ∈ C, S.Nonempty) ∧ Attach R C ∧
      n = R.card + (C.map Finset.card).sum ∧
      ∀ C' : Multiset (Finset (Fin D)), (∀ S ∈ C', S ∈ C) → Attach R C' →
        ∀ k : ℕ, 1 ≤ k → n = k * R.card + (C'.map Finset.card).sum → k = 1 := by
  obtain ⟨A, B, hA, hB, ht⟩ := h
  obtain ⟨x, y, u, hb, hp, hn'⟩ := marked_return hn hA hB ht
  obtain ⟨v, C, hv, hd, ha, hc, hu⟩ := hp.reduce
  let R := (y :: v).toFinset
  have hR : R.Nonempty := ⟨y, by simp [R]⟩
  have hcard : R.card = (y :: v).length := List.toFinset_card_of_nodup hd
  have root : Tour A B R R.card 1 :=
    ⟨x, y :: v, .marked hb hv, hcard.symm, Finset.Subset.refl _⟩
  refine ⟨R, C, hR, fun S hs => (hc S hs).1, ha, ?_, ?_⟩
  · rw [hcard, List.length_cons]
    omega
  · intro C' hs ha' k hk he
    have q := (root.repeat_mark hR k hk).attach ha' (fun S hS => (hc S (hs S hS)).2)
    rw [← he] at q
    exact q.one_mark hA hB ht

end WState.Bounds
