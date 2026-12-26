import WWalkSplice

/-!
# Removing ordinary cycles

Process an ordinary path from its final vertex backwards. At one step the
tail already has a simple path and a family attached to that path. If the
next vertex already occurs on this simple path, cut at its occurrence.
The removed prefix closes a simple cycle, and is the first new attachment.
-/
namespace WState.Bounds
open CycleMatrices
namespace Walks

variable {D : ℕ} {A B : Mat D ℝ} {x y z : Fin D} {u v : List (Fin D)}
  {i j k m n : ℕ} {R S : Finset (Fin D)} {C : Multiset (Finset (Fin D))}

def Reduced (A B : Mat D ℝ) (x z : Fin D) (n : ℕ) : Prop :=
  ∃ (v : List (Fin D)) (C : Multiset (Finset (Fin D))),
    PosWalk A B x v z 0 ∧ (x :: v).Nodup ∧ Attach (x :: v).toFinset C ∧
    (∀ S ∈ C, S.Nonempty ∧ Tour A B S S.card 0) ∧
    n = v.length + (C.map Finset.card).sum

theorem reduce_prefix (p : PosWalk A B x u z 0) (hd : u.Nodup)
    (ha : Attach u.toFinset C) (hc : ∀ S ∈ C, S.Nonempty ∧ Tour A B S S.card 0) :
    Reduced A B x z (u.length + (C.map Finset.card).sum) := by
  by_cases hx : x ∈ u
  · obtain ⟨l, r, rfl⟩ := List.append_of_mem hx
    obtain ⟨i, j, p₁, p₂, he⟩ := PosWalk.split p
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp he
    let T := (l ++ [x]).toFinset
    have hT : x ∈ T := by simp [T]
    have hd' : ((l ++ [x]) ++ r).Nodup := by
      rw [List.append_assoc]
      exact hd
    have hcard : T.card = (l ++ [x]).length :=
      List.toFinset_card_of_nodup (List.Nodup.of_append_left hd')
    have htour : Tour A B T T.card 0 := ⟨x, l ++ [x], p₁, hcard.symm, Finset.Subset.refl _⟩
    have hsub : (l ++ x :: r).toFinset ⊆ (x :: r).toFinset ∪ T := by
      intro a ha'
      rcases List.mem_append.mp (List.mem_toFinset.mp ha') with hl | hr
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_append.mpr (Or.inl hl)))
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hr)
    refine ⟨r, T ::ₘ C, p₂, List.Nodup.of_append_right hd,
      .cons ⟨x, Finset.mem_inter.mpr ⟨by simp,hT⟩⟩ (ha.mono hsub), ?_, ?_⟩
    · intro S hs
      rcases Multiset.mem_cons.mp hs with rfl | hs
      · exact ⟨⟨x,hT⟩,htour⟩
      · exact hc S hs
    · rw [Multiset.map_cons, Multiset.sum_cons, hcard]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  · refine ⟨u, C, p, List.nodup_cons.mpr ⟨hx,hd⟩, ha.mono ?_, hc, rfl⟩
    intro y hy
    exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hy))

theorem PosWalk.reduce (p : PosWalk A B x u z 0) : Reduced A B x z u.length := by
  induction u generalizing x with
  | nil => exact ⟨[], 0, p, by simp, .nil _, by simp, by simp⟩
  | cons y l ih =>
    cases p with
    | ordinary h q =>
      obtain ⟨v, C, hp, hd, ha, hc, he⟩ := ih q
      have ht := reduce_prefix (PosWalk.ordinary h hp) hd ha hc
      have hlen : (y :: l).length = (y :: v).length + (C.map Finset.card).sum := by
        simp only [List.length_cons]
        omega
      rw [hlen]
      exact ht

end Walks
end WState.Bounds
