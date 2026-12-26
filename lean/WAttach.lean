import WCycleBounds

/-! Cycle supports rooted at a distinguished cycle. -/
namespace WState.Bounds

inductive Attach {D : ℕ} : Finset (Fin D) → Multiset (Finset (Fin D)) → Prop where
  | nil (R) : Attach R 0
  | cons {R S C} (h : (R ∩ S).Nonempty) (ht : Attach (R ∪ S) C) :
      Attach R (S ::ₘ C)

variable {D : ℕ} {R R' S : Finset (Fin D)} {C : Multiset (Finset (Fin D))}

theorem Attach.mono (h : Attach R C) (hRR' : R ⊆ R') : Attach R' C := by
  induction h generalizing R' with
  | nil => exact .nil _
  | cons he _ ih =>
    obtain ⟨x, hx⟩ := he
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hx
    exact .cons ⟨x, Finset.mem_inter.mpr ⟨hRR' ha,hb⟩⟩
      (ih (Finset.union_subset_union hRR' (Finset.Subset.refl _)))

end WState.Bounds
