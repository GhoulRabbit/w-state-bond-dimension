import WAttach
import WZeroSumBase

/-! In a family of cycles one may change the initial cycle, or
retain a small subfamily that forces the same reachability. -/
namespace WState.Bounds
variable {D : ℕ}
local notation "Block" => Finset (Fin D)
variable {R S U : Finset (Fin D)} {C K : Multiset (Finset (Fin D))}

def Sealed (C : Multiset Block) (U : Block) : Prop :=
  ∀ T ∈ C, (U ∩ T).Nonempty → T ⊆ U

def Covers (R : Block) (C : Multiset Block) : Prop :=
  ∀ U, R ⊆ U → Sealed C U → ∀ T ∈ C, T ⊆ U

theorem Sealed.sub (h : Sealed C U) (hle : K ≤ C) : Sealed K U :=
  fun T hT => h T (Multiset.mem_of_le hle hT)

theorem Sealed.compl (h : Sealed C U) : Sealed C Uᶜ := by
  rintro T hT ⟨a,ha⟩ y hy
  obtain ⟨hu,ht⟩ := Finset.mem_inter.mp ha
  apply Finset.mem_compl.mpr
  intro h'
  exact (Finset.mem_compl.mp hu) (h T hT ⟨y,Finset.mem_inter.mpr ⟨h',hy⟩⟩ ht)

theorem Attach.covers (h : Attach R C) : Covers R C := by
  induction h with
  | nil => intro U _ _ T hT; simp at hT
  | @cons R S C he _ ih =>
    intro U hu hc T hT
    have hs : S ⊆ U := hc S (Multiset.mem_cons_self _ _)
      (he.mono (Finset.inter_subset_inter hu (Finset.Subset.refl _)))
    rcases Multiset.mem_cons.mp hT with rfl|ht
    · exact hs
    exact ih U (Finset.union_subset hu hs) (hc.sub (Multiset.le_cons_self _ _)) T ht

theorem Covers.attach (h : Covers R C) (hne : ∀ T ∈ C, T.Nonempty) :
    Attach R C := by
  induction m : C.card using Nat.strong_induction_on generalizing R C with
  | ind k ih =>
    by_cases hc : C = 0
    · subst C; exact .nil R
    have he : ∃ T ∈ C, (R ∩ T).Nonempty := by
      by_contra! hf
      obtain ⟨T,hT⟩ := Multiset.card_pos_iff_exists_mem.mp
        (Multiset.card_pos.mpr hc)
      have hs : Sealed C R := by
        intro S hS hh
        exact (hh.ne_empty (hf S hS)).elim
      have hu := h R (Finset.Subset.refl _) hs T hT
      obtain ⟨a,ha⟩ := hne T hT
      exact (show (R ∩ T).Nonempty from ⟨a,Finset.mem_inter.mpr ⟨hu ha,ha⟩⟩).ne_empty (hf T hT)
    obtain ⟨T,hT,ht⟩ := he
    obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem hT
    refine .cons ht (ih L.card ?_ ?_ ?_ rfl)
    · rw [Multiset.card_cons] at m
      omega
    · intro U hu hs S hS
      have he : Sealed (T ::ₘ L) U := by
        intro Y hy hh
        rcases Multiset.mem_cons.mp hy with rfl|hy'
        · exact (Finset.union_subset_iff.mp hu).2
        exact hs Y hy' hh
      exact h U (Finset.union_subset_iff.mp hu).1 he S (Multiset.mem_cons_of_mem hS)
    · exact fun Y hy => hne Y (Multiset.mem_cons_of_mem hy)

theorem Covers.rotate (h : Covers R (S ::ₘ C)) (hs : S.Nonempty) :
    Covers S (R ::ₘ C) := by
  intro U hu hc T hT
  have hc' : Sealed (S ::ₘ C) U := by
    intro Y hy hh
    rcases Multiset.mem_cons.mp hy with rfl|hy
    · exact hu
    exact hc Y (Multiset.mem_cons_of_mem hy) hh
  have hr : R ⊆ U := by
    apply hc R (Multiset.mem_cons_self _ _)
    by_contra hn
    have hz : R ⊆ Uᶜ := fun x hx =>
      Finset.mem_compl.mpr fun hh => hn ⟨x,Finset.mem_inter.mpr ⟨hh,hx⟩⟩
    obtain ⟨a,ha⟩ := hs
    exact (Finset.mem_compl.mp (h Uᶜ hz hc'.compl S (Multiset.mem_cons_self _ _) ha)) (hu ha)
  rcases Multiset.mem_cons.mp hT with rfl|hT
  · exact hr
  exact h U hr hc' T (Multiset.mem_cons_of_mem hT)

theorem Attach.prune (h : Attach R C) :
    ∃ K ≤ C, K.card + R.card ≤ D ∧
      ∀ U, R ⊆ U → Sealed K U → ∀ T ∈ C, T ⊆ U := by
  induction h with
  | nil R =>
    refine ⟨0, le_rfl, ?_, ?_⟩
    · simpa using Finset.card_le_univ R
    · intro U _ _ T hT; simp at hT
  | @cons R S C he _ ih =>
    obtain ⟨K,hk,hsize,hi⟩ := ih
    by_cases hsr : S ⊆ R
    · refine ⟨K, hk.trans (Multiset.le_cons_self _ _), ?_, ?_⟩
      · rwa [Finset.union_eq_left.mpr hsr] at hsize
      · intro U hu hc T hT
        rcases Multiset.mem_cons.mp hT with rfl|ht
        · exact hsr.trans hu
        exact hi U (Finset.union_subset hu (hsr.trans hu)) hc T ht
    · refine ⟨S ::ₘ K, (Multiset.cons_le_cons_iff _).mpr hk, ?_, ?_⟩
      · have hlt : R.card < (R ∪ S).card :=
          Finset.card_lt_card ⟨Finset.subset_union_left, fun hh =>
            hsr (Finset.subset_union_right.trans hh)⟩
        rw [Multiset.card_cons]
        omega
      · intro U hu hc T hT
        have hs : S ⊆ U := hc S (Multiset.mem_cons_self _ _)
          (he.mono (Finset.inter_subset_inter hu (Finset.Subset.refl _)))
        rcases Multiset.mem_cons.mp hT with rfl|ht
        · exact hs
        exact hi U (Finset.union_subset hu hs) (hc.sub (Multiset.le_cons_self _ _)) T ht

end WState.Bounds
