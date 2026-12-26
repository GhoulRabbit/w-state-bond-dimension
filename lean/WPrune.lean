import WAttachFacts

/-! Removing cycles whose total length is a multiple of the marked
cycle produces another walk with more marks. A small subfamily
ensures the remaining cycles stay connected. -/

namespace WState.Bounds
variable {n D : ℕ}
local notation "Block" => Finset (Fin D)
variable {R S : Finset (Fin D)} {C K : Multiset (Finset (Fin D))}

theorem lift_length_subset {u : Multiset ℕ} (hu : u ≤ C.map Finset.card) :
    ∃ U ≤ C, U.map Finset.card = u := by
  induction u using Multiset.induction_on generalizing C with
  | empty => exact ⟨0, Multiset.zero_le _, rfl⟩
  | @cons b s ih =>
    obtain ⟨T,hT,rfl⟩ := Multiset.mem_map.mp
      (Multiset.mem_of_le hu (Multiset.mem_cons_self _ _))
    obtain ⟨Z,rfl⟩ := Multiset.exists_cons_of_mem hT
    rw [Multiset.map_cons, Multiset.cons_le_cons_iff] at hu
    obtain ⟨U,hU,rfl⟩ := ih hu
    exact ⟨T ::ₘ U, Multiset.cons_le_cons T hU, Multiset.map_cons _ _ _⟩

def Unrepeatable (R : Block) (C : Multiset Block) : Prop :=
  ∀ L ≤ C, Attach R L → ∀ i : ℕ,
    (C.map Finset.card).sum = i * R.card + (L.map Finset.card).sum → i = 0

theorem unrepeatable_of_walk (he : n = R.card + (C.map Finset.card).sum)
    (hh : ∀ C' : Multiset Block, (∀ S ∈ C', S ∈ C) → Attach R C' →
      ∀ k : ℕ, 1 ≤ k → n = k * R.card + (C'.map Finset.card).sum → k = 1) :
    Unrepeatable R C := by
  intro L hL ha i hi
  have e := hh L (fun _ hs => Multiset.mem_of_le hL hs) ha (i+1) (by omega)
    (by rw [he,hi,Nat.succ_mul]; omega)
  omega

theorem Unrepeatable.protect (h : Unrepeatable R C) (hC : ∀ S ∈ C, S.Nonempty)
    (hk : K ≤ C)
    (hrob : ∀ L, K ≤ L → L ≤ C → Attach R L) :
    ∃ t ≤ C.map Finset.card, t.card + K.card = C.card ∧ NoZero R.card t := by
  obtain ⟨Z, hZ⟩ := Multiset.le_iff_exists_add.mp hk
  refine ⟨Z.map Finset.card, Multiset.map_le_map (hZ.symm ▸ Multiset.le_add_left Z K),
    by rw [hZ, Multiset.card_add, Multiset.card_map, add_comm], ?_⟩
  intro u hu hne hd
  obtain ⟨U,hU,rfl⟩ := lift_length_subset hu
  obtain ⟨Y,hy⟩ := Multiset.le_iff_exists_add.mp hU
  have hsplit : C = U + (K + Y) := by rw [hZ,hy,add_left_comm]
  have hy' : K + Y ≤ C := hsplit.symm ▸ Multiset.le_add_left _ _
  obtain ⟨i,hi⟩ := hd
  have h0 := h (K + Y) hy' (hrob _ (Multiset.le_add_right _ _) hy') i
    (by rw [hsplit, Multiset.map_add, Multiset.sum_add,hi,Nat.mul_comm])
  rw [h0, mul_zero] at hi
  have hpos : 0 < U.card := Multiset.card_pos.mpr fun h' => hne (by rw [h']; rfl)
  obtain ⟨T,hT⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  have hct := hC T (by rw [hsplit]; exact Multiset.mem_add.mpr (.inl hT))
  obtain ⟨W,rfl⟩ := Multiset.exists_cons_of_mem hT
  rw [Multiset.map_cons, Multiset.sum_cons] at hi
  have := Finset.card_pos.mpr hct
  omega

theorem Unrepeatable.base (h : Unrepeatable R C) (hC : ∀ S ∈ C, S.Nonempty)
    (ha : Attach R C) :
    ∃ t ≤ C.map Finset.card, (C.map Finset.card).card + R.card ≤ t.card + D ∧
      NoZero R.card t := by
  obtain ⟨K,hk,hsize,hs⟩ := ha.prune
  have hrob (L) (hkl : K ≤ L) (hl : L ≤ C) : Attach R L := by
    apply Covers.attach _ (fun T ht => hC T (Multiset.mem_of_le hl ht))
    exact fun U hu he T ht => hs U hu (he.sub hkl) T (Multiset.mem_of_le hl ht)
  obtain ⟨t,ht,he,hfree⟩ := h.protect hC hk hrob
  exact ⟨t,ht,by rw [Multiset.card_map]; omega,hfree⟩

theorem Unrepeatable.all_large (h : Unrepeatable R C) (hC : ∀ S ∈ C, S.Nonempty)
    (hbig : ∀ r ∈ C.map Finset.card, D < R.card + r) :
    NoZero R.card (C.map Finset.card) := by
  have hrob (L) (_ : 0 ≤ L) (hl : L ≤ C) : Attach R L := by
    apply Covers.attach _ (fun T ht => hC T (Multiset.mem_of_le hl ht))
    intro U hu hs T ht
    apply hs _ ht
    have hb := hbig T.card (Multiset.mem_map.mpr ⟨T,Multiset.mem_of_le hl ht,rfl⟩)
    have hc := Finset.card_union_add_card_inter R T
    have hu' : (R ∪ T).card ≤ D := by simpa using Finset.card_le_univ (R ∪ T)
    exact Finset.Nonempty.mono (Finset.inter_subset_inter hu (Finset.Subset.refl _))
      (Finset.card_pos.mp (by omega))
  obtain ⟨t,ht,he,hfree⟩ := h.protect hC (Multiset.zero_le _) hrob
  have ht' := Multiset.eq_of_le_of_card_le ht (by rw [Multiset.card_map]; simpa using he.symm.le)
  exact ht' ▸ hfree

theorem drop_root (hk : K ≤ R ::ₘ C) :
    ∃ J ≤ C, J.card ≤ K.card ∧ K ≤ R ::ₘ J := by
  by_cases hr : R ∈ K
  · obtain ⟨J,rfl⟩ := Multiset.exists_cons_of_mem hr
    exact ⟨J,(Multiset.cons_le_cons_iff _).mp hk, by rw [Multiset.card_cons]; omega,le_rfl⟩
  exact ⟨K, (Multiset.le_cons_of_not_mem hr).mp hk, le_rfl, Multiset.le_cons_self _ _⟩

theorem Unrepeatable.long (h : Unrepeatable R C) (hr : R.Nonempty)
    (hc : ∀ S ∈ C, S.Nonempty) (ha : Attach R C) :
    ∀ p ∈ C.map Finset.card, ∃ t ≤ C.map Finset.card,
      (C.map Finset.card).card + p ≤ t.card + D + 1 ∧ NoZero R.card t := by
  intro p hp
  obtain ⟨S,hs,rfl⟩ := Multiset.mem_map.mp hp
  obtain ⟨Z,rfl⟩ := Multiset.exists_cons_of_mem hs
  have hne : ∀ T ∈ R ::ₘ Z, T.Nonempty := by
    intro T ht
    rcases Multiset.mem_cons.mp ht with rfl|ht
    · exact hr
    exact hc _ (Multiset.mem_cons_of_mem ht)
  have ha' := (ha.covers.rotate (hc S (Multiset.mem_cons_self _ _))).attach hne
  obtain ⟨K,hk,hsize,hreach⟩ := ha'.prune
  obtain ⟨J,hj,hjs,hjk⟩ := drop_root hk
  have hrob (L) (hj' : S ::ₘ J ≤ L) (hl : L ≤ S ::ₘ Z) : Attach R L := by
    apply Covers.attach _ (fun T ht => hc T (Multiset.mem_of_le hl ht))
    obtain ⟨E,rfl⟩ := Multiset.le_iff_exists_add.mp hj'
    rw [Multiset.cons_add] at hl ⊢
    have hle := (Multiset.cons_le_cons_iff _).mp hl
    have hsc : Covers S (R ::ₘ (J + E)) := by
      intro U hu he T ht
      exact hreach U hu (he.sub (hjk.trans
        (Multiset.cons_le_cons R (Multiset.le_add_right _ _)))) T
        (Multiset.mem_of_le (Multiset.cons_le_cons R hle) ht)
    exact hsc.rotate hr
  obtain ⟨t,ht,he,hfree⟩ := h.protect hc (Multiset.cons_le_cons S hj) hrob
  rw [Multiset.card_cons] at he
  exact ⟨t,ht,by rw [Multiset.card_map]; omega,hfree⟩

end WState.Bounds
