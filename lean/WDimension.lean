import WSingular

/-! Dimension consequences of the isolated-word condition. They
also hold for any enclosing subspace that contains the vacuum
power and all marked products at the prescribed length. -/
noncomputable section
namespace WState
open Module
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A B M : End ℂ V} {S : Set (End ℂ V)} {j k m n : ℕ}

def allWords (A : End ℂ V) (S : Set (End ℂ V)) (j : ℕ) : Submodule ℂ (End ℂ V) :=
  Submodule.span ℂ {X | ∃ L : List (End ℂ V), L.length = j ∧
    (∀ Y ∈ L, Y = A ∨ Y ∈ S) ∧ L.prod = X}

theorem marked_le_all (A : End ℂ V) (S : Set (End ℂ V)) (j : ℕ) :
    marked A S j ≤ allWords A S j := by
  apply Submodule.span_le.mpr
  rintro _ ⟨L,hj,hl,rfl⟩
  exact Submodule.subset_span ⟨L,hj,hl.1,rfl⟩

theorem vacuum_mem (A : End ℂ V) (S : Set (End ℂ V)) (j : ℕ) :
    A^j ∈ allWords A S j := by
  apply Submodule.subset_span
  refine ⟨List.replicate j A,List.length_replicate,?_,List.prod_replicate _ _⟩
  intro Y hy
  exact Or.inl (List.mem_replicate.mp hy).2

theorem allWords_eq (A : End ℂ V) (S : Set (End ℂ V)) (j : ℕ) :
    allWords A S j = marked A S j ⊔ Submodule.span ℂ {A^j} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨L,rfl,hl,rfl⟩
    by_cases hm : ∃ X ∈ L, X ∈ S
    · exact Submodule.mem_sup_left (mark_mem A ⟨hl,hm⟩)
    rw [unmarked_prod hl hm]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  exact sup_le (marked_le_all _ _ _) ((Submodule.span_singleton_le_iff_mem _ _).mpr (vacuum_mem _ _ _))

theorem Isolated.disjoint (h : Isolated A S M m) (hk : k ≤ m) :
    Disjoint (marked A S k) (Submodule.span ℂ {A^k}) := by
  apply Submodule.disjoint_def.mpr
  intro X hx hy
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
  by_cases hc : c = 0
  · simp [hc]
  have hh := (marked A S k).smul_mem c⁻¹ hx
  rw [inv_smul_smul₀ hc] at hh
  exact (h.separate hk hh).elim

variable [FiniteDimensional ℂ V]

theorem Isolated.dimension (h : Isolated A S M m) (hM : M ∈ marked A S j)
    (ha : IsUnit A) (hk : k ≤ m)
    (P : Submodule ℂ (End ℂ V)) (hm : marked A S k ≤ P) (hp : A^k ∈ P) :
    k+1 ≤ finrank ℂ P := by
  have hi : k ≤ finrank ℂ (marked A S k) := by
    rw [marked_rank_eq ha]
    apply Axis.size_of_growth
    intro u hu
    exact (strict_growth hM h (by rw [(nu_zero_iff A).mpr ha,add_zero]; omega)).ne
  have he : marked A S k < P :=
    lt_of_le_of_ne hm fun he => h.separate hk (he.symm ▸ hp)
  exact Nat.succ_le_of_lt (lt_of_le_of_lt hi (Submodule.finrank_lt_finrank_of_lt he))

theorem Represents.all_growth (h : Represents A B n) (ha : IsUnit A) (hk : k < n) :
    k+1 ≤ finrank ℂ (allWords A {B} k) := by
  cases n with
  | zero => omega
  | succ m =>
    exact h.isolated.dimension (marked_one _ (Set.mem_singleton _)) ha
      (Nat.le_of_lt_succ hk) _ (marked_le_all _ _ _) (vacuum_mem _ _ _)

theorem Represents.enclosing (h : Represents A B n) (ha : IsUnit A)
    (P : Submodule ℂ (End ℂ V)) (h0 : (1 : End ℂ V) ∈ P)
    (hA : ∀ Y ∈ P, A * Y ∈ P) (hB : ∀ Y ∈ P, B * Y ∈ P) : n ≤ finrank ℂ P := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ m =>
    apply (h.all_growth ha (k:=m) (by omega)).trans
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨L,hlen,hl,rfl⟩
    clear hlen
    induction L with
    | nil => exact h0
    | cons X L ih =>
      have ht := ih fun Y hy => hl Y (List.mem_cons_of_mem _ hy)
      rw [List.prod_cons]
      rcases hl X (List.mem_cons_self ..) with hX|hX
      · exact hX.symm ▸ hA _ ht
      have he : X = B := hX
      exact he.symm ▸ hB _ ht

end WState
