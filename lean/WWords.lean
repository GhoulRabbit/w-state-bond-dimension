import WBase

/-! Marked products, including an actual word as a witness.
All closure arguments use the span of list products. -/
noncomputable section
namespace WState
open Module
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A B M X : End ℂ V} {S : Set (End ℂ V)} {j k : ℕ}

theorem mark_mem (A : End ℂ V) {L : List (End ℂ V)}
    (h : IsMarked A S L) : L.prod ∈ marked A S L.length :=
  Submodule.subset_span ⟨L,rfl,h,rfl⟩

theorem marked_one (A : End ℂ V) (hB : B ∈ S) : B ∈ marked A S 1 := by
  have h : IsMarked A S [B] := by
    exact ⟨fun Y hy => Or.inr ((List.mem_singleton.mp hy).symm ▸ hB), B, by simp, hB⟩
  simpa only [List.prod_singleton,List.length_singleton] using mark_mem A h

theorem marked_zero (A : End ℂ V) (S : Set (End ℂ V)) : marked A S 0 = ⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨L,hL,⟨_,X,hx,_⟩,_⟩
  rw [List.length_eq_zero_iff.mp hL] at hx
  exact False.elim (List.not_mem_nil hx)

theorem marked_left (hX : X = A ∨ X ∈ S) (h : M ∈ marked A S j) :
    X * M ∈ marked A S (j+1) := by
  induction h using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨L,rfl,⟨hl,Y',hy,hs⟩,rfl⟩ := hY
    have hm : IsMarked A S (X :: L) := by
      refine ⟨?_,Y',List.mem_cons_of_mem _ hy,hs⟩
      intro Z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hX
      exact hl _ hz
    simpa only [List.prod_cons,List.length_cons] using mark_mem A hm
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

theorem marked_right (h : M ∈ marked A S j) (hX : X = A ∨ X ∈ S) :
    M * X ∈ marked A S (j+1) := by
  induction h using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨L,rfl,⟨hl,Y',hy,hs⟩,rfl⟩ := hY
    have hm : IsMarked A S (L ++ [X]) := by
      refine ⟨?_,Y',List.mem_append.mpr (Or.inl hy),hs⟩
      intro Z hz
      rcases List.mem_append.mp hz with hz|hz
      · exact hl _ hz
      rwa [List.mem_singleton.mp hz]
    simpa only [List.prod_append,List.prod_singleton,List.length_append,
      List.length_singleton] using mark_mem A hm
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

theorem marked_pad (h : M ∈ marked A S j) (k : ℕ) :
    M * A^k ∈ marked A S (j+k) := by
  induction k with
  | zero => simpa only [pow_zero,mul_one,Nat.add_zero] using h
  | succ k ih =>
    rw [pow_succ,← mul_assoc]
    exact marked_right ih (Or.inl rfl)

theorem marked_pad_left (h : M ∈ marked A S j) (k : ℕ) :
    A^k * M ∈ marked A S (j+k) := by
  induction k with
  | zero => simpa only [pow_zero,one_mul,Nat.add_zero] using h
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact marked_left (Or.inl rfl) ih

theorem unmarked_prod {L : List (End ℂ V)} (hl : ∀ X ∈ L, X = A ∨ X ∈ S)
    (hm : ¬∃ X ∈ L, X ∈ S) : L.prod = A^L.length := by
  have he : L = List.replicate L.length A := by
    induction L with
    | nil => rfl
    | cons X L ih =>
      have hx := (hl X (List.mem_cons_self ..)).resolve_right
        (fun h => hm ⟨X,List.mem_cons_self ..,h⟩)
      have ht := ih (fun Y hy => hl Y (List.mem_cons_of_mem _ hy))
        (fun ⟨Z,hz,h⟩ => hm ⟨Z,List.mem_cons_of_mem _ hz,h⟩)
      exact congrArg₂ List.cons hx ht
  exact (congrArg List.prod he).trans (List.prod_replicate _ _)

theorem marked_step (p : Submodule ℂ (End ℂ V)) (j : ℕ)
    (h₁ : ∀ X, X = A ∨ X ∈ S → ∀ Y ∈ marked A S j, X * Y ∈ p)
    (h₂ : ∀ X ∈ S, X * A^j ∈ p) : marked A S (j+1) ≤ p := by
  apply Submodule.span_le.mpr
  rintro _ ⟨L,hL,⟨hl,hm⟩,rfl⟩
  cases L with
  | nil => simp at hL
  | cons X L =>
    simp only [List.length_cons,Nat.succ.injEq] at hL
    subst j
    have ht := fun Y hy => hl Y (List.mem_cons_of_mem _ hy)
    rw [List.prod_cons]
    by_cases he : ∃ Y ∈ L, Y ∈ S
    · exact h₁ X (hl X (List.mem_cons_self ..)) L.prod (mark_mem A ⟨ht,he⟩)
    rw [unmarked_prod ht he]
    obtain ⟨Y,hy,hs⟩ := hm
    rcases List.mem_cons.mp hy with rfl|hy
    · exact h₂ _ hs
    exact (he ⟨Y,hy,hs⟩).elim

end WState
