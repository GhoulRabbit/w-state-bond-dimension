import WAttach

/-!
# Positive walks and splicing

An edge from row x to column y contributes the relevant matrix entry.
The list records successive destinations, so the number of edges is its
length even for a loop at a single vertex. The final index counts B edges.
-/
namespace WState.Bounds
open CycleMatrices

namespace Walks

variable {D : ℕ}

inductive PosWalk (A B : Mat D ℝ) : Fin D → List (Fin D) → Fin D → ℕ → Prop where
  | nil (x) : PosWalk A B x [] x 0
  | ordinary {x y z l k} (h : 0 < A x y) (p : PosWalk A B y l z k) :
      PosWalk A B x (y :: l) z k
  | marked {x y z l k} (h : 0 < B x y) (p : PosWalk A B y l z k) :
      PosWalk A B x (y :: l) z (k + 1)

variable {A B : Mat D ℝ} {x y z : Fin D} {u v : List (Fin D)}
  {i j k m n : ℕ} {R S : Finset (Fin D)} {C : Multiset (Finset (Fin D))}

theorem PosWalk.append (p : PosWalk A B x u y i) (q : PosWalk A B y v z j) :
    PosWalk A B x (u ++ v) z (i + j) := by
  induction p with
  | nil => simpa using q
  | ordinary h _ ih => exact .ordinary h (ih q)
  | marked h _ ih =>
    rw [Nat.succ_add]
    exact .marked h (ih q)

/-- Splitting preserves the total number of marks, including at the cutting edge. -/
theorem PosWalk.split (p : PosWalk A B x (u ++ y :: v) z k) :
    ∃ i j, PosWalk A B x (u ++ [y]) y i ∧ PosWalk A B y v z j ∧ i + j = k := by
  induction u generalizing x k with
  | nil =>
    cases p with
    | ordinary h q => exact ⟨0, _, .ordinary h (.nil _), q, Nat.zero_add _⟩
    | marked h q => exact ⟨1, _, .marked h (.nil _), q, by omega⟩
  | cons w u ih =>
    cases p with
    | ordinary h q =>
      obtain ⟨i, j, p₁, p₂, hsum⟩ := ih q
      exact ⟨i, j, .ordinary h p₁, p₂, hsum⟩
    | marked h q =>
      obtain ⟨i, j, p₁, p₂, hsum⟩ := ih q
      exact ⟨i+1, j, .marked h p₁, p₂, by omega⟩

/-- A tour has the prescribed length and mark count and visits every vertex of R. -/
def Tour (A B : Mat D ℝ) (R : Finset (Fin D)) (n k : ℕ) : Prop :=
  ∃ (x : Fin D) (u : List (Fin D)), PosWalk A B x u x k ∧
    u.length = n ∧ R ⊆ u.toFinset

theorem Tour.rotate (p : Tour A B R n k) (hy : y ∈ R) :
    ∃ u : List (Fin D), PosWalk A B y u y k ∧ u.length = n ∧ R ⊆ u.toFinset := by
  obtain ⟨x, l, hp, hn, hr⟩ := p
  obtain ⟨u, v, rfl⟩ := List.append_of_mem (List.mem_toFinset.mp (hr hy))
  obtain ⟨i, j, h₁, h₂, hsum⟩ := PosWalk.split hp
  refine ⟨v ++ (u ++ [y]), ?_, ?_, ?_⟩
  · rw [← hsum, add_comm]
    exact h₂.append h₁
  · simp only [List.length_append, List.length_cons, List.length_nil] at hn ⊢
    omega
  · intro t ht
    have hi := hr ht
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
    rcases hi with hu | he | hv
    · exact Or.inr (Or.inl hu)
    · exact Or.inr (Or.inr he)
    · exact Or.inl hv

theorem Tour.splice (p : Tour A B R m i) (q : Tour A B S n j)
    (h : (R ∩ S).Nonempty) : Tour A B (R ∪ S) (m+n) (i+j) := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨hw₁, hw₂⟩ := Finset.mem_inter.mp hw
  obtain ⟨u, h₁, hu, hR⟩ := p.rotate hw₁
  obtain ⟨v, h₂, hv, hS⟩ := q.rotate hw₂
  exact ⟨w, u ++ v, h₁.append h₂, by rw [List.length_append,hu,hv],
    by rw [List.toFinset_append]; exact Finset.union_subset_union hR hS⟩

theorem Tour.shrink (p : Tour A B R n k) (h : S ⊆ R) : Tour A B S n k := by
  obtain ⟨x, u, hp, hn, hr⟩ := p
  exact ⟨x, u, hp, hn, h.trans hr⟩

theorem Tour.attach (p : Tour A B R n k) (h : Attach R C)
    (hc : ∀ S ∈ C, Tour A B S S.card 0) :
    Tour A B R (n + (C.map Finset.card).sum) k := by
  induction h generalizing n with
  | nil => simpa using p
  | @cons R S C hi _ ih =>
    have q := p.splice (hc S (Multiset.mem_cons_self S C)) hi
    rw [Nat.add_zero] at q
    have t := ih q (fun T ht => hc T (Multiset.mem_cons_of_mem ht))
    rw [Multiset.map_cons, Multiset.sum_cons, ← Nat.add_assoc]
    exact t.shrink Finset.subset_union_left

theorem Tour.repeat_mark (p : Tour A B R R.card 1) (hR : R.Nonempty)
    (k : ℕ) (hk : 1 ≤ k) : Tour A B R (k * R.card) k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : k = 0
    · subst k
      simpa using p
    have t := (ih (by omega)).splice p (by rwa [Finset.inter_self])
    rw [Finset.union_self] at t
    rw [Nat.succ_mul]
    exact t

end Walks
end WState.Bounds
