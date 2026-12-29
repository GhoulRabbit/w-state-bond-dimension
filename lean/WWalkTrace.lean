import WWalkSplice

/-!
# Relating positive walks to the trace equations

Nonnegativity is needed both for extracting the first path and for
certifying that a single positive walk gives positive trace.
-/
namespace WState.Bounds
open CycleMatrices
namespace Walks

variable {D : ℕ} {A B : Mat D ℝ} {x y z : Fin D} {u v : List (Fin D)}
  {i j k m n : ℕ} {R S : Finset (Fin D)} {C : Multiset (Finset (Fin D))}

def NN (T : Mat D ℝ) := ∀ i j, 0 ≤ T i j

private theorem pos_sum (f : Fin D → ℝ) (hf : ∀ i, 0 ≤ f i) :
    0 < ∑ i, f i ↔ ∃ i, 0 < f i := by
  constructor
  · intro hp
    by_contra! h
    exact (not_le.mpr hp) (Finset.sum_nonpos fun i _ => h i)
  · rintro ⟨i, hi⟩
    exact hi.trans_le (Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i))

theorem NN.mul (hA : NN A) (hB : NN B) : NN (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hA i a) (hB a j)

theorem pos_mul_iff (hA : NN A) (hB : NN B) :
    0 < (A * B) x z ↔ ∃ y, 0 < A x y ∧ 0 < B y z := by
  rw [Matrix.mul_apply, pos_sum _ (fun j => mul_nonneg (hA x j) (hB j z))]
  constructor
  · rintro ⟨j, h⟩
    exact ⟨j, pos_of_mul_pos_left h (hB j z), pos_of_mul_pos_right h (hA x j)⟩
  · rintro ⟨j, h, h'⟩
    exact ⟨j, mul_pos h h'⟩

theorem pos_trace_iff (hA : NN A) : 0 < A.trace ↔ ∃ i, 0 < A i i :=
  pos_sum (fun i => A i i) fun i => hA i i

theorem product_nn (hA : NN A) (hB : NN B) (l : List Bool) : NN (product A B l) := by
  induction l with
  | nil =>
    intro i j
    change 0 ≤ (1 : Mat D ℝ) i j
    rw [Matrix.one_apply]
    split <;> simp
  | cons b l ih =>
    cases b
    · exact hA.mul ih
    · exact hB.mul ih

theorem PosWalk.to_word (p : PosWalk A B x u y k) (hA : NN A) (hB : NN B) :
    ∃ l : List Bool, l.length = u.length ∧ l.count true = k ∧ 0 < product A B l x y := by
  induction p with
  | nil x =>
    exact ⟨[], rfl, rfl, by change 0 < (1 : Mat D ℝ) x x; simp⟩
  | ordinary he _ ih =>
    obtain ⟨l, hl, hc, hp⟩ := ih
    exact ⟨false :: l, by simp only [List.length_cons, hl],
      by rw [List.count_cons_of_ne (by decide : false ≠ true), hc],
      (pos_mul_iff hA (product_nn hA hB l)).mpr ⟨_,he,hp⟩⟩
  | marked he _ ih =>
    obtain ⟨l, hl, hc, hp⟩ := ih
    exact ⟨true :: l, by simp only [List.length_cons, hl], by rw [List.count_cons_self,hc],
      (pos_mul_iff hB (product_nn hA hB l)).mpr ⟨_,he,hp⟩⟩

theorem Tour.one_mark (p : Tour A B R n k) (hA : NN A) (hB : NN B)
    (ht : exactTrace A B n) : k = 1 := by
  obtain ⟨x, u, hw, hn, _⟩ := p
  obtain ⟨l, hl, hc, hp⟩ := hw.to_word hA hB
  have h := (pos_trace_iff (product_nn hA hB l)).mpr ⟨x,hp⟩
  rw [ht l (hl.trans hn), hc] at h
  by_contra hk
  rw [ite_eq_right hk] at h
  exact lt_irrefl _ h

theorem unmarked_of_entry (hA : NN A) (hB : NN B)
    (h : 0 < product A B (List.replicate n false) x z) :
    ∃ u, PosWalk A B x u z 0 ∧ u.length = n := by
  induction n generalizing x with
  | zero =>
    change 0 < (1 : Mat D ℝ) x z at h
    rw [Matrix.one_apply] at h
    by_cases he : x = z
    · subst z
      exact ⟨[], .nil _, rfl⟩
    · rw [ite_eq_right he] at h
      exact (lt_irrefl _ h).elim
  | succ n ih =>
    rw [List.replicate_succ] at h
    obtain ⟨j, hp, hq⟩ := (pos_mul_iff hA (product_nn hA hB (List.replicate n false))
      (x := x) (z := z)).mp h
    obtain ⟨u, h₁, h₂⟩ := ih hq
    exact ⟨j :: u, .ordinary hp h₁, by rw [List.length_cons,h₂]⟩

/-- Expose the unique marked edge and the positive ordinary return path. -/
theorem marked_return (hn : 2 ≤ n) (hA : NN A) (hB : NN B) (ht : exactTrace A B n) :
    ∃ (x y : Fin D) (u : List (Fin D)), 0 < B x y ∧ PosWalk A B y u x 0 ∧
      u.length + 1 = n := by
  let l := List.replicate (n-1) false
  have hl : l.length + 1 = n := by simp only [l, List.length_replicate]; omega
  have hc : (true :: l).count true = 1 := by simp [l, List.count_replicate]
  have hp : 0 < (product A B (true :: l)).trace := by
    rw [ht (true :: l) hl, ite_eq_left hc]
    exact zero_lt_one
  obtain ⟨x, hx⟩ := (pos_trace_iff (product_nn hA hB (true :: l))).mp hp
  obtain ⟨y, h₁, h₂⟩ := (pos_mul_iff hB (product_nn hA hB l) (x := x) (z := x)).mp hx
  obtain ⟨u, hu, hlen⟩ := unmarked_of_entry hA hB h₂
  exact ⟨x, y, u, h₁, hu, by omega⟩

end Walks
end WState.Bounds
