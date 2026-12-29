import WCycleEndpoint
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

noncomputable section
namespace WState.CycleMatrices
variable {D n : ℕ}

/-- A return edge of amplitude b, from column r to row u. -/
def edge (u r : Fin D) (b : ℂ) : Mat D ℂ :=
  Matrix.of fun i j => if i = u then if j = r then b else 0 else 0

theorem edge_trace (u r : Fin D) (b : ℂ) (X : Mat D ℂ) :
    (edge u r b * X).trace = b * X r u := by
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, edge, ite_mul]

theorem edge_split (u r : Fin D) (b : ℂ) (X Y : Mat D ℂ) :
    (edge u r b * (X * (edge u r b * Y))).trace =
      (edge u r b * X).trace * (edge u r b * Y).trace := by
  rw [edge_trace, edge_trace, edge_trace]
  simp [Matrix.mul_apply, edge, ite_mul, mul_ite]
  ring

variable (A B : Mat D ℂ)

private theorem prod_split (l : List Bool) :
    (product A B l = A ^ l.length ∧ l.count true = 0) ∨
    ∃ m : ℕ, ∃ t : List Bool, product A B l = A ^ m * (B * product A B t) ∧
      l.length = m + 1 + t.length ∧ l.count true = t.count true + 1 := by
  induction l with
  | nil => left; simp [product]
  | cons b l ih =>
    cases b with
    | true =>
      right
      refine ⟨0, l, ?_, ?_, List.count_cons_self⟩
      · rw [pow_zero, one_mul]; rfl
      · rw [List.length_cons]; omega
    | false =>
      have h : product A B (false :: l) = A * product A B l := rfl
      rw [h, List.count_cons_of_ne (by decide : false ≠ true), List.length_cons]
      rcases ih with ⟨he,hk⟩ | ⟨m,t,he,hl,hk⟩
      · exact Or.inl ⟨by rw [he, pow_succ'], hk⟩
      · exact Or.inr ⟨m+1,t,by rw [he, pow_succ', mul_assoc],by omega,hk⟩

private theorem marked_support (P : ℕ → Prop)
    (hsplit : ∀ X Y, (B * (X * (B * Y))).trace = (B * X).trace * (B * Y).trace)
    (hsum : ∀ j k, P j → P k → j + k ≤ n → P (j + k) ∧ j + k < n)
    (hs : ∀ m : ℕ, m < n → (B * A ^ m).trace ≠ 0 → P (m + 1))
    (l : List Bool) (hl : l.length < n) (hne : (B * product A B l).trace ≠ 0) :
    P (l.length + 1) ∧ (l.length + 1 = n → l.count true = 0) := by
  induction l using WellFounded.induction (measure (fun l : List Bool => l.length)).wf with
  | h l ih =>
    rcases prod_split A B l with ⟨he,hk⟩ | ⟨m,t,he,hlen,_⟩
    · rw [he] at hne
      exact ⟨hs _ hl hne, fun _ => hk⟩
    · rw [he, hsplit] at hne
      obtain ⟨hm,ht⟩ := mul_ne_zero_iff.mp hne
      have hlen' : t.length < l.length := by omega
      have hsub := (ih t hlen' (by omega) ht).1
      have ht' := hsum (m + 1) (t.length + 1) (hs m (by omega) hm) hsub (by omega)
      rw [show l.length + 1 = m + 1 + (t.length + 1) by omega]
      exact ⟨ht'.1, fun h => False.elim (ht'.2.ne h)⟩

/-- A finite consistency test for rank-one companions. Allowed marked lengths
may be enlarged provided that adding two of them never gives n. -/
theorem edge_certificate (u r : Fin D) (b : ℂ) (P : ℕ → Prop)
    (hv : (A ^ n).trace = 0)
    (hone : b * (A ^ (n - 1)) r u = 1)
    (hs : ∀ m : ℕ, m < n → b * (A ^ m) r u ≠ 0 → P (m + 1))
    (hsum : ∀ j k, P j → P k → j + k ≤ n → P (j + k) ∧ j + k < n) :
    exactTrace A (edge u r b) n := by
  let B := edge u r b
  have hr (m : ℕ) : (B * A ^ m).trace = b * (A ^ m) r u := edge_trace u r b _
  intro l hl
  change (product A B l).trace = _
  rcases prod_split A B l with ⟨he,hk⟩ | ⟨m,t,he,hlen,hk⟩
  · rw [he, hl, hv, hk]; simp
  rw [he, Matrix.trace_mul_comm, mul_assoc]
  by_cases h1 : l.count true = 1
  · rw [ite_eq_left h1]
    rcases prod_split A B t with ⟨ht,_⟩ | ⟨x,z,_,_,hx⟩
    · rw [ht, ← pow_add, hr, show t.length + m = n - 1 by omega, hone]
    · omega
  rw [ite_eq_right h1]
  let v := t ++ List.replicate m false
  have hvlen : v.length + 1 = n := by
    simp only [v, List.length_append, List.length_replicate]
    omega
  have hvcount : v.count true = t.count true := by
    have hx : (List.replicate m false).count true = 0 := List.count_eq_zero.mpr (by simp)
    simp only [v,List.count_append,hx,add_zero]
  have hprod : product A B v = product A B t * A ^ m := by
    simp [v, product, List.map_replicate]
  rw [← hprod]
  apply Classical.byContradiction
  intro hne
  have hh (j : ℕ) (hj : j < n) (hne' : (B * A ^ j).trace ≠ 0) : P (j + 1) :=
    hs j hj (by rwa [← hr])
  have ht := (marked_support A B P (edge_split u r b) hsum hh v (by omega) hne).2 hvlen
  omega

end WState.CycleMatrices
