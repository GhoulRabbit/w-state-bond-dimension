import WCycleEndpoint
import WSharp
import Mathlib.Data.Fintype.Vector
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.List.Count

/-! Nonclosedness in the ordinary finite product topology on complex amplitudes. -/
noncomputable section
open Filter Topology
namespace WState.Periodic

variable {q D n : ℕ}

abbrev Tensor (q n : ℕ) := List.Vector (Fin q) n → ℂ

/-- Exact periodic parametrization by q complex matrices, in coordinates. -/
def uMPS (D q n : ℕ) : Set (Tensor q n) :=
  {T | ∃ A : Fin q → Matrix (Fin D) (Fin D) ℂ,
    ∀ l : List.Vector (Fin q) n, T l = (l.val.map A).prod.trace}

private theorem diag_prod (A : Fin q → Fin D → ℂ) (l : List (Fin q)) :
    (l.map fun j => Matrix.diagonal (A j)).prod =
      Matrix.diagonal (fun i => (l.map fun j => A j i).prod) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]
    rfl

/-- Two pure powers realized simultaneously, with zero padding. -/
theorem two_powers (hD : 2 ≤ D) (hn : 0 < n) (f g : Fin q → ℂ) :
    (fun l : List.Vector (Fin q) n => (l.val.map f).prod + (l.val.map g).prod)
      ∈ uMPS D q n := by
  let a : Fin D := ⟨0, by omega⟩
  let b : Fin D := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a,b]
  let A (j : Fin q) (i : Fin D) := if i = a then f j else if i = b then g j else 0
  refine ⟨fun j => Matrix.diagonal (A j), ?_⟩
  intro l
  rw [diag_prod, Matrix.trace_diagonal]
  have hs : ({a,b} : Finset (Fin D)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hs]
  · rw [Finset.sum_pair hab]
    simp [A, hab.symm]
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have hz : l.val ≠ [] := by
      intro he
      have hl := l.property
      rw [he, List.length_nil] at hl
      omega
    rcases List.exists_cons_of_ne_nil hz with ⟨j,t,ht⟩
    rw [ht, List.map_cons, List.prod_cons]
    simp [A,hi.1,hi.2]

private def factor (a b : Fin q) (u t : ℂ) (j : Fin q) :=
  if j = a then u else if j = b then u * t else 0

private theorem factor_product {a b : Fin q} (hab : a ≠ b) (u t : ℂ) (l : List (Fin q)) :
    (l.map (factor a b u t)).prod =
      if ∀ j ∈ l, j = a ∨ j = b then u ^ l.length * t ^ l.count b else 0 := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.length_cons, List.forall_mem_cons]
    by_cases hall : ∀ k ∈ l, k = a ∨ k = b
    · rw [ite_eq_left hall]
      by_cases ja : j = a
      · subst j
        simp [factor, List.count_cons_of_ne hab, pow_succ]
        rw [ite_eq_left hall]
        ring
      by_cases jb : j = b
      · subst j
        simp [factor, hab.symm, pow_succ]
        rw [ite_eq_left hall]
        ring
      simp [factor, ja, jb]
    · simp [hall]

/-- Coordinates of the secant family with the removable singularity filled in. -/
def secant (a b : Fin q) (t : ℂ) : Tensor q n := fun l =>
  if ∀ j ∈ l.val, j = a ∨ j = b then
    if l.val.count b = 0 then 0 else t ^ (l.val.count b - 1)
  else 0

theorem continuous_secant (a b : Fin q) : Continuous (fun t : ℂ => secant (n := n) a b t) := by
  apply continuous_pi
  intro l
  unfold secant
  by_cases h : ∀ j ∈ l.val, j = a ∨ j = b
  · simp only [ite_eq_left h]
    by_cases hz : l.val.count b = 0
    · simp only [ite_eq_left hz]; exact continuous_const
    · simp only [ite_eq_right hz]; exact continuous_id.pow _
  · simp only [ite_eq_right h]; exact continuous_const

theorem secant_mem (hD : 2 ≤ D) (hn : 0 < n) {a b : Fin q} (hab : a ≠ b)
    {t : ℂ} (ht : t ≠ 0) :
    secant a b t ∈ uMPS D q n := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq t⁻¹ hn
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (-t⁻¹) hn
  have he : secant (n := n) a b t = fun l : List.Vector (Fin q) n =>
      (l.val.map (factor a b u t)).prod + (l.val.map (factor a b v 0)).prod := by
    funext l
    rw [factor_product hab, factor_product hab, l.property, hu, hv]
    unfold secant
    split
    · by_cases hh : l.val.count b = 0
      · simp [hh]
      · rw [ite_eq_right hh, zero_pow hh, mul_zero, add_zero]
        have hh' : t ^ l.val.count b = t * t ^ (l.val.count b - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [hh', inv_mul_cancel_left₀ ht]
    · simp
  rw [he]
  exact two_powers hD hn _ _


private def encode (a b : Fin q) (i : Bool) : Fin q := if i then b else a

private theorem restricted {a b : Fin q} (hab : a ≠ b) (l : List Bool) (hl : l.length = n) :
    secant a b 0 (⟨l.map (encode a b), by simp [hl]⟩ : List.Vector (Fin q) n) =
      if l.count true = 1 then 1 else 0 := by
  have hi : Function.Injective (encode a b) := by
    intro x y h
    cases x <;> cases y <;> simp [encode, hab, hab.symm] at h ⊢
  have hval : ∀ j ∈ l.map (encode a b), j = a ∨ j = b := by
    intro j hj
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hj
    cases x <;> simp [encode]
  have hk : (l.map (encode a b)).count b = l.count true :=
    List.count_map_of_injective l (encode a b) hi true
  dsimp only [secant]
  rw [ite_eq_left hval, hk]
  by_cases h0 : l.count true = 0
  · simp [h0]
  by_cases h1 : l.count true = 1
  · simp [h1]
  simp [h0, h1, zero_pow (show l.count true - 1 ≠ 0 by omega)]

theorem excluded (hn : D * (D - 1) + 1 < n) {a b : Fin q} (hab : a ≠ b) :
    secant a b 0 ∉ uMPS D q n := by
  rintro ⟨A,hA⟩
  have he : CycleMatrices.exactTrace (A a) (A b) n := by
    intro l hl
    let v : List.Vector (Fin q) n := ⟨l.map (encode a b), by simp [hl]⟩
    have hx := hA v
    rw [show secant a b 0 v = _ from restricted hab l hl] at hx
    rw [hx]
    change _ = ((l.map (encode a b)).map A).prod.trace
    unfold CycleMatrices.product
    rw [List.map_map]
    have hfun : (fun i : Bool => if i then A b else A a) = A ∘ encode a b := by
      funext i
      cases i <;> rfl
    rw [hfun]
  have hs := he.full.represents.sharp
  simp only [Module.finrank_pi, Fintype.card_fin] at hs
  exact not_le_of_gt hn hs

theorem limit_mem_closure (hD : 2 ≤ D) (hn : 0 < n) {a b : Fin q} (hab : a ≠ b) :
    secant a b 0 ∈ closure (uMPS D q n) := by
  apply isClosed_closure.mem_of_tendsto
    ((continuous_secant a b).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ))))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact subset_closure (secant_mem hD hn hab ht)

theorem not_closed (hD : 2 ≤ D) (hq : 2 ≤ q) (hn : D * (D - 1) + 1 < n) :
    ¬ IsClosed (uMPS D q n) := by
  let a : Fin q := ⟨0, by omega⟩
  let b : Fin q := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a,b]
  intro h
  have hm := limit_mem_closure hD (show 0 < n by omega) hab
  rw [h.closure_eq] at hm
  exact excluded hn hab hm


/-- At the endpoint the same limiting tensor belongs to the parametrization,
with any two distinct physical labels and zero on the other labels. -/
theorem endpoint_mem (hD : 2 ≤ D) {a b : Fin q} (hab : a ≠ b) :
    secant a b 0 ∈ uMPS D q (D * (D - 1) + 1) := by
  obtain ⟨X,Y,h,_⟩ := endpoint_exists hD
  let A := LinearMap.toMatrix' X
  let B := LinearMap.toMatrix' Y
  let F (j : Fin q) := if j = a then A else if j = b then B else 0
  refine ⟨F, ?_⟩
  intro l
  by_cases hall : ∀ j ∈ l.val, j = a ∨ j = b
  · let L := l.val.map (fun j => decide (j = b))
    have hlen : L.length = D * (D - 1) + 1 := by simp [L,l.property]
    have hback : L.map (encode a b) = l.val := by
      dsimp only [L]
      rw [List.map_map]
      conv_rhs => rw [← List.map_id l.val]
      apply List.map_congr_left
      intro j hj
      rcases hall j hj with rfl | rfl <;> simp [encode, hab]
    have he : (⟨L.map (encode a b), by simp [hlen]⟩ :
        List.Vector (Fin q) (D * (D - 1) + 1)) = l := Subtype.ext hback
    have hv := restricted hab L hlen
    rw [he] at hv
    rw [hv, ← CycleMatrices.matrix_trace h L hlen]
    have hmap : l.val.map F = L.map (fun i => if i then B else A) := by
      rw [← hback, List.map_map]
      apply List.map_congr_left
      intro i _
      cases i <;> simp [F, encode, hab.symm]
    rw [hmap]
    rfl
  · unfold secant
    rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨j,hj,hja,hjb⟩ := hall
    obtain ⟨s,t,he⟩ := List.append_of_mem hj
    have hz : F j = 0 := by simp [F,hja,hjb]
    rw [he, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
      hz, zero_mul, mul_zero, Matrix.trace_zero]

end WState.Periodic
