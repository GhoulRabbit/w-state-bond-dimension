import WOptBase

/-! The return edge can start at any vertex, including one inside the cycle.
Unused vertices beyond both the cycle and the return edge form a directed tail. -/
noncomputable section
namespace WState.Bounds
open _root_.WState.Cycle CycleMatrices

variable {n D p b q : ℕ}

private abbrev adjacency (hp : 0 < p) (hpD : p ≤ D) : Mat D ℂ :=
  LinearMap.toMatrix' (vacuum hp hpD)

/-- An unmarked column never branches. This records its exact endpoint,
minimum travel time, and the congruence that accounts for full turns. -/
private theorem unmarked_path (hp : 0 < p) (hpD : p ≤ D) (m : ℕ) (i : Fin D) :
    ∃ j : Fin D, (∀ t, (adjacency hp hpD ^ m) t i = if t = j then 1 else 0) ∧
      i.val ≤ m + j.val ∧ m + j.val ≡ i.val [MOD p] ∧
      (m + j.val = i.val ∨ j.val < p) := by
  let l := List.replicate m false
  have hc : l.count true = 0 := List.count_eq_zero.mpr (by simp [l])
  have hl : l.length = m := List.length_replicate
  rcases path hp hpD l i with ⟨_,h⟩ | ⟨j,he,hlo,hm,hend⟩
  · omega
  specialize hend hc
  rw [hc, zero_mul, zero_add, hl] at hlo hm
  rw [hl] at hend
  refine ⟨j, ?_, hlo, hm, hend⟩
  intro t
  have hprod := matrix_word (vacuum hp hpD) (mark (hp.trans_le hpD)) l
  simp only [product, l, List.map_replicate, Bool.false_eq_true, ite_false,
    List.prod_replicate] at hprod
  rw [adjacency, ← hprod, ← LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix_apply,
    Pi.basisFun_repr, he, Pi.basisFun_apply, Pi.single_apply]

private theorem no_vacuum (hp : 2 ≤ p) (hpD : p ≤ D) (hn : Nat.Coprime n p) :
    (adjacency (by omega : 0 < p) hpD ^ n).trace = 0 := by
  rw [Matrix.trace]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨j,he,_,hm,_⟩ := unmarked_path (by omega : 0 < p) hpD n i
  have hij : i ≠ j := by
    intro hij
    subst j
    have hz : n ≡ 0 [MOD p] :=
      Nat.ModEq.add_right_cancel' i.val (by rw [zero_add]; exact hm)
    have hg := hn.gcd_eq_one
    rw [Nat.gcd_eq_right (Nat.modEq_zero_iff_dvd.mp hz)] at hg
    omega
  rw [Matrix.diag_apply, he, ite_eq_right hij]


private def MarkedLength (b p m : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k * b ≤ m ∧ m ≡ k * b [MOD p]

private theorem marked_add (hp : 2 ≤ p) (hc : Nat.Coprime b p)
    (hcong : n ≡ b [MOD p]) (hu : n < (p + 1) * b) (x y : ℕ)
    (hx : MarkedLength b p x) (hy : MarkedLength b p y) (hxy : x + y ≤ n) :
    MarkedLength b p (x + y) ∧ x + y < n := by
  obtain ⟨k,hk,hkx,hxm⟩ := hx
  obtain ⟨l,hl,hly,hym⟩ := hy
  have hsum : (k + l) * b ≤ x + y := by rw [add_mul]; omega
  have hm : x + y ≡ (k + l) * b [MOD p] := by rw [add_mul]; exact hxm.add hym
  refine ⟨⟨k + l, by omega, hsum, hm⟩, lt_of_le_of_ne hxy ?_⟩
  intro he
  rw [he] at hm
  have hs : k + l < p + 1 :=
    Nat.lt_of_mul_lt_mul_right ((hsum.trans hxy).trans_lt hu)
  have hz : k + l ≡ 1 [MOD p] := by
    apply Nat.ModEq.cancel_right_of_coprime hc.symm.gcd_eq_one
    rw [one_mul]
    exact hm.symm.trans hcong
  have hz' : k + l - 1 ≡ 0 [MOD p] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k + l), zero_add]
    exact hz
  have := hz'.eq_of_lt_of_lt (by omega) (by omega)
  omega

/-- Every arithmetic witness gives a binary representation in the specified
dimension, even when the first return precedes the end of the cycle. -/
theorem Coin.binary_matrices (h : Coin n D) (R : Type*) [Semiring R] :
    ∃ A B : Mat D R, binary A ∧ binary B ∧ exactTrace A B n := by
  obtain ⟨p,b,q,hp,hpD,hb,hbD,hq,hc,he⟩ := h
  have hp' : 0 < p := by omega
  have hcong : n ≡ b [MOD p] := by
    change n % p = b % p
    rw [he, Nat.add_mul_mod_self_right]
  have hn : n.Coprime p := by rw [he, Nat.coprime_add_mul_right_left]; exact hc
  have hu : n < (p + 1) * b := by
    rw [he, add_mul, one_mul, mul_comm p b, add_comm b]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hq hp') b
  let z : Fin D := ⟨0, by omega⟩
  let v : Fin D := ⟨b - 1, by omega⟩
  have hz : z.val = 0 := rfl
  have hv : v.val + 1 = b := by simp only [v]; omega
  have ha : binary (adjacency hp' hpD) := by
    intro i j
    rw [adjacency, vacuum_entry]
    split <;> simp
  have hb' : binary (edge v z 1) := by
    intro i j
    simp only [edge, Matrix.of_apply]
    split_ifs <;> simp
  have ht : exactTrace (adjacency hp' hpD) (edge v z 1) n := by
    refine edge_certificate _ v z 1 (MarkedLength b p) (no_vacuum hp hpD hn) ?_ ?_
      (marked_add hp hc hcong hu)
    · obtain ⟨j,hj,_,hm,hend⟩ := unmarked_path hp' hpD (n - 1) v
      have hjp : j.val < p := by omega
      have hz' : n - 1 + 0 ≡ v.val [MOD p] := by
        apply Nat.ModEq.add_right_cancel' 1
        rw [add_zero, Nat.sub_add_cancel (by omega : 1 ≤ n), hv]
        exact hcong
      have hj0 : j.val = 0 :=
        (Nat.ModEq.add_left_cancel' (n - 1) (hm.trans hz'.symm)).eq_of_lt_of_lt hjp hp'
      have hze : z = j := Fin.ext (hz.trans hj0.symm)
      rw [one_mul, hj, ite_eq_left hze]
    · intro m _ hh
      obtain ⟨j,hj,hlo,hm,_⟩ := unmarked_path hp' hpD m v
      have hjz : z = j := by
        by_contra hne
        rw [one_mul, hj, ite_eq_right hne] at hh
        exact hh rfl
      rw [← hjz, hz, add_zero] at hlo hm
      refine ⟨1, le_rfl, by rw [one_mul]; omega, ?_⟩
      rw [one_mul, ← hv]
      exact hm.add_right 1
  obtain ⟨X,Y,hX,hY,hXY⟩ := nat_trace ha hb' ht
  exact base_change R hX hY hXY

theorem Coin.nonnegative (h : Coin n D) : AdmitsNonnegative n D := by
  obtain ⟨X,Y,hX,hY,hT⟩ := h.binary_matrices ℝ
  refine ⟨X,Y,?_,?_,hT⟩
  · intro i j
    rcases hX i j with hx | hx <;> simp [hx]
  · intro i j
    rcases hY i j with hy | hy <;> simp [hy]

theorem Coin.dPlus_le (h : Coin n D) : dPlus n ≤ D :=
  WState.Bounds.dPlus_le h.nonnegative

end WState.Bounds
