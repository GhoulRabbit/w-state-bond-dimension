import WStrongInterface
import WWeightMinima

/-! A shortest prefix consists of full letters followed by one residual letter.
Fixing the full letters as a boundary leaves exactly enough weight for the
residual letter. This yields all the two-sided trace tests of StrongTest. -/
noncomputable section
namespace WState.Weight
open CycleMatrices

variable {n q k D e m r z : ℕ} {T : ℕ → Mat D ℂ}

/-- Put e full letters at the left and z zeroes at the right. -/
private lemma padded_trace (h : Exact T q k n) {w : List ℕ} (hw : legal q w)
    (hlen : e + w.length + z = n) :
    (T q ^ e * (w.map T).prod * T 0 ^ z).trace =
      if e*q + w.sum = k then 1 else 0 := by
  have hleg : legal q ((List.replicate e q ++ w) ++ List.replicate z 0) := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · rcases List.mem_append.mp hi with hi | hi
      · exact (List.mem_replicate.mp hi).2.le
      exact hw _ hi
    rw [(List.mem_replicate.mp hi).2]
    exact Nat.zero_le _
  have ht := h _ (by rw [List.length_append, List.length_append, List.length_replicate,
    List.length_replicate]; exact hlen) hleg
  simpa only [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate,
    List.sum_append, List.sum_replicate, Nat.nsmul_eq_mul, Nat.mul_zero, Nat.add_zero] using ht

private lemma prepend_legal {w : List ℕ} (hw : legal q w) {i : ℕ} (hi : i ≤ q) :
    legal q (i :: w) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl | hj
  · exact hi
  exact hw _ hj

private lemma append_legal {w : List ℕ} (hw : legal q w) {i : ℕ} (hi : i ≤ q) :
    legal q (w ++ [i]) := by
  intro j hj
  rcases List.mem_append.mp hj with hj | hj
  · exact hw _ hj
  exact (List.mem_singleton.mp hj).le.trans hi

/-- Only the residual and full letters are needed as marks. The argument
also applies when their matrices coincide. -/
private lemma residual_bound (hTest : Matrices.StrongTest) (h : Exact T q k n)
    (hr : 0 < r) (hrq : r ≤ q) (hk : e*q + r = k) (hn : e + 1 + m = n) :
    m ≤ D * (D-1) := by
  let S : Set (Mat D ℂ) := {T r, T q}
  have hf : S.Finite := (Set.finite_singleton _).insert _
  have hrS : T r ∈ S := by simp [S]
  have hqS : T q ∈ S := by simp [S]
  have letter (R : Mat D ℂ) (hR : R ∈ S) : ∃ i, r ≤ i ∧ i ≤ q ∧ T i = R := by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hR
    rcases hR with rfl | rfl
    · exact ⟨r, le_rfl, hrq, rfl⟩
    exact ⟨q, hrq, le_rfl, rfl⟩
  have hsub : S ⊆ positiveLetters T q := by
    intro R hR
    obtain ⟨i, hi, hiq, rfl⟩ := letter R hR
    exact ⟨i, ⟨hr.trans_le hi, hiq⟩, rfl⟩
  have lift {L : List (Mat D ℂ)} (hm : Matrices.valid (T 0) S L) :
      ∃ w : List ℕ, w.map T = L ∧ legal q w ∧ 0 < w.sum := by
    apply lift_marked
    obtain ⟨ha, X, hX, hs⟩ := hm
    exact ⟨fun Y hy => (ha _ hy).imp_right (fun hyS => hsub hyS), X, hX, hsub hs⟩
  refine hTest (A := T 0) (C := T q ^ e) hf hrS ?_ ?_ ?_ ?_
  · refine ⟨List.replicate e (T q) ++ [T r], ⟨?_, T r, by simp, hrS⟩, ?_⟩
    · intro X hX
      right
      rcases List.mem_append.mp hX with hX | hX
      · rwa [(List.mem_replicate.mp hX).2]
      rwa [List.mem_singleton.mp hX]
    rw [List.prod_append, List.prod_replicate, List.prod_singleton]
  · have hleg : legal q [r] := by simpa [legal] using hrq
    have ht := padded_trace h hleg (e := e) (z := m) hn
    rw [List.map_singleton, List.prod_singleton, List.sum_singleton, ite_eq_left hk] at ht
    rw [ht]
    exact one_ne_zero
  · intro L hl hm
    obtain ⟨w, rfl, hw, hp⟩ := lift hm
    rw [List.length_map] at hl
    have ht := padded_trace h (prepend_legal hw hrq) (e := e) (z := 0)
      (by rw [List.length_cons]; omega)
    have hne : e*q + (r + w.sum) ≠ k := by omega
    rw [List.sum_cons, ite_eq_right hne] at ht
    simpa only [List.map_cons, List.prod_cons, pow_zero, mul_one,
      ← mul_assoc] using ht
  · intro j z _ hj L hl hm R hR
    obtain ⟨w, rfl, hw, hp⟩ := lift hm
    obtain ⟨i, hi, hiq, rfl⟩ := letter R hR
    rw [List.length_map] at hl
    refine ⟨?_, ?_, ?_⟩
    · have ht := padded_trace h (append_legal hw hiq) (e := e) (z := z)
        (by rw [List.length_append, List.length_singleton]; omega)
      have hne : e*q + (w.sum + i) ≠ k := by omega
      simpa only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        List.sum_append, List.sum_singleton, ite_eq_right hne, ← mul_assoc] using ht
    · have ht := padded_trace h (prepend_legal hw hiq) (e := e) (z := z)
        (by rw [List.length_cons]; omega)
      have hne : e*q + (i + w.sum) ≠ k := by omega
      rw [List.sum_cons, ite_eq_right hne] at ht
      simpa only [List.map_cons, List.prod_cons, ← mul_assoc] using! ht
    · have ht := padded_trace h (prepend_legal hw (Nat.zero_le q)) (e := e) (z := z)
        (by rw [List.length_cons]; omega)
      have ht' := padded_trace h hw (e := e) (z := z+1) (by omega)
      rw [List.sum_cons, Nat.zero_add] at ht
      simpa only [List.map_cons, List.prod_cons, ← mul_assoc] using ht.trans ht'.symm

theorem lower_direct_strong (hTest : Matrices.StrongTest) (h : Exact T q k n)
    (hq : 1 ≤ q) (hk : 1 ≤ k) (hn : k ≤ n*q) :
    n - sites k q ≤ D * (D-1) := by
  have hs : sites k q ≤ n := (sites_le hq).mpr hn
  have hs0 : 0 < sites k q := by
    by_contra! h0
    have he := (sites_le hq).mp h0
    rw [Nat.zero_mul] at he
    omega
  let a := sites k q - 1
  have ha : a + 1 = sites k q := Nat.sub_add_cancel hs0
  have hlo : a*q < k := lt_of_not_ge (fun hle => by
    have hbad := (sites_le hq).mpr hle
    omega)
  have hhi : k ≤ (a+1)*q := (sites_le hq).mp ha.ge
  rw [Nat.succ_mul] at hhi
  exact residual_bound hTest h (r := k-a*q) (e := a)
    (by omega) (by omega) (by omega) (by omega)

/-- The smaller of the weight and its complement gives the stronger bound. -/
theorem lower_strong (hTest : Matrices.StrongTest) (h : Exact T q k n)
    (hq : 1 ≤ q) (hk : 1 ≤ k) (hn : k < n*q) :
    n - sites (smaller k q n) q ≤ D * (D-1) := by
  obtain ⟨U, hu⟩ := choose_small h hn.le
  exact lower_direct_strong hTest hu hq (smaller_pos hk hn) ((min_le_left _ _).trans hn.le)

theorem minimum_lower_strong (hTest : Matrices.StrongTest)
    (hn : 2 ≤ n) (hq : 1 ≤ q) (hk : 1 ≤ k) (hu : k < n*q) :
    n - sites (smaller k q n) q ≤ d k q n * (d k q n - 1) := by
  obtain ⟨T, ht⟩ := d_realized hn hk hu
  exact lower_strong hTest ht hq hk hu

theorem dicke_lower_strong (hTest : Matrices.StrongTest)
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hu : k < n) :
    n - min k (n-k) ≤ d k 1 n * (d k 1 n - 1) := by
  have he := minimum_lower_strong hTest hn (q := 1) le_rfl hk (by rwa [Nat.mul_one])
  rwa [sites_one, smaller, Nat.mul_one] at he

end WState.Weight
