import WWeightTheorem

/-! The binary Dicke formulation uses actual Boolean words.
Its minima agree with the q=1 specialization. For weight one,
the equality with the W-state minima holds for every alphabet. -/
noncomputable section
namespace WState.Weight
open CycleMatrices Matrix
variable {R : Type*} [Semiring R] {D n k q : ℕ}

def Dicke (A B : Mat D R) (k n : ℕ) :=
  ∀ l : List Bool, l.length = n → Matrix.trace (product A B l) =
    if l.count true = k then 1 else 0

def bitWeight (b : Bool) : ℕ := if b then 1 else 0

theorem bit_sum (l : List Bool) : (l.map bitWeight).sum = l.count true := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [bitWeight,ih, Nat.add_comm]

theorem bit_product (T : ℕ → Mat D R) (l : List Bool) :
    ((l.map bitWeight).map T).prod = product (T 0) (T 1) l := by
  rw [List.map_map,product]
  apply congrArg List.prod
  exact List.map_congr_left (fun b _ => by cases b <;> rfl)

theorem decode {l : List ℕ} (h : legal 1 l) : ∃ b : List Bool, b.map bitWeight = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons i l ih =>
    obtain ⟨b,rfl⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    have hi := h i (List.mem_cons_self ..)
    have he : i = 0 ∨ i = 1 := by omega
    rcases he with rfl|rfl
    · exact ⟨false::b,rfl⟩
    exact ⟨true::b,rfl⟩

theorem Exact.dicke {T : ℕ → Mat D R} (h : Exact T q k n) (hq : 1 ≤ q) :
    Dicke (T 0) (T 1) k n := by
  intro l hl
  have hh : legal q (l.map bitWeight) := by
    intro i hi
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hi
    cases b
    · exact Nat.zero_le _
    exact hq
  simpa only [bit_sum,bit_product] using h _ ((List.length_map _).trans hl) hh

theorem dicke_iff {T : ℕ → Mat D R} : Exact T 1 k n ↔ Dicke (T 0) (T 1) k n := by
  refine ⟨fun h => h.dicke le_rfl,?_⟩
  intro h l hl hq
  obtain ⟨b,rfl⟩ := decode hq
  rw [List.length_map] at hl
  rw [bit_sum,bit_product]
  exact h b hl

def pair (A B : Mat D R) (j : ℕ) := if j = 0 then A else B

theorem of_dicke {A B : Mat D R} (h : Dicke A B k n) : Exact (pair A B) 1 k n := by
  apply dicke_iff.mpr
  exact h

theorem pair_nn {A B : Mat D ℝ} (ha : NN A) (hb : NN B) (j : ℕ) : NN (pair A B j) := by
  unfold pair
  split
  · exact ha
  exact hb

def dickeD (k n : ℕ) := sInf {D : ℕ | ∃ A B : Mat D ℂ, Dicke A B k n}
def dickePlus (k n : ℕ) :=
  sInf {D : ℕ | ∃ A B : Mat D ℝ, NN A ∧ NN B ∧ Dicke A B k n}

theorem dicke_minima (k n : ℕ) : d k 1 n = dickeD k n ∧ dPlus k 1 n = dickePlus k n := by
  constructor
  · unfold d dickeD
    apply congrArg sInf
    ext D
    constructor
    · rintro ⟨T,hT⟩
      exact ⟨T 0,T 1,hT.dicke le_rfl⟩
    rintro ⟨A,B,h⟩
    exact ⟨_,of_dicke h⟩
  unfold dPlus dickePlus
  apply congrArg sInf
  ext D
  constructor
  · rintro ⟨T,ht,hT⟩
    exact ⟨T 0,T 1,ht 0,ht 1,hT.dicke le_rfl⟩
  rintro ⟨A,B,ha,hb,h⟩
  exact ⟨_,pair_nn ha hb,of_dicke h⟩

theorem binary_bounds (hn : 2 ≤ n) (hk : 1 ≤ k) (hu : k < n) :
    Real.sqrt ((n:ℝ) - (min k (n-k) : ℕ) + 1) ≤ dickeD k n ∧
    dickeD k n ≤ min k (n-k) * w n ∧
    dickeD k n ≤ dickePlus k n ∧
    dickePlus k n ≤ min k (n-k) * wPlus n := by
  rw [← (dicke_minima k n).1,← (dicke_minima k n).2]
  exact dicke hn hk hu

theorem one_minima (hn : 2 ≤ n) (hq : 1 ≤ q) :
    d 1 q n = w n ∧ dPlus 1 q n = wPlus n := by
  have hu : 1 < n*q := hn.trans (by simpa using Nat.mul_le_mul_left n hq)
  have he : smaller 1 q n = 1 := min_eq_left (by omega)
  have h₁ := minimum_upper hn (show 1 ≤ 1 from le_rfl) hu
  have h₂ := minimum_nonneg_upper hn (show 1 ≤ 1 from le_rfl) hu
  rw [he,one_mul] at h₁ h₂
  obtain ⟨T,ht⟩ := d_realized hn le_rfl hu
  obtain ⟨P,hp,hP⟩ := dPlus_realized hn le_rfl hu
  refine ⟨le_antisymm h₁ ?_,le_antisymm h₂ ?_⟩
  · exact Nat.sInf_le (s:={E : ℕ | ∃ X Y : Mat E ℂ, exactTrace X Y n})
      ⟨T 0,T 1,ht.dicke hq⟩
  exact wPlus_le (hp 0) (hp 1) (hP.dicke hq)

end WState.Weight
