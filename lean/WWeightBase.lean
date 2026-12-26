import WMatrixBridge
import WCycleUpper

/-! A weight representation uses an alphabet 0,...,q. The values
of the given matrix family outside this interval are immaterial. -/
noncomputable section
namespace WState.Weight
open CycleMatrices
variable {D n k q m : ℕ} {R : Type*} [Semiring R]

def legal (q : ℕ) (l : List ℕ) : Prop := ∀ i ∈ l, i ≤ q

def Exact (T : ℕ → Mat D R) (q k n : ℕ) : Prop :=
  ∀ l : List ℕ, l.length = n → legal q l →
    Matrix.trace (l.map T).prod = if l.sum = k then 1 else 0

def smaller (k q n : ℕ) := min k (n*q-k)

def sites (k q : ℕ) := (k+q-1)/q

theorem sites_le (hq : 0 < q) : sites k q ≤ m ↔ k ≤ m*q := by
  rw [sites,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hq,Nat.succ_mul]
  omega

theorem sites_one (k : ℕ) : sites k 1 = k := by simp [sites]

theorem smaller_pos (hk : 1 ≤ k) (hn : k < n*q) : 0 < smaller k q n :=
  lt_min hk (Nat.sub_pos_of_lt hn)

theorem fill (h : k ≤ m*q) : ∃ l : List ℕ, l.length = m ∧ legal q l ∧ l.sum = k := by
  induction m generalizing k with
  | zero =>
    rw [zero_mul] at h
    exact ⟨[],rfl,by simp [legal],by simp [Nat.eq_zero_of_le_zero h]⟩
  | succ m ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨l,hl,hq,hk⟩ := ih (k:=k-q) (by omega)
    refine ⟨min k q :: l,by simp [hl],?_,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact min_le_right _ _
      exact hq i hi
    rw [List.sum_cons,hk]
    omega

theorem rev_sum {l : List ℕ} (h : legal q l) :
    (l.map (q-·)).sum + l.sum = l.length * q := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hi := h i (List.mem_cons_self ..)
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

def reverse (q : ℕ) (T : ℕ → Mat D R) (i : ℕ) := T (q-i)

theorem Exact.reverse {T : ℕ → Mat D R} (h : Exact T q k n) (hk : k ≤ n*q) :
    Exact (Weight.reverse q T) q (n*q-k) n := by
  intro l hl hq
  have hg := rev_sum hq
  rw [hl] at hg
  have hu : legal q (l.map (q-·)) := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact Nat.sub_le _ _
  have he := h _ ((List.length_map _).trans hl) hu
  simp only [List.map_map,show (l.map (q-·)).sum = k ↔ l.sum = n*q-k by omega] at he
  exact he

theorem choose_small {T : ℕ → Mat D R} (h : Exact T q k n) (hk : k ≤ n*q) :
    ∃ U : ℕ → Mat D R, Exact U q (smaller k q n) n := by
  by_cases hl : k ≤ n*q-k
  · exact ⟨T,by rwa [smaller,min_eq_left hl]⟩
  exact ⟨reverse q T,by rw [smaller,min_eq_right (by omega)]; exact h.reverse hk⟩

theorem use_small {T : ℕ → Mat D R} (h : Exact T q (smaller k q n) n) (hk : k ≤ n*q) :
    ∃ U : ℕ → Mat D R, Exact U q k n ∧ (U = T ∨ U = reverse q T) := by
  by_cases hl : k ≤ n*q-k
  · rw [smaller,min_eq_left hl] at h
    exact ⟨T,h,Or.inl rfl⟩
  rw [smaller,min_eq_right (by omega)] at h
  have he := h.reverse (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hk] at he
  exact ⟨reverse q T,he,Or.inr rfl⟩

end WState.Weight
