import WWeightBase

/-! A shortest positive prefix of prescribed weight isolates a
marked matrix word. Repeated or identical matrix values are allowed. -/
noncomputable section
namespace WState.Weight
open CycleMatrices
variable {n q k D : ℕ} {T : ℕ → Mat D ℂ}

def positiveLetters (T : ℕ → Mat D ℂ) (q : ℕ) :=
  T '' {i | 0 < i ∧ i ≤ q}

theorem has_positive {l : List ℕ} (h : 0 < l.sum) : ∃ j ∈ l, 0 < j := by
  induction l with
  | nil => simp at h
  | cons j l ih =>
    by_cases hj : 0 < j
    · exact ⟨j,List.mem_cons_self ..,hj⟩
    have ht : 0 < l.sum := by rw [List.sum_cons] at h; omega
    obtain ⟨i,hi,hp⟩ := ih ht
    exact ⟨i,List.mem_cons_of_mem _ hi,hp⟩

theorem positive_word {l : List ℕ} (hq : legal q l) (hk : 0 < l.sum) :
    Matrices.valid (T 0) (positiveLetters T q) (l.map T) := by
  constructor
  · intro Y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    by_cases he : i = 0
    · exact Or.inl (by rw [he])
    exact Or.inr ⟨i,⟨Nat.pos_of_ne_zero he,hq _ hi⟩,rfl⟩
  obtain ⟨j,hj,hp⟩ := has_positive hk
  exact ⟨T j,List.mem_map.mpr ⟨j,hj,rfl⟩,j,⟨hp,hq _ hj⟩,rfl⟩

theorem lift_letters {L : List (Mat D ℂ)}
    (h : ∀ X ∈ L, X = T 0 ∨ X ∈ positiveLetters T q) :
    ∃ l : List ℕ, l.map T = L ∧ legal q l := by
  induction L with
  | nil => exact ⟨[],rfl,by simp [legal]⟩
  | cons X L ih =>
    obtain ⟨l,rfl,hq⟩ := ih (fun Y hy => h Y (List.mem_cons_of_mem _ hy))
    have he : ∃ i ≤ q, T i = X := by
      rcases h X (List.mem_cons_self ..) with hx|⟨i,hi,rfl⟩
      · exact ⟨0,Nat.zero_le _,hx.symm⟩
      exact ⟨i,hi.2,rfl⟩
    obtain ⟨i,hi,rfl⟩ := he
    refine ⟨i::l,rfl,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact hi
    exact hq _ hj

theorem lift_marked {L : List (Mat D ℂ)}
    (h : Matrices.valid (T 0) (positiveLetters T q) L) :
    ∃ l : List ℕ, l.map T = L ∧ legal q l ∧ 0 < l.sum := by
  obtain ⟨hh,X,hX,i,hi,rfl⟩ := h
  obtain ⟨s,t,rfl⟩ := List.append_of_mem hX
  obtain ⟨a,rfl,ha⟩ := lift_letters (T:=T) (q:=q) (L:=s)
    (fun Y hy => hh Y (List.mem_append.mpr (Or.inl hy)))
  obtain ⟨b,rfl,hb⟩ := lift_letters (T:=T) (q:=q) (L:=t)
    (fun Y hy => hh Y (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hy))))
  refine ⟨a ++ i::b,by simp,?_,?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with hj|hj
    · exact ha _ hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact hi.2
    exact hb _ hj
  have hp := hi.1
  rw [List.sum_append,List.sum_cons]
  omega

theorem prefix_bound (h : Exact T q k n) (hk : 0 < k)
    {l : List ℕ} (hl : legal q l) (hs : l.sum = k) (hn : l.length ≤ n) :
    n-l.length+1 ≤ D^2 := by
  let m := n-l.length
  have ht := positive_word (T:=T) hl (hs.symm ▸ hk)
  have hne : Matrix.trace ((l.map T).prod * T 0 ^ m) ≠ 0 := by
    have he : legal q (l ++ List.replicate m 0) := by
      intro i hi
      rcases List.mem_append.mp hi with hi|hi
      · exact hl _ hi
      rw [(List.mem_replicate.mp hi).2]
      exact Nat.zero_le _
    have hh := h (l ++ List.replicate m 0)
      (by rw [List.length_append,List.length_replicate]; unfold m; omega) he
    rw [List.map_append,List.map_replicate,List.prod_append,List.prod_replicate] at hh
    rw [hh,List.sum_append,hs,List.sum_replicate]
    simp
  have hz (L : List (Mat D ℂ)) (hL : L.length=m)
      (hm : Matrices.valid (T 0) (positiveLetters T q) L) :
      Matrix.trace ((l.map T).prod * L.prod) = 0 := by
    obtain ⟨w,rfl,hw,hp⟩ := lift_marked hm
    rw [List.length_map] at hL
    have he : legal q (l ++ w) := by
      intro i hi
      exact (List.mem_append.mp hi).elim (hl _) (hw _)
    have hh := h _ (by rw [List.length_append,hL]; unfold m; omega) he
    rwa [List.map_append,List.prod_append,List.sum_append,ite_eq_right (by omega : l.sum+w.sum ≠ k)] at hh
  obtain ⟨hu,hb⟩ := Matrices.isolated ht hne hz
  exact (Nat.succ_le_of_lt hu).trans hb

theorem lower_direct (h : Exact T q k n) (hq : 0 < q) (hk : 0 < k) (hn : k ≤ n*q) :
    n-sites k q+1 ≤ D^2 := by
  have ht : k ≤ sites k q * q := (sites_le hq).mp le_rfl
  obtain ⟨l,hl,hm,hs⟩ := fill ht
  rw [← hl]
  exact prefix_bound h hk hm hs (hl.trans_le ((sites_le hq).mpr hn))

theorem lower (h : Exact T q k n) (hq : 0 < q) (hk : 1 ≤ k) (hn : k < n*q) :
    n-sites (smaller k q n) q+1 ≤ D^2 := by
  obtain ⟨U,hu⟩ := choose_small h hn.le
  exact lower_direct hu hq (smaller_pos hk hn) ((min_le_left _ _).trans hn.le)

end WState.Weight
