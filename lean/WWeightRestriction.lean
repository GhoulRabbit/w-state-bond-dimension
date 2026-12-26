import WWeightDicke

/-! Alphabet restrictions. An arithmetic progression of labels
realizes a smaller weight problem, with the same matrix dimension.
In particular one binary restriction realizes the entire W state
whenever the nearer endpoint is within one local weight. -/
noncomputable section
namespace WState.Weight
open CycleMatrices
variable {R : Type*} [Semiring R] {D n k q a b p r : ℕ}

def affine (a b j : ℕ) := a + b*j

theorem affine_sum (a b : ℕ) (l : List ℕ) :
    (l.map (affine a b)).sum = l.length*a + b*l.sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,List.sum_cons,
      Nat.succ_mul,Nat.mul_add,affine]
    omega

theorem Exact.restrict {T : ℕ → Mat D R} (h : Exact T q k n) (hb : 0 < b)
    (hq : a + b*p ≤ q) (hk : n*a+b*r=k) :
    Exact (T ∘ affine a b) p r n := by
  intro l hl hu
  have he : legal q (l.map (affine a b)) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left b (hu _ hi)) a).trans hq
  have ht := h _ ((List.length_map _).trans hl) he
  rw [List.map_map,affine_sum,hl,← hk] at ht
  have hh : n*a+b*l.sum = n*a+b*r ↔ l.sum=r := by
    rw [Nat.add_left_cancel_iff]
    exact ⟨fun hu => Nat.eq_of_mul_eq_mul_left hb hu,congrArg (fun x => b*x)⟩
  simpa only [hh] using ht

theorem affine_lower (hn : 2 ≤ n) (hk : 1 ≤ k) (hu : k < n*q)
    (hb : 0 < b) (hq : a + b*p ≤ q) (he : n*a+b*r=k) :
    d r p n ≤ d k q n ∧ dPlus r p n ≤ dPlus k q n := by
  obtain ⟨T,ht⟩ := d_realized hn hk hu
  obtain ⟨P,hp,hP⟩ := dPlus_realized hn hk hu
  exact ⟨d_le (ht.restrict hb hq he),
    dPlus_le (T:=P ∘ affine a b) (fun _ => hp _) (hP.restrict hb hq he)⟩

theorem boundary_lower (hn : 2 ≤ n) (hk : 1 ≤ k) (hu : k < n*q)
    (hs : smaller k q n ≤ q) :
    w n ≤ d k q n ∧ wPlus n ≤ dPlus k q n := by
  rw [← (one_minima hn (show 1 ≤ 1 from le_rfl)).1,
    ← (one_minima hn (show 1 ≤ 1 from le_rfl)).2]
  have base (i : ℕ) (hi : 1 ≤ i) (hi' : i < n*q) (hh : i ≤ q) :
      d 1 1 n ≤ d i q n ∧ dPlus 1 1 n ≤ dPlus i q n :=
    affine_lower hn hi hi' (a:=0) (b:=i) hi (by simpa using hh) (by simp)
  by_cases h₀ : k ≤ q
  · exact base k hk hu h₀
  have hh : n*q-k ≤ q := by unfold smaller at hs; omega
  have he := base (n*q-k) (by omega) (by omega) hh
  rwa [(reverse_minima hn hk hu).1,(reverse_minima hn hk hu).2] at he

end WState.Weight
