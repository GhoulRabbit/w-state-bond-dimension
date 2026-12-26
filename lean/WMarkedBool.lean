import WWords

/-! The one-excitation trace condition supplies the isolation
functional on the full length-m marked span, including repetitions. -/
noncomputable section
namespace WState
open Module
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A B X : End ℂ V} {j m n : ℕ}

theorem marked_bits {L : List (End ℂ V)} (h : IsMarked A {B} L) :
    ∃ l : List Bool, l.length = L.length ∧ 0 < l.count true ∧ word A B l = L.prod := by
  classical
  let f : End ℂ V → Bool := fun Y => decide (Y = B)
  refine ⟨L.map f,List.length_map _,?_,?_⟩
  · obtain ⟨Y,hY,hB⟩ := h.2
    have hY' : Y = B := hB
    exact List.count_pos_iff.mpr (List.mem_map.mpr ⟨Y,hY,by simp [f,hY']⟩)
  unfold word
  rw [List.map_map]
  apply congrArg List.prod
  conv_rhs => rw [← List.map_id L]
  apply List.map_congr_left
  intro Y hY
  simp only [Function.comp_apply,f,decide_eq_true_eq]
  split
  · exact Eq.symm ‹_›
  next he => exact ((h.1 Y hY).resolve_right he).symm

theorem word_false_pow (A B : End ℂ V) (j : ℕ) :
    word A B (List.replicate j false) = A^j := by
  simp [word,List.map_replicate]

theorem Represents.one (h : Represents A B (m+1)) :
    LinearMap.trace ℂ V (B * A^m) = 1 := by
  have hh := h (true :: List.replicate m false) (by simp) (by simp)
  have he : (List.replicate m false).count true = 0 := by
    clear h hh
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ,ih]
  simpa [word_false_pow,he] using hh

theorem Represents.zero (h : Represents A B (m+1)) (hX : X ∈ marked A {B} m) :
    LinearMap.trace ℂ V (B * X) = 0 := by
  induction hX using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨L,hl,hm,rfl⟩ := hY
    obtain ⟨l,hj,hc,he⟩ := marked_bits hm
    have hh := h (true :: l) (by simp [hj,hl]) (by simp)
    have hne : l.count true ≠ 0 := Nat.ne_of_gt hc
    simpa [he,hne] using hh
  | zero => rw [mul_zero,map_zero]
  | add x y _ _ hx hy => rw [mul_add,map_add,hx,hy,add_zero]
  | smul c x _ hx => rw [mul_smul_comm,map_smul,hx,smul_zero]

theorem Represents.isolated (h : Represents A B (m+1)) : Isolated A {B} B m :=
  ⟨by rw [h.one]; exact one_ne_zero, fun _ hX => h.zero hX⟩

theorem Isolated.separate {S : Set (End ℂ V)} (h : Isolated A S B m)
    (hj : j ≤ m) : A^j ∉ marked A S j := by
  intro he
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  apply h.1
  rw [pow_add]
  exact h.2 _ (marked_pad he k)

theorem Represents.separate (h : Represents A B (m+1)) (hj : j ≤ m) :
    A^j ∉ marked A {B} j := h.isolated.separate hj

end WState
