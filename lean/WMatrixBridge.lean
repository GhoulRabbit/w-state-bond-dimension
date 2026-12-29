import WSingular

/-! A concrete square-matrix interface. The general obstruction can
be used by testing list products one at a time, without proving
anything about the linear span. -/
noncomputable section
namespace WState.Matrices
open Module
variable {D j m n : ℕ}
abbrev Mat (D : ℕ) := Matrix (Fin D) (Fin D) ℂ
abbrev Space (D : ℕ) := Fin D → ℂ
abbrev asEnd : Mat D ≃ₐ[ℂ] (End ℂ (Space D)) := Matrix.toLinAlgEquiv'

theorem trace_asEnd (A : Mat D) : LinearMap.trace ℂ (Space D) (asEnd A) = A.trace := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin D)),
    LinearMap.toMatrix_eq_toMatrix']
  exact congrArg Matrix.trace (Matrix.toMatrix'_mulVecLin A)

theorem dimension (D : ℕ) : finrank ℂ (Space D) = D := by simp [Space]

variable {A B : Mat D} {S : Set (Mat D)} {L : List (Mat D)}

def valid (A : Mat D) (S : Set (Mat D)) (L : List (Mat D)) : Prop :=
  (∀ X ∈ L, X = A ∨ X ∈ S) ∧ ∃ X ∈ L, X ∈ S

theorem asEnd_valid (h : valid A S L) :
    IsMarked (asEnd A) (asEnd '' S) (L.map asEnd) := by
  constructor
  · intro Y hY
    obtain ⟨X,hX,rfl⟩ := List.mem_map.mp hY
    rcases h.1 X hX with rfl|hs
    · exact Or.inl rfl
    exact Or.inr ⟨X,hs,rfl⟩
  obtain ⟨X,hX,hS⟩ := h.2
  exact ⟨asEnd X,List.mem_map.mpr ⟨X,hX,rfl⟩,X,hS,rfl⟩

theorem inverse_valid {l : List (End ℂ (Space D))}
    (h : IsMarked (asEnd A) (asEnd '' S) l) : valid A S (l.map asEnd.symm) := by
  constructor
  · intro Y hY
    obtain ⟨X,hX,rfl⟩ := List.mem_map.mp hY
    rcases h.1 X hX with rfl|⟨Z,hZ,rfl⟩
    · exact Or.inl (asEnd.symm_apply_apply _)
    exact Or.inr (by simpa only [AlgEquiv.symm_apply_apply] using hZ)
  obtain ⟨X,hX,Z,hZ,rfl⟩ := h.2
  exact ⟨Z,List.mem_map.mpr ⟨_,hX,asEnd.symm_apply_apply Z⟩,hZ⟩

theorem asEnd_prod (L : List (Mat D)) :
    (L.map asEnd).prod = asEnd L.prod := by
  induction L with
  | nil => simp
  | cons X L ih => simp only [List.map_cons,List.prod_cons,map_mul,ih]

theorem inverse_prod (L : List (End ℂ (Space D))) :
    asEnd (L.map asEnd.symm).prod = L.prod := by
  induction L with
  | nil => simp
  | cons X L ih =>
    rw [List.map_cons,List.prod_cons,map_mul,AlgEquiv.apply_symm_apply,ih,List.prod_cons]

theorem isolated (hL : valid A S L) (hne : (L.prod * A^m).trace ≠ 0)
    (hz : ∀ T : List (Mat D), T.length = m → valid A S T → (L.prod * T.prod).trace = 0) :
    m < D * WState.rank (asEnd A) + nu (asEnd A) ∧
      D * WState.rank (asEnd A) + nu (asEnd A) ≤ D^2 := by
  have hh : Isolated (asEnd A) (asEnd '' S) (asEnd L.prod) m := by
    constructor
    · rwa [← map_pow,← map_mul,trace_asEnd]
    intro X hX
    induction hX using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨l,hl,hm,rfl⟩ := hY
      have he := hz (l.map asEnd.symm) (by simpa using hl) (inverse_valid hm)
      rw [← inverse_prod l,← map_mul,trace_asEnd]
      exact he
    | zero => rw [mul_zero,map_zero]
    | add x y _ _ hx hy => rw [mul_add,map_add,hx,hy,add_zero]
    | smul c x _ hx => rw [mul_smul_comm,map_smul,hx,smul_zero]
  have hM := mark_mem _ (asEnd_valid hL)
  rw [asEnd_prod] at hM
  have he := isolated_bound hM hh
  have hg := numerical_bound (nu_bound (asEnd A))
  rw [dimension] at he hg
  exact ⟨he,hg⟩

def product (A B : Mat D) (l : List Bool) :=
  (l.map (fun b => if b then B else A)).prod

def represents (A B : Mat D) (n : ℕ) : Prop :=
  ∀ l : List Bool, l.length = n → 0 < l.count true →
    (product A B l).trace = if l.count true = 1 then 1 else 0

theorem asEnd_product (A B : Mat D) (l : List Bool) :
    asEnd (product A B l) = word (asEnd A) (asEnd B) l := by
  induction l with
  | nil => simp [product]
  | cons b l ih =>
    cases b <;> simp only [product,List.map_cons,List.prod_cons,Bool.false_eq_true,
      ite_true,ite_false,map_mul,word_false,word_true] at ih ⊢ <;> rw [ih]

theorem represents_iff : represents A B n ↔ Represents (asEnd A) (asEnd B) n := by
  unfold represents Represents
  simp only [← asEnd_product,trace_asEnd]

theorem singular (h : represents A B n) (ha : ¬ IsUnit A) :
    n ≤ D * WState.rank (asEnd A) + nu (asEnd A) ∧
    D * WState.rank (asEnd A) + nu (asEnd A) ≤ D*(D-1)+1 := by
  have hu : ¬ IsUnit (asEnd A) := by
    intro he
    exact ha (by simpa only [AlgEquiv.symm_apply_apply] using he.map asEnd.symm)
  have hb := (represents_iff.mp h).bound
  have hs := singular_bound hu
  rw [dimension] at hb hs
  exact ⟨hb,hs⟩

end WState.Matrices
