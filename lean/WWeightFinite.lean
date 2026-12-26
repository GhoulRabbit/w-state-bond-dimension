import WWeightTheorem

/-! Identical minima for the literal finite alphabet. Extending by
zero outside 0,...,q also extends nonnegativity. -/
noncomputable section
namespace WState.Weight
open CycleMatrices
variable {R : Type*} [Semiring R] {n k q D : ℕ}

def FiniteExact (T : Fin (q+1) → Mat D R) (k n : ℕ) : Prop :=
  ∀ l : List (Fin (q+1)), l.length = n →
    Matrix.trace (l.map T).prod = if (l.map Fin.val).sum = k then 1 else 0

def extend (T : Fin (q+1) → Mat D R) (j : ℕ) : Mat D R :=
  if h : j < q+1 then T ⟨j,h⟩ else 0

theorem Exact.finite {T : ℕ → Mat D R} (h : Exact T q k n) :
    FiniteExact (fun i : Fin (q+1) => T i.val) k n := by
  intro l hl
  have hh : legal q (l.map Fin.val) := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact Nat.le_of_lt_succ i.isLt
  simpa only [List.map_map,Function.comp_def] using h _ ((List.length_map _).trans hl) hh

theorem label_list {l : List ℕ} (h : legal q l) :
    ∃ b : List (Fin (q+1)), b.map Fin.val = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons i l ih =>
    obtain ⟨b,rfl⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    exact ⟨⟨i,Nat.lt_succ_of_le (h i (List.mem_cons_self ..))⟩::b,rfl⟩

theorem FiniteExact.natural {T : Fin (q+1) → Mat D R} (h : FiniteExact T k n) :
    Exact (extend T) q k n := by
  intro l hl hq
  obtain ⟨b,rfl⟩ := label_list hq
  rw [List.length_map] at hl
  have hh : extend T ∘ Fin.val = T := by
    funext i
    simp [Function.comp_def,extend,i.isLt]
  rw [List.map_map,hh]
  exact h b hl

theorem extend_nn {T : Fin (q+1) → Mat D ℝ} (ht : ∀ j, NN (T j)) (i : ℕ) :
    NN (extend T i) := by
  unfold extend
  split
  · exact ht _
  intro a b
  exact le_rfl

def finiteD (k q n : ℕ) :=
  sInf {D : ℕ | ∃ T : Fin (q+1) → Mat D ℂ, FiniteExact T k n}
def finitePlus (k q n : ℕ) :=
  sInf {D : ℕ | ∃ T : Fin (q+1) → Mat D ℝ, (∀ i, NN (T i)) ∧ FiniteExact T k n}

theorem finite_minima (k q n : ℕ) :
    finiteD k q n = d k q n ∧ finitePlus k q n = dPlus k q n := by
  constructor
  · unfold finiteD d
    apply congrArg sInf
    ext D
    constructor
    · rintro ⟨T,hT⟩
      exact ⟨_,hT.natural⟩
    rintro ⟨T,hT⟩
    exact ⟨_,hT.finite⟩
  unfold finitePlus dPlus
  apply congrArg sInf
  ext D
  constructor
  · rintro ⟨T,ht,hT⟩
    exact ⟨_,extend_nn ht,hT.natural⟩
  rintro ⟨T,ht,hT⟩
  exact ⟨_,fun _ => ht _,hT.finite⟩

theorem finite_bounds (hn : 2 ≤ n) (hq : 1 ≤ q) (hk : 1 ≤ k) (hu : k < n*q) :
    Real.sqrt ((n:ℝ) - ⌈(smaller k q n : ℝ)/q⌉₊ + 1) ≤ finiteD k q n ∧
    finiteD k q n ≤ smaller k q n * w n ∧
    finiteD k q n ≤ finitePlus k q n ∧
    finitePlus k q n ≤ smaller k q n * wPlus n := by
  rw [(finite_minima k q n).1,(finite_minima k q n).2]
  exact weight hn hq hk hu

end WState.Weight
