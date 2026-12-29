import WWeightShift

/-! Evaluate the weighted matrices by tracking an already chosen
binary prefix. Once a mark has occurred only the pure jump term
can survive. Before the first mark, the surviving contribution equals
the remaining label sum divided by the target. -/
noncomputable section
namespace WState.Weight
open Matrix CycleMatrices
open scoped Kronecker
variable {R : Type*} [Field R] {D n k : ℕ} {A B : Mat D R}

def layer (A B : Mat D R) (k j : ℕ) :
    Matrix (Fin D × Fin k) (Fin D × Fin k) R :=
  A ⊗ₖ jump k j + B ⊗ₖ reset k j

def pending (A B : Mat D R) (b : List Bool) (U : Mat k R) (l : List ℕ) : R :=
  Matrix.trace ((product A B b ⊗ₖ U) * (l.map (layer A B k)).prod)

theorem concat_false (A B : Mat D R) (b : List Bool) :
    product A B (b ++ [false]) = product A B b * A := by
  simp [product]

theorem concat_true (A B : Mat D R) (b : List Bool) :
    product A B (b ++ [true]) = product A B b * B := by
  simp [product]

theorem pending_cons (A B : Mat D R) (b : List Bool) (U : Mat k R) (j : ℕ) (l : List ℕ) :
    pending A B b U (j::l) =
      pending A B (b ++ [false]) (U * jump k j) l +
      pending A B (b ++ [true]) (U * reset k j) l := by
  unfold pending
  rw [List.map_cons,List.prod_cons,← Matrix.mul_assoc,layer,Matrix.mul_add,
    ← mul_kronecker_mul,← mul_kronecker_mul,Matrix.add_mul,Matrix.trace_add,
    concat_false,concat_true]

theorem positive_prefix (h : exactTrace A B n) (b : List Bool) (U : Mat k R)
    (l : List ℕ) (hn : b.length + l.length = n) (hc : 0 < b.count true) :
    pending A B b U l = if b.count true = 1 then Matrix.trace (U * jump k l.sum) else 0 := by
  induction l generalizing b U with
  | nil =>
    rw [List.length_nil,add_zero] at hn
    rw [pending,List.map_nil,List.prod_nil,Matrix.mul_one,trace_kronecker,h b hn,
      List.sum_nil,jump_zero,Matrix.mul_one]
    split <;> simp
  | cons j l ih =>
    rw [List.length_cons] at hn
    have hc₀ : (b ++ [false]).count true = b.count true := by simp
    have hc₁ : (b ++ [true]).count true = b.count true+1 := by simp
    rw [pending_cons,ih _ _ (by simp; omega) (by omega),
      ih _ _ (by simp; omega) (by omega),hc₀,hc₁,
      ite_eq_right (by omega : b.count true+1 ≠ 1),add_zero,List.sum_cons,
      Matrix.mul_assoc,jump_mul]

theorem empty_prefix (h : exactTrace A B n) (hk : 0 < k) (b : List Bool)
    (s : ℕ) (l : List ℕ) (hn : b.length + l.length = n) (hc : b.count true = 0) :
    pending A B b (jump k s) l = if s+l.sum=k then (l.sum:R)/k else 0 := by
  induction l generalizing b s with
  | nil =>
    rw [List.length_nil,add_zero] at hn
    rw [pending,List.map_nil,List.prod_nil,Matrix.mul_one,trace_kronecker,h b hn]
    simp [hc]
  | cons j l ih =>
    rw [List.length_cons] at hn
    have hc₀ : (b ++ [false]).count true = 0 := by simp [hc]
    have hc₁ : (b ++ [true]).count true = 1 := by simp [hc]
    rw [pending_cons,jump_mul,ih _ _ (by simp; omega) hc₀,
      positive_prefix h _ _ _ (by simp; omega) (by omega),ite_eq_left hc₁,turn_trace hk,
      List.sum_cons,Nat.add_assoc]
    split
    · rw [Nat.cast_add,add_div,add_comm]
    exact add_zero _

variable [CharZero R]

theorem layer_exact (h : exactTrace A B n) (hk : 0 < k) (l : List ℕ) (hn : l.length = n) :
    Matrix.trace (l.map (layer A B k)).prod = if l.sum = k then 1 else 0 := by
  have he := empty_prefix h hk [] 0 l (by simpa using hn) rfl
  have hp : (k:R) ≠ 0 := by exact_mod_cast hk.ne'
  have hh : product A B [] = 1 := rfl
  rw [pending,hh,jump_zero,one_kronecker_one,Matrix.one_mul,zero_add] at he
  rw [he]
  split
  · rename_i hsum
    rw [hsum,div_self hp]
  rfl

end WState.Weight
