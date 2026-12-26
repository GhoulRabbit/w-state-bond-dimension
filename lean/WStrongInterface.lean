import WMatrixBridge

/-! Trace tests with an arbitrary fixed boundary. -/
namespace WState.Matrices

def StrongTest : Prop :=
  ∀ {D m : ℕ} {A B C : Mat D} {S : Set (Mat D)},
    S.Finite → B ∈ S →
    (∃ L : List (Mat D), valid A S L ∧ L.prod = C * B) →
    (C * B * A^m).trace ≠ 0 →
    (∀ L : List (Mat D), L.length = m → valid A S L → (C * B * L.prod).trace = 0) →
    (∀ j k : ℕ, 1 ≤ j → j + k = m → ∀ L : List (Mat D), L.length = j →
      valid A S L → ∀ R ∈ S,
        (C * L.prod * R * A^k).trace = 0 ∧
        (C * R * L.prod * A^k).trace = 0 ∧
        (C * A * L.prod * A^k).trace = (C * L.prod * A^(k+1)).trace) →
    m ≤ D*(D-1)

end WState.Matrices
