import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Complex.Module

/-! Actual words and their spans. A mark is a choice of a letter
from S. The distinguished matrix A is allowed to lie in S as well. -/
noncomputable section
namespace WState
open Module
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def IsMarked (A : End ℂ V) (S : Set (End ℂ V)) (L : List (End ℂ V)) : Prop :=
  (∀ X ∈ L, X = A ∨ X ∈ S) ∧ ∃ X ∈ L, X ∈ S

def marked (A : End ℂ V) (S : Set (End ℂ V)) (j : ℕ) : Submodule ℂ (End ℂ V) :=
  Submodule.span ℂ {X | ∃ L : List (End ℂ V), L.length = j ∧ IsMarked A S L ∧ L.prod = X}

def word (A B : End ℂ V) (l : List Bool) : End ℂ V :=
  (l.map (fun b => if b then B else A)).prod

def Represents (A B : End ℂ V) (n : ℕ) : Prop :=
  ∀ l : List Bool, l.length = n → 0 < l.count true →
    LinearMap.trace ℂ V (word A B l) = if l.count true = 1 then 1 else 0

def Isolated (A : End ℂ V) (S : Set (End ℂ V)) (M : End ℂ V) (m : ℕ) : Prop :=
  LinearMap.trace ℂ V (M * A^m) ≠ 0 ∧
    ∀ X ∈ marked A S m, LinearMap.trace ℂ V (M * X) = 0

@[simp] theorem word_nil (A B : End ℂ V) : word A B [] = 1 := rfl

@[simp] theorem word_false (A B : End ℂ V) (l : List Bool) :
    word A B (false :: l) = A * word A B l := rfl

@[simp] theorem word_true (A B : End ℂ V) (l : List Bool) :
    word A B (true :: l) = B * word A B l := rfl

@[simp] theorem word_append (A B : End ℂ V) (l t : List Bool) :
    word A B (l ++ t) = word A B l * word A B t := by
  simp only [word,List.map_append,List.prod_append]

end WState
