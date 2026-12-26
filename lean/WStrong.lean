import WCommon
import WSeveral
import WTestExtension
import WWeightStrong
import WWeightTheorem

/-! Two independent tests along each one-letter pencil yield a sharp
length obstruction. This applies to every choice of positive weight. -/
noncomputable section
namespace WState
open Module

theorem several_bound {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {A M : End ℂ V} {S : Set (End ℂ V)} {l m : ℕ}
    (hs : S.Finite) (hM : M ∈ marked A S l) (h : Isolated A S M m)
    (hf : SecondTest A S m) :
    m ≤ finrank ℂ V * (finrank ℂ V - 1) := by
  by_contra! hn
  have ha : IsUnit A := by
    by_contra ha
    have := (isolated_bound hM h).trans_le (singular_bound ha)
    omega
  apply (not_le_of_gt hn)
  apply many_letter_bound (S:=S) ha
  intro j hj hj'
  obtain ⟨F,hw,ht⟩ := hf j hj hj'
  exact several_escape hs hM h ha hn hj hj' F hw ht

theorem Matrices.strong_test : Matrices.StrongTest :=
  Matrices.strong_reduction (fun hs hM h hf => several_bound hs hM h hf)

namespace Weight
variable {n k q D : ℕ} {T : ℕ → CycleMatrices.Mat D ℂ}

theorem length_bound (h : Exact T q k n) (hq : 1 ≤ q) (hk : 1 ≤ k) (hn : k < n*q) :
    n ≤ D*(D-1) + ⌈(smaller k q n : ℝ)/q⌉₊ := by
  rw [← sites_eq_ceil _ hq]
  exact Nat.sub_le_iff_le_add.mp (lower_strong Matrices.strong_test h hq hk hn)

theorem length_minimum (hn : 2 ≤ n) (hq : 1 ≤ q) (hk : 1 ≤ k) (hu : k < n*q) :
    n ≤ d k q n * (d k q n - 1) + ⌈(smaller k q n : ℝ)/q⌉₊ := by
  rw [← sites_eq_ceil _ hq]
  exact Nat.sub_le_iff_le_add.mp (minimum_lower_strong Matrices.strong_test hn hq hk hu)

theorem dicke_length (hn : 2 ≤ n) (hk : 1 ≤ k) (hu : k < n) :
    n ≤ d k 1 n * (d k 1 n - 1) + min k (n-k) :=
  Nat.sub_le_iff_le_add.mp (dicke_lower_strong Matrices.strong_test hn hk hu)
end Weight
end WState
