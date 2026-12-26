import WIsolation
import WMarkedBool

/-! Section 2. The general isolated-word theorem, its singular
improvement, and strict growth of the ordinary marked dimensions
whenever the vacuum matrix is invertible. -/
noncomputable section
namespace WState
open Module
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {A B M : End ℂ V} {S : Set (End ℂ V)} {j k m n : ℕ}

theorem nu_zero_iff (A : End ℂ V) : nu A = 0 ↔ IsUnit A := by
  constructor
  · intro hn
    have he := nu_eq A
    rw [hn,pow_zero,(LinearMap.isUnit_iff_ker_eq_bot _).mp isUnit_one] at he
    have hh := Module.End.ker_pow_le_ker_pow_finrank A 1
    rw [pow_one,← he] at hh
    exact (LinearMap.isUnit_iff_ker_eq_bot _).mpr (bot_unique hh)
  intro ha
  apply Nat.eq_zero_of_le_zero
  apply nu_le
  rw [pow_zero,(LinearMap.isUnit_iff_ker_eq_bot _).mp isUnit_one,(LinearMap.isUnit_iff_ker_eq_bot _).mp (ha.pow _)]

theorem nu_spec (A : End ℂ V) (j : ℕ) :
    nu A ≤ j ↔ ∀ x ∈ LinearMap.ker (A^finrank ℂ V), (A^j) x = 0 := by
  constructor
  · intro h x hx
    exact LinearMap.mem_ker.mp (show x ∈ LinearMap.ker (A^j) by
      rw [ker_stable A h]
      exact hx)
  intro h
  exact nu_le A (le_antisymm (Module.End.ker_pow_le_ker_pow_finrank A _)
    (fun x hx => LinearMap.mem_ker.mpr (h x hx)))

theorem numerical_bound {d r t : ℕ} (h : t + r ≤ d) :
    d*r + t ≤ d^2 := by
  cases d with
  | zero => have ht : t = 0 := by omega
            simp [ht]
  | succ d =>
    have hh := Nat.mul_le_mul_left d (show r ≤ d + 1 by omega)
    rw [pow_two,Nat.succ_mul,Nat.succ_mul]
    omega

theorem numerical_singular {d r t : ℕ} (h : t + r ≤ d) (ht : t ≠ 0) :
    d*r + t ≤ d*(d-1)+1 := by
  cases d with
  | zero => omega
  | succ d =>
    have hh := Nat.mul_le_mul_left d (show r ≤ d by omega)
    rw [Nat.succ_sub_one,Nat.succ_mul,Nat.succ_mul]
    omega

theorem lower {L : List (End ℂ V)} (hl : IsMarked A S L)
    (hne : LinearMap.trace ℂ V (L.prod * A^m) ≠ 0)
    (hz : ∀ U ∈ marked A S m, LinearMap.trace ℂ V (L.prod * U) = 0) :
    m < finrank ℂ V * rank A + nu A ∧
      finrank ℂ V * rank A + nu A ≤ (finrank ℂ V)^2 :=
  ⟨isolated_bound (mark_mem A hl) ⟨hne,hz⟩,numerical_bound (nu_bound A)⟩

theorem singular_bound (ha : ¬ IsUnit A) :
    finrank ℂ V * rank A + nu A ≤ finrank ℂ V * (finrank ℂ V - 1) + 1 :=
  numerical_singular (nu_bound A) (mt (nu_zero_iff A).mp ha)

theorem Represents.bound (h : Represents A B n) :
    n ≤ finrank ℂ V * rank A + nu A := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    exact isolated_bound (marked_one A (Set.mem_singleton B)) h.isolated

theorem Represents.singular (h : Represents A B n) (ha : ¬ IsUnit A) :
    n ≤ finrank ℂ V * (finrank ℂ V - 1) + 1 :=
  h.bound.trans (singular_bound ha)

theorem Represents.unit (h : Represents A B n)
    (hn : finrank ℂ V * (finrank ℂ V - 1) + 1 < n) : IsUnit A :=
  Classical.byContradiction fun ha => (not_le_of_gt hn) (h.singular ha)

theorem norm_injective (ha : IsUnit A) (j : ℕ) :
    Function.Injective ((core A).normalize j) := by
  intro X Y h
  apply LinearMap.ext
  intro v
  have hv : v ∈ eventual A := by
    unfold eventual
    rw [(LinearMap.isUnit_iff_range_eq_top _).mp (ha.pow _)]
    exact Submodule.mem_top
  let w : eventual A := ⟨v,hv⟩
  have he := DFunLike.congr_fun h (((core A).g^j) w)
  rw [Axis.normalize_apply,Axis.normalize_apply,Axis.lg_pow] at he
  exact he

theorem marked_rank_eq (ha : IsUnit A) (S : Set (End ℂ V)) (j : ℕ) :
    finrank ℂ (marked A S j) = finrank ℂ ((core A).space S j) :=
  ((marked A S j).equivMapOfInjective _ (norm_injective ha j)).finrank_eq

theorem marked_strict (ha : IsUnit A) (hM : M ∈ marked A S j)
    (h : Isolated A S M m) (hk : k ≤ m) :
    finrank ℂ (marked A S k) < finrank ℂ (marked A S (k+1)) := by
  rw [marked_rank_eq ha,marked_rank_eq ha]
  apply Submodule.finrank_lt_finrank_of_lt
  exact strict_growth hM h (by rwa [(nu_zero_iff A).mpr ha,add_zero])

theorem Represents.strict (h : Represents A B n) (ha : IsUnit A) (hk : k < n) :
    finrank ℂ (marked A {B} k) < finrank ℂ (marked A {B} (k+1)) := by
  cases n with
  | zero => omega
  | succ m =>
    exact marked_strict ha (marked_one A (Set.mem_singleton B)) h.isolated
      (Nat.le_of_lt_succ hk)

theorem Represents.growth (h : Represents A B n) (ha : IsUnit A) (hk : k ≤ n) :
    k ≤ finrank ℂ (marked A {B} k) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (h.strict ha hk))

end WState
