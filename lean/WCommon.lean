import WGeneric
import WDimension

/-! Given a family of letters, choose a single linear combination which
moves all the prescribed subspaces. We interpolate one witness at a time. -/
noncomputable section
namespace WState
open Module Filter
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
local notation "E" => End ℂ V
variable {A B X : End ℂ V} {S : Set (End ℂ V)} {m : ℕ}

def shifters (W : ℕ → Submodule ℂ E) : Submodule ℂ E where
  carrier := {X | ∀ j, ∀ Y ∈ W j, Y * X ∈ W (j+1) ∧ X * Y ∈ W (j+1)}
  zero_mem' := by intro j Y _; simp
  add_mem' := by
    intro R T hR hT j Y hY
    rw [mul_add, add_mul]
    exact ⟨(W _).add_mem (hR j Y hY).1 (hT j Y hY).1,
      (W _).add_mem (hR j Y hY).2 (hT j Y hY).2⟩
  smul_mem' := by
    intro t Z hZ j Y hY
    rw [mul_smul_comm, smul_mul_assoc]
    exact ⟨(W _).smul_mem t (hZ j Y hY).1, (W _).smul_mem t (hZ j Y hY).2⟩

theorem letter_shifts (h : X = A ∨ X ∈ S) : X ∈ shifters (marked A S) :=
  fun _ _ hy => ⟨marked_right hy h, marked_left h hy⟩

variable [FiniteDimensional ℂ V]
theorem common_escape (W : ℕ → Submodule ℂ E)
    (h0 : ∃ X ∈ shifters W, IsUnit X)
    (hw : ∀ j, 1 ≤ j → j ≤ m → ∃ X ∈ shifters W, IsUnit X ∧ escapes X (W j)) :
    ∃ X ∈ shifters W, IsUnit X ∧ ∀ j, 1 ≤ j → j ≤ m → escapes X (W j) := by
  letI : Infinite ℂ := Infinite.of_injective (fun k : ℕ => (k : ℂ)) Nat.cast_injective
  induction m with
  | zero =>
    obtain ⟨X,hX,h⟩ := h0
    exact ⟨X,hX,h,fun j hj hj' => by omega⟩
  | succ m ih =>
    obtain ⟨X,hX,hx,he⟩ := ih (fun j hj hj' => hw j hj (by omega))
    obtain ⟨Y,hY,hy,hf⟩ := hw (m+1) (by omega) le_rfl
    let Z := fun t : ℂ => X + t • (Y-X)
    have hp : Param Z := .add (.const X) (.step (.const (Y-X)))
    have hp0 : Z 0 = X := by simp [Z]
    have hp1 : Z 1 = Y := by simp [Z]
    have hu : IsUnit (Z 0) := hp0.symm ▸ hx
    have hlast := generic_escape hp (a:=1) (hp1.symm ▸ hy)
      (show escapes (Z 1) (W (m+1)) by rw [hp1]; exact hf)
    have hprev : ∀ᶠ t in cofinite, ∀ i : Fin (m+1), 1 ≤ i.val → escapes (Z t) (W i.val) := by
      refine eventually_all.mpr ?_
      intro i
      by_cases hi : 1 ≤ i.val
      · have hi' : escapes (Z 0) (W i.val) := by rw [hp0]; exact he i.val hi (by omega)
        exact (generic_escape hp hu hi').mono fun _ h _ => h
      exact Eventually.of_forall fun _ h => (hi h).elim
    obtain ⟨t,ht,hl,hs⟩ := ((generic_unit hp hu).and (hlast.and hprev)).exists
    refine ⟨Z t,(shifters W).add_mem hX ((shifters W).smul_mem _ ((shifters W).sub_mem hY hX)),
      ht,?_⟩
    intro j hj hj'
    by_cases h : j = m+1
    · exact h.symm ▸ hl
    exact hs ⟨j,by omega⟩ hj

theorem many_letter_bound (ha : IsUnit A)
    (hw : ∀ j, 1 ≤ j → j ≤ m → ∃ B ∈ S, ∃ t : ℂ,
      IsUnit (A+t • B) ∧ escapes (A+t • B) (marked A S j)) :
    m ≤ finrank ℂ V * (finrank ℂ V - 1) := by
  have h0 : A ∈ shifters (marked A S) := letter_shifts (Or.inl rfl)
  have h (j) (hj : 1 ≤ j) (hj' : j ≤ m) :
      ∃ X ∈ shifters (marked A S), IsUnit X ∧ escapes X (marked A S j) := by
    obtain ⟨B,hb,t,ht⟩ := hw j hj hj'
    exact ⟨_,(shifters (marked A S)).add_mem h0
      ((shifters (marked A S)).smul_mem t (letter_shifts (Or.inr hb))),ht⟩
  obtain ⟨X,hX,hx,he⟩ := common_escape (marked A S) ⟨A,h0,ha⟩ h
  have hlen := comm_length_bound (marked A S) hx (Nat.succ_pos m)
    (fun j Y hy => (hX j Y hy).1) (fun j Y hy => (hX j Y hy).2)
    (fun j hj hj' => he j hj (by omega))
  have := comm_kernel_bound X
  rw [Nat.mul_sub, Nat.mul_one]
  omega
end WState
