import WRange

/-! A short trace removal lemma. The invariant space need not be
an algebra. We recover a projection onto the eventual image of X
inside the space by pulling back the two-sided shift. -/
noncomputable section
namespace WState
open Module
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem lift_shift {J : Submodule ℂ V} (T : End ℂ V)
    (hT : ∀ z ∈ J, T z ∈ J) {x : V} (hx : T x ∈ J)
    {n : ℕ} (hn : finrank ℂ J ≤ n) :
    ∃ y ∈ J, (T^(n+1)) y = (T^(n+1)) x ∧ ∃ z, y = (T^(n+1)) z := by
  let R := T.restrict (p:=J) hT
  have hr (m : ℕ) (v : J) : ((R^m) v : V) = (T^m) (v : V) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply]
      exact congrArg T ih
  have hh : (R^n) ⟨T x,hx⟩ ∈ LinearMap.range (R^((n+1)+(n+1))) := by
    rw [range_late R (j:=n) (by omega) hn]
    exact ⟨_,rfl⟩
  obtain ⟨z,hz⟩ := hh
  have he := congrArg (fun v : J => (v : V)) hz
  dsimp only at he
  rw [hr,hr,pow_add,Module.End.mul_apply] at he
  refine ⟨(R^(n+1)) z, Subtype.property _, ?_, z, hr _ _⟩
  rw [hr,he,pow_succ,Module.End.mul_apply]

omit [FiniteDimensional ℂ V] in
def shift (X L : End ℂ V) : End ℂ (End ℂ V) where
  toFun Y := X * Y * L
  map_add' _ _ := by rw [mul_add,add_mul]
  map_smul' _ _ := by rw [mul_smul_comm,smul_mul_assoc]; rfl

omit [FiniteDimensional ℂ V] in
theorem shift_pow (X L Y : End ℂ V) (n : ℕ) :
    (shift X L ^ n) Y = X^n * Y * L^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,ih,pow_succ' X,pow_succ L]
    change X * (X^n * Y * L^n) * L = _
    simp only [mul_assoc]

omit [FiniteDimensional ℂ V] in
theorem defect_nil (X Y : End ℂ V) (n : ℕ)
    (h : Y * X^(n+1) = X^(n+1)) (hY : ∃ U, Y = X^(n+1) * U) :
    IsNilpotent ((1-Y) * X) := by
  have h₀ : (1-Y) * X^(n+1) = 0 := by rw [sub_mul,one_mul,h,sub_self]
  have hz (i : ℕ) : (1-Y) * X^i * Y = 0 := by
    obtain ⟨U,hU⟩ := hY
    conv_lhs => rhs; rw [hU]
    rw [← mul_assoc,mul_assoc (1-Y) (X^i),← pow_add,add_comm i,
      pow_add,← mul_assoc,h₀,zero_mul,zero_mul]
  have hp (i : ℕ) : ((1-Y) * X)^(i+1) = (1-Y)*X^(i+1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,ih,← mul_assoc,mul_sub,mul_one,hz,sub_zero,pow_succ X (i+1),mul_assoc]
  exact ⟨n+1,(hp n).trans h₀⟩

theorem remove_trace (J : Submodule ℂ (End ℂ V)) (X L : End ℂ V)
    (hl : IsUnit L) (hx : X * L ∈ J) (hj : ∀ Y ∈ J, X * Y * L ∈ J)
    (ht : ∀ Y ∈ J, LinearMap.trace ℂ V (X * Y) = 0) :
    LinearMap.trace ℂ V X = 0 := by
  let n := finrank ℂ J + finrank ℂ V
  have h1 : shift X L 1 ∈ J := by
    change X * 1 * L ∈ J
    rwa [mul_one]
  obtain ⟨Y,hy,he,Z,hz⟩ := lift_shift (J:=J) (shift X L) hj h1 (n:=n)
    (Nat.le_add_right _ _)
  rw [shift_pow,shift_pow,mul_one] at he
  have he' := (hl.pow (n+1)).mul_right_cancel he
  rw [shift_pow,mul_assoc] at hz
  have hu : ∃ U, Y = X^(n+1) * U := ⟨_,hz⟩
  have hs := cancel_late X (d:=n+1) (by unfold n; omega) he' hu
  have hh := LinearMap.isNilpotent_trace_of_isNilpotent (defect_nil X Y n hs hu)
  rw [isNilpotent_iff_eq_zero,sub_mul,one_mul,map_sub,LinearMap.trace_mul_comm,
    ht Y hy,sub_zero] at hh
  exact hh

end WState
