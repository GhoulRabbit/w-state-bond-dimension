import WAxis
import WWords

/-! Monotonicity, recurrence and stabilization of the spaces of
normalized maps, retaining the whole output V. -/
noncomputable section
namespace WState.Axis
open Module
variable {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] {A X M : End ℂ V}
    (p : Axis A E) {S : Set (End ℂ V)} {j k : ℕ}

def normalize (j : ℕ) : End ℂ V →ₗ[ℂ] (E →ₗ[ℂ] V) where
  toFun X := X.comp (p.incl.comp (p.l^j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem normalize_apply (j : ℕ) (X : End ℂ V) (v : E) :
    p.normalize j X v = X (p.incl ((p.l^j) v)) := rfl

def act (X : End ℂ V) : End ℂ (E →ₗ[ℂ] V) where
  toFun Y := X.comp (Y.comp p.l)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem act_apply (X : End ℂ V) (Y : E →ₗ[ℂ] V) (v : E) :
    p.act X Y v = X (Y (p.l v)) := rfl

def space (S : Set (End ℂ V)) (j : ℕ) :=
  (marked A S j).map (p.normalize j)

theorem right_norm (j : ℕ) (X : End ℂ V) :
    p.normalize (j+1) (X*A) = p.normalize j X := by
  ext v
  rw [normalize_apply,normalize_apply,Module.End.mul_apply,p.intertwine,
    pow_succ',Module.End.mul_apply,p.gl_apply]

theorem left_norm (j : ℕ) (X Y : End ℂ V) :
    p.normalize (j+1) (X*Y) = p.act X (p.normalize j Y) := by
  ext v
  rw [normalize_apply,act_apply,normalize_apply,Module.End.mul_apply,
    pow_succ,Module.End.mul_apply]

theorem right_power (j : ℕ) (X : End ℂ V) :
    p.normalize (j+1) (X*A^j) = p.act X p.incl := by
  induction j with
  | zero => rw [pow_zero,mul_one]; ext; simp [normalize_apply,act_apply]
  | succ j ih => rw [pow_succ,← mul_assoc,right_norm,ih]

theorem norm_mem (h : M ∈ marked A S j) : p.normalize j M ∈ p.space S j :=
  ⟨M,h,rfl⟩

theorem inc (S : Set (End ℂ V)) (j : ℕ) : p.space S j ≤ p.space S (j+1) := by
  rintro _ ⟨M,hM,rfl⟩
  exact ⟨M*A,marked_right hM (Or.inl rfl),p.right_norm j M⟩

theorem monotone (S : Set (End ℂ V)) : Monotone (p.space S) :=
  monotone_nat_of_le_succ (p.inc S)

theorem acted (hX : X = A ∨ X ∈ S) {Y : E →ₗ[ℂ] V} (hY : Y ∈ p.space S j) :
    p.act X Y ∈ p.space S (j+1) := by
  obtain ⟨M,hM,rfl⟩ := hY
  exact ⟨_,marked_left hX hM,p.left_norm j X M⟩

theorem single (hX : X ∈ S) : p.act X p.incl ∈ p.space S 1 := by
  have h := p.norm_mem (marked_one A hX)
  rw [← p.right_power 0 X,pow_zero,mul_one]
  exact h

theorem stabilized (he : p.space S j = p.space S (j+1)) (k : ℕ) :
    p.space S k ≤ p.space S j := by
  induction k with
  | zero => exact p.monotone S (Nat.zero_le _)
  | succ k ih =>
    apply Submodule.map_le_iff_le_comap.mpr
    apply marked_step
    · intro X hX Y hY
      rw [Submodule.mem_comap,left_norm]
      exact he.symm ▸ p.acted hX (ih (p.norm_mem hY))
    intro X hX
    rw [Submodule.mem_comap,right_power]
    have hh : p.act X p.incl ∈ p.space S (j+1) :=
      p.monotone S (Nat.succ_le_succ (Nat.zero_le _)) (p.single hX)
    rwa [he]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]

theorem size_of_growth (h : ∀ k < j, p.space S k ≠ p.space S (k+1)) :
    j ≤ finrank ℂ (p.space S j) := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih fun k hk => h k (by omega))
      (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (p.inc S j) (h j (by omega)))))

theorem exists_constant (S : Set (End ℂ V)) :
    ∃ s ≤ finrank ℂ V * finrank ℂ E, p.space S s = p.space S (s+1) := by
  by_contra! h
  let d := finrank ℂ V * finrank ℂ E
  have hi := p.size_of_growth (S:=S) (j:=d+1) (fun k hk => h k (Nat.le_of_lt_succ hk))
  have he : finrank ℂ (E →ₗ[ℂ] V) = d := by
    rw [Module.finrank_linearMap, Nat.mul_comm]
  exact Nat.not_succ_le_self d (hi.trans ((Submodule.finrank_le _).trans_eq he))

end WState.Axis
