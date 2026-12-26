import WAction
import WTrace

/-! The trace obstruction works directly on the stable normalized
space. The two-sided shift is induced by the actual word A^m M. -/
noncomputable section
namespace WState
open Module
variable {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] {A M : End ℂ V}
    {S : Set (End ℂ V)} {s j m w : ℕ}

namespace Axis
variable (p : Axis A E)

def embed : End ℂ E →ₗ[ℂ] (E →ₗ[ℂ] V) where
  toFun Y := p.incl.comp Y
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem embed_apply (Y : End ℂ E) (v : E) : p.embed Y v = p.incl (Y v) := rfl

theorem compressed (M : End ℂ V) (Q : V →ₗ[ℂ] E) (hm : ∀ x, p.incl (Q x) = (A^m) x)
    (Y : End ℂ E) (k : ℕ) :
    p.embed ((Q.comp (M.comp p.incl)) * Y * p.l^k) =
      p.action (p.embed Y) k (A^m * M) := by
  ext v
  simp only [embed_apply,action_apply,Module.End.mul_apply,LinearMap.comp_apply,hm]

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ V]

theorem obstruction (he : p.space S s = p.space S (s+1))
    (hM : M ∈ marked A S j) (h : Isolated A S M (s+w))
    (R : V →ₗ[ℂ] E) (hr : ∀ x, p.incl (R x) = (A^w) x) : False := by
  let Q := (p.g^s).comp R
  have hq (x : V) : p.incl (Q x) = (A^(s+w)) x := by
    change p.incl ((p.g^s) (R x)) = _
    rw [← p.lift_pow,hr,pow_add,Module.End.mul_apply]
  let X := Q.comp (M.comp p.incl)
  let J := (p.space S s).comap p.embed
  have hm := marked_pad_left hM (s+w)
  let k := j + (s+w)
  have h₁ : X * p.l^k ∈ J := by
    change p.embed (X * p.l^k) ∈ p.space S s
    rw [← mul_one X,p.compressed M Q hq]
    exact p.act_incl he hm
  have hj : ∀ Y ∈ J, X * Y * p.l^k ∈ J := by
    intro Y hY
    change p.embed (X * Y * p.l^k) ∈ p.space S s
    rw [p.compressed M Q hq]
    exact p.act_marked he hm hY
  have ht : ∀ Y ∈ J, LinearMap.trace ℂ E (X * Y) = 0 := by
    intro Y hY
    obtain ⟨U,hU,hu⟩ : ∃ U ∈ marked A S s, p.normalize s U = p.embed Y := hY
    change LinearMap.trace ℂ E (Q.comp (M.comp (p.embed Y))) = 0
    rw [LinearMap.trace_comp_comm',← hu]
    have heq : (M.comp (p.normalize s U)).comp Q = M * (U * A^w) := by
      ext x
      change M (U (p.incl ((p.l^s) ((p.g^s) (R x))))) = M (U ((A^w) x))
      rw [p.lg_pow,hr]
    rw [heq]
    exact h.2 _ (marked_pad hU w)
  have hh := remove_trace J X (p.l^k) (p.l_unit.pow _) h₁ hj ht
  change LinearMap.trace ℂ E (Q.comp (M.comp p.incl)) = 0 at hh
  rw [LinearMap.trace_comp_comm'] at hh
  have heq : (M.comp p.incl).comp Q = M * A^(s+w) := by
    ext x
    change M (p.incl (Q x)) = _
    rw [hq]
    rfl
  exact h.1 (heq ▸ hh)

end Axis

variable [FiniteDimensional ℂ V]

theorem early (he : (core A).space S s = (core A).space S (s+1))
    (hM : M ∈ marked A S j) (h : Isolated A S M m) : m < s + nu A := by
  by_contra! hn
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_assoc] at h
  exact (core A).obstruction he hM h (ontoCore A (Nat.le_add_right (nu A) t))
    (ontoCore_apply A _)

theorem strict_growth (hM : M ∈ marked A S j) (h : Isolated A S M m)
    (hs : s + nu A ≤ m) : (core A).space S s < (core A).space S (s+1) :=
  lt_of_le_of_ne ((core A).inc _ _) fun he => (not_le_of_gt (early he hM h)) hs

theorem isolated_bound (hM : M ∈ marked A S j) (h : Isolated A S M m) :
    m < finrank ℂ V * rank A + nu A := by
  obtain ⟨s,hs,he⟩ := (core A).exists_constant S
  exact lt_of_lt_of_le (early he hM h) (Nat.add_le_add_right hs _)

end WState
