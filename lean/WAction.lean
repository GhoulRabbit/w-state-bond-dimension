import WNormalize

/-! A stabilized space is invariant under the normalized action of
every word, and contains the action of each marked word on inclusion. -/
noncomputable section
namespace WState.Axis
open Module
variable {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] {A M : End ℂ V}
    (p : Axis A E) {S : Set (End ℂ V)} {s j : ℕ}

def action (Y : E →ₗ[ℂ] V) (j : ℕ) : End ℂ V →ₗ[ℂ] (E →ₗ[ℂ] V) where
  toFun X := X.comp (Y.comp (p.l^j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem action_apply (Y : E →ₗ[ℂ] V) (j : ℕ) (X : End ℂ V) (v : E) :
    p.action Y j X v = X (Y ((p.l^j) v)) := rfl

theorem act_word (he : p.space S s = p.space S (s+1))
    {L : List (End ℂ V)} (hl : ∀ X ∈ L, X = A ∨ X ∈ S)
    {Y : E →ₗ[ℂ] V} (hY : Y ∈ p.space S s) :
    p.action Y L.length L.prod ∈ p.space S s := by
  induction L with
  | nil =>
    have h : p.action Y 0 1 = Y := by
      ext v
      simp only [action_apply,pow_zero,Module.End.one_apply]
    exact h.symm ▸ hY
  | cons X L ih =>
    have ht := ih fun Z hz => hl Z (List.mem_cons_of_mem _ hz)
    have hx := p.acted (hl X (List.mem_cons_self ..)) ht
    have hh : p.action Y (X :: L).length (X :: L).prod =
        p.act X (p.action Y L.length L.prod) := by
      ext v
      rw [List.prod_cons,List.length_cons,action_apply,act_apply,action_apply,
        Module.End.mul_apply,pow_succ,Module.End.mul_apply]
    rwa [hh,he]

theorem act_marked (he : p.space S s = p.space S (s+1))
    (hm : M ∈ marked A S j) {Y : E →ₗ[ℂ] V} (hY : Y ∈ p.space S s) :
    p.action Y j M ∈ p.space S s := by
  suffices marked A S j ≤ (p.space S s).comap (p.action Y j) from this hm
  apply Submodule.span_le.mpr
  rintro _ ⟨L,rfl,hl,rfl⟩
  exact p.act_word he hl.1 hY

theorem act_incl (he : p.space S s = p.space S (s+1))
    (hm : M ∈ marked A S j) :
    p.action p.incl j M ∈ p.space S s :=
  p.stabilized he j (p.norm_mem hm)

end WState.Axis
