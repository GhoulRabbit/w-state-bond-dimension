import WOptGapDensityBox

open scoped Finset
namespace WState.Bounds.Gap

/-- The code stores the square root, the shifted sum of factors, the
first shifted factor, and the leftover number of steps. -/
def codes (M U : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  Finset.range (M + 1) ×ˢ Finset.range 61 ×ˢ
    Finset.range (2 * U + 1) ×ˢ Finset.range (2 * U + 1)

def decode (U : ℕ) (c : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  let (m,v,u,w) := c
  (m + u - U) * (m + v + U - (u + 30)) + w

theorem encode {M U n m p q b : ℕ} (hm : m ≤ M) (hqb : q < b) (he : n = b + q * p)
    (hx : |(p : ℝ) + 1 - m| ≤ U)
    (hw : (b : ℝ) - q ≤ 2 * (U : ℝ))
    (hj : |(p : ℝ) + 1 + q - 2 * m| ≤ 30) :
    n ∈ (codes M U).image (decode U) := by
  rw [abs_le] at hx hj
  have h1 : m ≤ p + 1 + U := by
    have h : (m : ℝ) ≤ p + 1 + (U : ℝ) := by linarith
    exact_mod_cast h
  have h2 : p + 1 ≤ m + U := by
    have h : (p : ℝ) + 1 ≤ m + (U : ℝ) := by linarith
    exact_mod_cast h
  have h3 : b ≤ q + 2 * U := by
    have h : (b : ℝ) ≤ q + 2 * (U : ℝ) := by linarith
    exact_mod_cast h
  have h4 : 2 * m ≤ p + 1 + q + 30 := by
    have h : 2 * (m : ℝ) ≤ (p : ℝ) + 1 + q + 30 := by linarith
    exact_mod_cast h
  have h5 : p + 1 + q ≤ 2 * m + 30 := by
    have h : (p : ℝ) + 1 + q ≤ 2 * (m : ℝ) + 30 := by linarith
    exact_mod_cast h
  let u := p + 1 + U - m
  let v := p + 1 + q + 30 - 2 * m
  let w := b - q
  apply Finset.mem_image.mpr
  refine ⟨(m,v,u,w), ?_, ?_⟩
  · simp only [codes, Finset.mem_product, Finset.mem_range]
    unfold v u w
    exact ⟨by omega,by omega,by omega,by omega⟩
  · have hp : m + u - U = p + 1 := by unfold u; omega
    have hq : m + v + U - (u + 30) = q := by unfold v u; omega
    change (m + u - U) * (m + v + U - (u + 30)) + w = n
    rw [hp,hq,mul_comm, mul_add, mul_one]
    unfold w
    omega

noncomputable def width (N : ℕ) (s : ℝ) : ℕ := ⌈(N : ℝ) ^ s⌉₊ + 2

theorem small_error_mem {n D N : ℕ} {s : ℝ} (hn : 1 ≤ n) (hnN : n ≤ N)
    (hs : 0 ≤ s) (hs' : s ≤ 1 / 4)
    (h : Coin n D) (hD : (D : ℝ) - Real.sqrt n ≤ (n : ℝ) ^ s) :
    n ∈ (codes (Nat.sqrt N) (width N s)).image (decode (width N s)) := by
  obtain ⟨p,b,q,_,hpD,_,hbD,hqb,_,he⟩ := h
  have hm : (1 : ℝ) ≤ Nat.sqrt n := by
    exact_mod_cast (Nat.sqrt_pos.mpr hn : 1 ≤ Nat.sqrt n)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlo : (Nat.sqrt n : ℝ) ^ 2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  have hhi : (n : ℝ) ≤ ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' n).le
  have hu : Real.sqrt n ≤ (Nat.sqrt n : ℝ) + 1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hhi⟩
  have hB : (D : ℝ) ≤ (Nat.sqrt n : ℝ) + ((n : ℝ) ^ s + 1) := by linarith
  have hR := Real.one_le_rpow hn' hs
  obtain ⟨hx,hw,hj⟩ := bounded_shift hm hR (rpow_square_bound hn hs')
    (Nat.cast_nonneg p) (Nat.cast_nonneg q) (by exact_mod_cast hqb)
    ((Nat.cast_le.mpr hpD).trans hB) ((Nat.cast_le.mpr hbD).trans hB)
    (by exact_mod_cast he) hlo hhi
  have hU : (n : ℝ) ^ s + 2 ≤ width N s := by
    unfold width
    push_cast
    exact add_le_add_right ((Real.rpow_le_rpow (Nat.cast_nonneg n)
      (Nat.cast_le.mpr hnN) hs).trans (Nat.le_ceil _)) _
  exact encode (Nat.sqrt_le_sqrt hnN) hqb he (hx.trans hU) (by linarith) hj


noncomputable def exceptional (s : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun n => (dPlus n : ℝ) - Real.sqrt n ≤ (n : ℝ) ^ s)

theorem count_bound {M N : ℕ} (hM : 1 ≤ M)
    (h : ∀ n : ℕ, M ≤ n → Coin n (dPlus n))
    {s t : ℝ} (hst : s ≤ t) (ht : 0 ≤ t) (ht' : t ≤ 1 / 4) :
    (exceptional s N).card ≤ M + (Nat.sqrt N + 1) *
      (61 * ((2 * width N t + 1) * (2 * width N t + 1))) := by
  let S := codes (Nat.sqrt N) (width N t)
  have hsub : exceptional s N ⊆ Finset.range M ∪ S.image (decode (width N t)) := by
    intro n hn
    obtain ⟨hN,he⟩ := Finset.mem_filter.mp hn
    by_cases hnM : n < M
    · exact Finset.mem_union.mpr (.inl (Finset.mem_range.mpr hnM))
    have hm := le_of_not_gt hnM
    have hn1 := hM.trans hm
    have hst' := Real.rpow_le_rpow_of_exponent_le
      (show (1 : ℝ) ≤ n by exact_mod_cast hn1) hst
    exact Finset.mem_union.mpr (.inr (small_error_mem hn1 (Finset.mem_range.mp hN).le
      ht ht' (h n hm) (he.trans hst')))
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_range]
  apply Nat.add_le_add_left
  refine Finset.card_image_le.trans ?_
  simp only [S, codes, Finset.card_product, Finset.card_range, le_refl]

end WState.Bounds.Gap
