import WCycleSmall

open Module Filter Topology
noncomputable section
namespace WState.Bounds

/-- Exact nonnegative matrix representation, over the real numbers. -/
def AdmitsNonnegative (n D : ℕ) : Prop :=
  ∃ A B : Matrix (Fin D) (Fin D) ℝ, (∀ i j, 0 ≤ A i j) ∧ (∀ i j, 0 ≤ B i j) ∧
    CycleMatrices.exactTrace A B n

def d (n : ℕ) : ℕ := sInf {D | AdmitsDimension n D}
def dPlus (n : ℕ) : ℕ := sInf {D | AdmitsNonnegative n D}

/-- The only input required from the obstruction argument. -/
def SharpBound : Prop :=
  ∀ {n D : ℕ}, 2 ≤ n → AdmitsDimension n D → n ≤ D * (D - 1) + 1

theorem complex_of_nonnegative {n D : ℕ} (h : AdmitsNonnegative n D) :
    AdmitsDimension n D := by
  obtain ⟨A,B,_,_,h⟩ := h
  have he : CycleMatrices.exactTrace (Complex.ofRealHom.mapMatrix A)
      (Complex.ofRealHom.mapMatrix B) n := by
    intro l hl
    rw [← CycleMatrices.trace_map, h l hl]
    split <;> simp
  exact ⟨_, _, he.full⟩

private theorem nonnegative_of_binary {n D : ℕ} {A B : End ℂ (Fin D → ℂ)}
    (ha : ZeroOne A) (hb : ZeroOne B) (he : FullRepresentation A B n) :
    AdmitsNonnegative n D := by
  obtain ⟨_,_,hx,hy,ht⟩ := CycleMatrices.nat_trace ha hb (CycleMatrices.matrix_trace he)
  obtain ⟨X,Y,hX,hY,hT⟩ := CycleMatrices.base_change ℝ hx hy ht
  refine ⟨X,Y,?_,?_,hT⟩
  · intro i j
    rcases hX i j with h | h <;> simp [h]
  · intro i j
    rcases hY i j with h | h <;> simp [h]

theorem at_own_dimension {n : ℕ} (hn : 2 ≤ n) : AdmitsNonnegative n n := by
  by_cases hn2 : n = 2
  · subst n
    refine ⟨!![0,0;1,0], !![0,1;0,0], ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num
    intro l hl
    rcases l with _ | ⟨x,l⟩
    · simp at hl
    rcases l with _ | ⟨y,l⟩
    · simp at hl
    rcases l with _ | ⟨z,l⟩
    · cases x <;> cases y <;> norm_num [CycleMatrices.product, Matrix.trace,
        Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, List.count_cons]
    · simp at hl
  have hp : 2 ≤ n - 1 := by omega
  have he : n - 1 + 1 = n := by omega
  have hc : n ≡ 1 [MOD n - 1] := by
    have hh := (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (n-1))).add_right 1
    rwa [zero_add, he] at hh
  have hg : n.Coprime (n - 1) := by
    have hh : (n - 1 + 1).Coprime (n - 1) := by
      rw [Nat.coprime_self_add_left]
      exact Nat.coprime_one_left _
    rwa [he] at hh
  have hhi : n < (n - 1 + 1) * (n - 1 + 1) := by
    rw [he]
    nlinarith
  obtain ⟨A,B,ha,hb,hf,_⟩ := cycle_representation hp (by decide : 1 ≤ 1) hc hg he.le hhi
  have h := nonnegative_of_binary ha hb hf
  rwa [he] at h

theorem d_witness {n : ℕ} (hn : 2 ≤ n) : AdmitsDimension n (d n) :=
  Nat.sInf_mem (s := {D | AdmitsDimension n D})
    ⟨n, complex_of_nonnegative (at_own_dimension hn)⟩

theorem dPlus_witness {n : ℕ} (hn : 2 ≤ n) : AdmitsNonnegative n (dPlus n) :=
  Nat.sInf_mem (s := {D | AdmitsNonnegative n D}) ⟨n, at_own_dimension hn⟩

theorem d_le {n D : ℕ} (h : AdmitsDimension n D) : d n ≤ D :=
  Nat.sInf_le (s := {D | AdmitsDimension n D}) h

theorem dPlus_le {n D : ℕ} (h : AdmitsNonnegative n D) : dPlus n ≤ D :=
  Nat.sInf_le (s := {D | AdmitsNonnegative n D}) h

theorem d_le_dPlus {n : ℕ} (hn : 2 ≤ n) : d n ≤ dPlus n :=
  d_le (complex_of_nonnegative (dPlus_witness hn))

/-- The all-length upper estimate does not use the obstruction. -/
theorem upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (dPlus n : ℝ) ≤ Real.sqrt n + (n : ℝ) ^ (1 / 4 + ε) := by
  filter_upwards [eventually_nonnegative_matrices hε] with n hn
  obtain ⟨D, _, hD, A, B, hA, hB, htr⟩ := hn
  have h : AdmitsNonnegative n D := ⟨A, B, hA, hB, htr⟩
  exact (Nat.cast_le.mpr (dPlus_le h)).trans hD

/-- Inversion of the sharp integral inequality, including the ceiling. -/
theorem lower (sharp : SharpBound) {n : ℕ} (hn : 2 ≤ n) :
    ⌈(1 + Real.sqrt (4 * (n : ℝ) - 3)) / 2⌉₊ ≤ d n ∧
    Real.sqrt n ≤ (d n : ℝ) := by
  have h := sharp hn (d_witness hn)
  have hd : 1 ≤ d n := by
    by_contra hh
    have hz : d n = 0 := by omega
    rw [hz, zero_mul] at h
    omega
  have h1 : (1 : ℝ) ≤ d n := by exact_mod_cast hd
  have hr : (n : ℝ) ≤ (d n : ℝ) * ↑(d n - 1) + 1 := by exact_mod_cast h
  rw [Nat.cast_sub hd, Nat.cast_one] at hr
  have hs : Real.sqrt (4 * (n : ℝ) - 3) ≤ 2 * d n - 1 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  exact ⟨Nat.ceil_le.mpr (by linarith),
    Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by nlinarith⟩⟩

/-- All three bounds hold simultaneously. -/
theorem bounds (sharp : SharpBound) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ⌈(1 + Real.sqrt (4 * (n : ℝ) - 3)) / 2⌉₊ ≤ d n ∧
      d n ≤ dPlus n ∧ (dPlus n : ℝ) ≤ Real.sqrt n + (n : ℝ) ^ (1 / 4 + ε) := by
  filter_upwards [eventually_ge_atTop 2, upper hε] with n hn he
  exact ⟨(lower sharp hn).1, d_le_dPlus hn, he⟩


/-- A squeeze argument with a single choice ε = 1/8 suffices for the limits. -/
private theorem limit_between (sharp : SharpBound) (f : ℕ → ℕ)
    (hf : ∀ n : ℕ, 2 ≤ n → d n ≤ f n ∧ f n ≤ dPlus n) :
    Tendsto (fun n : ℕ => (f n : ℝ) / Real.sqrt n) atTop (𝓝 1) := by
  have hsmall : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => 1 + (n : ℝ) ^ (-(1 / 8 : ℝ))) atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ))).add hsmall
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    apply (one_le_div (Real.sqrt_pos_of_pos hpos)).mpr
    exact (lower sharp hn).2.trans (Nat.cast_le.mpr (hf n hn).1)
  · filter_upwards [eventually_ge_atTop 2, upper (by norm_num : (0 : ℝ) < 1 / 8)] with n hn hu
    have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hs := Real.sqrt_pos_of_pos hpos
    calc
      (f n : ℝ) / Real.sqrt n ≤
          (Real.sqrt n + (n : ℝ) ^ (1 / 4 + 1 / 8 : ℝ)) / Real.sqrt n :=
        div_le_div_of_nonneg_right ((Nat.cast_le.mpr (hf n hn).2).trans hu) hs.le
      _ = 1 + (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
        rw [add_div, div_self hs.ne', Real.sqrt_eq_rpow, ← Real.rpow_sub hpos]
        norm_num

theorem limits (sharp : SharpBound) :
    Tendsto (fun n : ℕ => (d n : ℝ) / Real.sqrt n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (dPlus n : ℝ) / Real.sqrt n) atTop (𝓝 1) :=
  ⟨limit_between sharp d (fun _ h => ⟨le_rfl, d_le_dPlus h⟩),
   limit_between sharp dPlus (fun _ h => ⟨d_le_dPlus h, le_rfl⟩)⟩

private theorem d_min (sharp : SharpBound) {n D : ℕ} (hn : 2 ≤ n)
    (h : (D - 1) * (D - 1 - 1) + 1 < n) : D ≤ d n := by
  have hb := sharp hn (d_witness hn)
  by_contra hh
  have hD : d n ≤ D - 1 := by omega
  have hmul := Nat.mul_le_mul hD (Nat.sub_le_sub_right hD 1)
  omega

private theorem d_eq (sharp : SharpBound) {n D : ℕ} (hn : 2 ≤ n)
    (h : (D - 1) * (D - 1 - 1) + 1 < n) (hw : AdmitsDimension n D) :
    d n = D := le_antisymm (d_le hw) (d_min sharp hn h)

/-- The sharp obstruction fixes all small lengths except six. -/
theorem small_values (sharp : SharpBound) :
    d 2 = 2 ∧ d 3 = 2 ∧ d 4 = 3 ∧ d 5 = 3 ∧ 3 ≤ d 6 ∧ d 6 ≤ 4 ∧
      d 7 = 3 ∧ d 8 = 4 ∧ d 9 = 4 := by
  obtain ⟨h2,h3,h4,h5,h6,h7,h8,h9⟩ := small_upper
  exact ⟨d_eq sharp (by decide) (by decide) h2, d_eq sharp (by decide) (by decide) h3,
    d_eq sharp (by decide) (by decide) h4, d_eq sharp (by decide) (by decide) h5,
    d_min sharp (by decide) (by decide), d_le h6, d_eq sharp (by decide) (by decide) h7,
    d_eq sharp (by decide) (by decide) h8, d_eq sharp (by decide) (by decide) h9⟩

/-- The six-site exclusion is a separate input to the complete small table. -/
theorem table (sharp : SharpBound) (six : ¬ AdmitsDimension 6 3) :
    d 2 = 2 ∧ d 3 = 2 ∧ d 4 = 3 ∧ d 5 = 3 ∧ d 6 = 4 ∧
      d 7 = 3 ∧ d 8 = 4 ∧ d 9 = 4 := by
  obtain ⟨h2,h3,h4,h5,hl,hu,h7,h8,h9⟩ := small_values sharp
  have h6 : d 6 ≠ 3 := by
    intro he
    have h := d_witness (n := 6) (by decide)
    rw [he] at h
    exact six h
  exact ⟨h2,h3,h4,h5,by omega,h7,h8,h9⟩

theorem endpoint (sharp : SharpBound) {D : ℕ} (hD : 2 ≤ D) :
    d (D * (D - 1) + 1) = D := by
  obtain ⟨A,B,h,_⟩ := endpoint_exists hD
  have ht : (D - 1) * (D - 1 - 1) < D * (D - 1) := by
    have hle := Nat.mul_le_mul_left (D - 1) (Nat.sub_le (D - 1) 1)
    have hlt := Nat.mul_lt_mul_of_pos_right (show D - 1 < D by omega)
      (show 0 < D - 1 by omega)
    exact hle.trans_lt hlt
  exact d_eq sharp (by omega) (by omega) ⟨A,B,h⟩


/-- The endpoint is realized by real nonnegative matrices for D ≥ 3. -/
theorem nonnegative_endpoint_witness {D : ℕ} (hD : 3 ≤ D) :
    AdmitsNonnegative (D * (D - 1) + 1) D := by
  obtain ⟨A,B,ha,hb,hf,_⟩ := endpoint_zero_one hD
  exact nonnegative_of_binary ha hb hf

theorem nonnegative_endpoint (sharp : SharpBound) {D : ℕ} (hD : 3 ≤ D) :
    dPlus (D * (D - 1) + 1) = D := by
  have hn : 2 ≤ D * (D - 1) + 1 := by
    have hh : 0 < D * (D - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have h := d_le_dPlus hn
  rw [endpoint sharp (show 2 ≤ D by omega)] at h
  exact le_antisymm (dPlus_le (nonnegative_endpoint_witness hD)) h

/-- The maximum is taken over exact representations in a prescribed dimension. -/
theorem greatest_length (sharp : SharpBound) {D : ℕ} (hD : 2 ≤ D) :
    IsGreatest {n | AdmitsDimension n D} (D * (D - 1) + 1) := by
  obtain ⟨A,B,h,_⟩ := endpoint_exists hD
  refine ⟨⟨A,B,h⟩, ?_⟩
  intro n hn
  by_cases h2 : 2 ≤ n
  · exact sharp h2 hn
  · omega

theorem greatest_nonnegative_length (sharp : SharpBound) {D : ℕ} (hD : 3 ≤ D) :
    IsGreatest {n | AdmitsNonnegative n D} (D * (D - 1) + 1) := by
  refine ⟨nonnegative_endpoint_witness hD, ?_⟩
  intro n hn
  exact (greatest_length sharp (show 2 ≤ D by omega)).2 (complex_of_nonnegative hn)


/-- Maximal length under a dimension budget, exactly as stated for d(n). -/
theorem max_length (sharp : SharpBound) {D : ℕ} (hD : 2 ≤ D) :
    IsGreatest {n | d n ≤ D} (D * (D - 1) + 1) := by
  refine ⟨(endpoint sharp hD).le, ?_⟩
  intro n hn
  change d n ≤ D at hn
  by_cases h2 : 2 ≤ n
  · exact (sharp h2 (d_witness h2)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul hn (Nat.sub_le_sub_right hn 1)) 1)
  · omega

theorem max_nonnegative_length (sharp : SharpBound) {D : ℕ} (hD : 3 ≤ D) :
    IsGreatest {n | dPlus n ≤ D} (D * (D - 1) + 1) := by
  refine ⟨(nonnegative_endpoint sharp hD).le, ?_⟩
  intro n hn
  by_cases h2 : 2 ≤ n
  · exact (max_length sharp (show 2 ≤ D by omega)).2 ((d_le_dPlus h2).trans hn)
  · omega

end WState.Bounds
