import WOptPath

/-! Arithmetic optimization for the nonnegative representation problem. -/
namespace WState.Bounds

variable {n D p b q : ℕ}

/-- For a fixed period p, take as many full turns as the strict inequality
between the number of turns and the first return permits. -/
def periodCost (n p : ℕ) : ℕ := max p (n - p * ((n - 1) / (p + 1)))

/-- The exact change of variables, prior to minimizing over periods. -/
theorem admissible_turns (he : n = b + q * p) :
    q < b ↔ q * (p + 1) < n := by
  rw [he, mul_add, mul_one]
  omega

theorem periodCost_coin (hn : 1 ≤ n) (hp : 2 ≤ p) (hc : n.Coprime p) :
    Coin n (periodCost n p) := by
  let r := (n - 1) / (p + 1)
  let s := n - p * r
  have hr : r * (p + 1) ≤ n - 1 := Nat.div_mul_le_self _ _
  have hlt₀ : r * (p + 1) < n := hr.trans_lt (Nat.sub_lt hn (by decide))
  rw [mul_add, mul_one, mul_comm r p] at hr
  have hs : n = s + r * p := by
    rw [mul_comm r p]
    exact (Nat.sub_add_cancel ((Nat.le_add_right _ _).trans (hr.trans (Nat.sub_le _ _)))).symm
  have hcop : s.Coprime p := by
    rw [hs, Nat.coprime_add_mul_right_left] at hc
    exact hc
  have hlt : r < s := (admissible_turns hs).mpr hlt₀
  exact ⟨p,s,r,hp,le_max_left _ _,(Nat.zero_le _).trans_lt hlt,le_max_right _ _,hlt,hcop,hs⟩

theorem periodCost_le_of_turns (he : n = b + q * p) (hq : q < b) :
    periodCost n p ≤ max p b := by
  have ht := (admissible_turns he).mp hq
  have hq' : q ≤ (n - 1) / (p + 1) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < p + 1)).mpr
    omega
  have hmul := Nat.mul_le_mul_left p hq'
  rw [mul_comm p q] at hmul
  have hh : n - p * ((n - 1) / (p + 1)) ≤ b := by omega
  exact max_le_max le_rfl hh

theorem Coin.mono {E : ℕ} (h : Coin n D) (hDE : D ≤ E) : Coin n E := by
  obtain ⟨p,b,q,hp,hpD,hb,hbD,hq,hc,he⟩ := h
  exact ⟨p,b,q,hp,hpD.trans hDE,hb,hbD.trans hDE,hq,hc,he⟩

theorem Coin.periodCost_le (h : Coin n D) :
    ∃ p : ℕ, 2 ≤ p ∧ n.Coprime p ∧ periodCost n p ≤ D := by
  obtain ⟨p,b,q,hp,hpD,_,hbD,hq,hc,he⟩ := h
  refine ⟨p,hp,?_,(periodCost_le_of_turns he hq).trans (max_le hpD hbD)⟩
  rw [he, Nat.coprime_add_mul_right_left]
  exact hc

theorem coin_iff_periodCost (hn : 1 ≤ n) :
    Coin n D ↔ ∃ p : ℕ, 2 ≤ p ∧ n.Coprime p ∧ periodCost n p ≤ D := by
  refine ⟨Coin.periodCost_le, ?_⟩
  rintro ⟨p,hp,hc,hle⟩
  exact (periodCost_coin hn hp hc).mono hle

theorem dPlus_le_periodCost (hn : 1 ≤ n) (hp : 2 ≤ p) (hc : n.Coprime p) :
    dPlus n ≤ periodCost n p :=
  (periodCost_coin hn hp hc).dPlus_le

/-- A single witness at the minimum yields both equality and attainment. -/
theorem Coin.least (hn : 1 ≤ n) (h : Coin n (dPlus n)) :
    IsLeast {m : ℕ | ∃ p : ℕ, 2 ≤ p ∧ n.Coprime p ∧ m = periodCost n p} (dPlus n) := by
  obtain ⟨p,hp,hc,hcost⟩ := h.periodCost_le
  refine ⟨⟨p,hp,hc,le_antisymm (dPlus_le_periodCost hn hp hc) hcost⟩, ?_⟩
  rintro m ⟨r,hr,hcr,rfl⟩
  exact dPlus_le_periodCost hn hr hcr

end WState.Bounds
