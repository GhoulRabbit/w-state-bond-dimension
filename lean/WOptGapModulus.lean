import WOptBase
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorization.Basic

namespace WState.Bounds.Gap

private theorem factorial_prime_le {p m : ℕ} (hp : p.Prime)
    (h : p ∣ m.factorial) : p ≤ m := by
  induction m with
  | zero => exact (hp.ne_one (Nat.eq_one_of_dvd_one h)).elim
  | succ m ih =>
    rw [Nat.factorial_succ, hp.dvd_mul] at h
    exact h.elim (Nat.le_of_dvd (Nat.succ_pos _)) (fun h' => (ih h').trans (Nat.le_succ _))

/-- Halving the cutoff recursively and multiplying by the middle binomial
coefficient covers every prime without requiring a prime counting theorem. -/
private theorem prime_cover (N : ℕ) :
    ∃ P : ℕ, 1 ≤ P ∧ P ≤ 2 ^ (3 * N) ∧ ∀ p : ℕ, p.Prime → p ≤ N → p ∣ P := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N ≤ 1
    · refine ⟨1,le_rfl, Nat.one_le_pow _ _ (by decide), ?_⟩
      intro p hp hpN
      have := hp.two_le
      omega
    let m := (N + 1) / 2
    have hm : m < N := by unfold m; omega
    obtain ⟨X,hX,hXu,hpX⟩ := ih m hm
    refine ⟨X * N.choose m, Nat.mul_pos hX (Nat.choose_pos hm.le), ?_, ?_⟩
    · have hpow : 3 * m + N ≤ 3 * N := by unfold m; omega
      refine (Nat.mul_le_mul hXu (Nat.choose_le_two_pow N m (by omega)).le).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) hpow
    · intro p hp hpN
      by_cases hp' : p ≤ m
      · exact dvd_mul_of_dvd_left (hpX p hp hp') _
      apply dvd_mul_of_dvd_right
      have hfac := Nat.dvd_factorial hp.pos hpN
      rw [← Nat.choose_mul_factorial_mul_factorial hm.le, hp.dvd_mul, hp.dvd_mul] at hfac
      rcases hfac with (hd | hd) | hd
      · exact hd
      · exact (hp' (factorial_prime_le hp hd)).elim
      · have := factorial_prime_le hp hd
        unfold m at *
        omega

private theorem small_dvd {H d P : ℕ} (hd : 0 < d) (hle : d ≤ 60 * H ^ 2)
    (hP : ∀ p : ℕ, p.Prime → p ≤ 60 * H ^ 2 → p ∣ P) :
    d ∣ P * (Nat.factorial (8 * H)) ^ 4 := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hk
  by_cases hk0 : k = 0
  · simp [hk0]
  have hpk := (Nat.le_of_dvd hd hk).trans hle
  have hple : p ≤ 60 * H ^ 2 := by
    have hx : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right hp.pos (by omega)
    rw [pow_one] at hx
    exact hx.trans hpk
  have hprim := hP p hp hple
  have hsq : (p ^ (k / 2)) ^ 2 ≤ 60 * H ^ 2 := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right hp.pos (by omega : k / 2 * 2 ≤ k)).trans hpk
  have hsmall : p ^ (k / 2) ≤ 8 * H := by nlinarith
  have hfac := Nat.dvd_factorial (pow_pos hp.pos _) hsmall
  have hbig : p ^ k ∣ p ^ (1 + (k / 2) * 2) := pow_dvd_pow p (by omega)
  rw [pow_add, pow_one, pow_mul] at hbig
  exact hbig.trans (mul_dvd_mul hprim
    ((pow_dvd_pow_of_dvd hfac 2).trans (pow_dvd_pow _ (by decide : 2 ≤ 4))))

/-- An exponentially bounded common multiple of all integers up to 60 H². -/
theorem modulus_exists {H : ℕ} (hH : 1 ≤ H) :
    ∃ L : ℕ, 4096 * H ^ 4 ≤ L ∧ L ≤ 2 ^ (436 * H ^ 2) ∧
      ∀ d : ℕ, 0 < d → d ≤ 60 * H ^ 2 → d ∣ L := by
  obtain ⟨P,hP,hPu,hcover⟩ := prime_cover (60 * H ^ 2)
  refine ⟨P * (Nat.factorial (8 * H)) ^ 4, ?_, ?_, fun _ hd hu => small_dvd hd hu hcover⟩
  · have hfac : 8 * H ≤ Nat.factorial (8 * H) :=
      Nat.le_of_dvd (Nat.factorial_pos _) (Nat.dvd_factorial (by omega) le_rfl)
    rw [show 4096 * H ^ 4 = 1 * (8 * H) ^ 4 by ring]
    exact Nat.mul_le_mul hP (Nat.pow_le_pow_left hfac _)
  · have hfac : Nat.factorial (8 * H) ≤ (2 ^ (8 * H)) ^ (8 * H) :=
      (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    refine (Nat.mul_le_mul hPu (Nat.pow_le_pow_left hfac 4)).trans ?_
    rw [← pow_mul, ← pow_mul, ← pow_add, show 3 * (60 * H ^ 2) + 8 * H * (8 * H * 4) =
      436 * H ^ 2 by ring]

end WState.Bounds.Gap
