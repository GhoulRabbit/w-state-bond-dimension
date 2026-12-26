import WStrongInterface
import WPencilTrace

/-! Convert the list-level tests into functionals on the span. -/
noncomputable section
namespace WState
open Module
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {A C R : End ℂ V} {S : Set (End ℂ V)} {m j k : ℕ}

def SecondTest (A : End ℂ V) (S : Set (End ℂ V)) (m : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ m → ∃ F : (End ℂ V) →ₗ[ℂ] ℂ,
    (∃ Y ∈ marked A S j, F Y ≠ 0) ∧
      ∀ B ∈ S, ∀ t : ℂ, ∀ Y ∈ marked A S j, ∀ Z ∈ marked A S j,
        Z * (A+t • B) = (A+t • B) * Y → F Z = F Y

local notation "tr" => LinearMap.trace ℂ V
theorem test_extension
    (hh : ∀ L : List (End ℂ V), L.length = j → IsMarked A S L →
       tr (C * L.prod * R * A^k) = 0 ∧
       tr (C * R * L.prod * A^k) = 0 ∧
       tr (C * A * L.prod * A^k) = tr (C * L.prod * A^(k+1)))
    {Y : End ℂ V} (hy : Y ∈ marked A S j) :
       tr (C * Y * R * A^k) = 0 ∧
       tr (C * R * Y * A^k) = 0 ∧
       tr (C * A * Y * A^k) = tr (C * Y * A^(k+1)) := by
  induction hy using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨L,hL,hm,rfl⟩ := hX
    exact hh L hL hm
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [mul_add,add_mul,map_add,hx.1,hx.2.1,hx.2.2,hy.1,hy.2.1,hy.2.2,add_zero,
      and_self]
  | smul c x _ hx =>
    simp only [mul_smul_comm,smul_mul_assoc,map_smul,hx.1,hx.2.1,hx.2.2,smul_zero,and_self]

theorem make_second_test {B : End ℂ V} (hb : B ∈ S) (hne : tr (C * B * A^m) ≠ 0)
    (hh : ∀ j k : ℕ, 1 ≤ j → j+k=m →
        ∀ L : List (End ℂ V), L.length = j → IsMarked A S L → ∀ R ∈ S,
        tr (C * L.prod * R * A^k) = 0 ∧
        tr (C * R * L.prod * A^k) = 0 ∧
        tr (C * A * L.prod * A^k) = tr (C * L.prod * A^(k+1))) :
    SecondTest A S m := by
  intro j hj hj'
  let k := m-j
  have he : j+k=m := by unfold k; omega
  refine ⟨vacuumTest A C (k+1), ?_, ?_⟩
  · have hw : B * A^(j-1) ∈ marked A S j := by
      have hw' := marked_pad (marked_one A hb) (j-1)
      rwa [Nat.add_sub_cancel' hj] at hw'
    refine ⟨_,hw,?_⟩
    change tr (C * (B * A^(j-1) * A^(k+1))) ≠ 0
    rwa [mul_assoc B, ← pow_add,show j-1+(k+1)=m by omega, ← mul_assoc]
  · intro R hR t Y hY Z hZ hz
    have aux := fun L hL hm => hh j k hj he L hL hm R hR
    have h1 := (test_extension aux hZ).1
    have h2 := (test_extension aux hY).2
    change tr (C * (Z * A^(k+1))) = tr (C * (Y * A^(k+1)))
    have ee := congrArg (fun T => tr (C * T * A^k)) hz
    simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,map_add,map_smul,
      ← mul_assoc,h1,h2.1,smul_zero,add_zero,h2.2] at ee
    rw [← mul_assoc,← mul_assoc, pow_succ',← mul_assoc]
    exact ee.trans (by rw [pow_succ'])

namespace Matrices

theorem strong_reduction
    (hb : ∀ {D m l : ℕ} {A M : End ℂ (Space D)} {S : Set (End ℂ (Space D))},
      S.Finite → M ∈ marked A S l → Isolated A S M m → SecondTest A S m →
      m ≤ finrank ℂ (Space D) * (finrank ℂ (Space D) - 1)) : StrongTest := by
  intro D m A B C S hs hB hM hne hz ht
  obtain ⟨L,hL,hprod⟩ := hM
  have hmem := mark_mem _ (asEnd_valid hL)
  rw [asEnd_prod,hprod,map_mul] at hmem
  have hi : Isolated (asEnd A) (asEnd '' S) (asEnd C * asEnd B) m := by
    constructor
    · rwa [← map_pow,← map_mul,← map_mul,trace_asEnd]
    intro X hX
    induction hX using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨l,hl,hm,rfl⟩ := hY
      have he := hz (l.map asEnd.symm) (by simpa using hl) (inverse_valid hm)
      rw [← inverse_prod l,← map_mul,← map_mul,trace_asEnd]
      exact he
    | zero => rw [mul_zero,map_zero]
    | add x y _ _ hx hy => rw [mul_add,map_add,hx,hy,add_zero]
    | smul c x _ hx => rw [mul_smul_comm,map_smul,hx,smul_zero]
  rw [← dimension D]
  apply hb (hs.image asEnd) hmem hi
  apply make_second_test (Set.mem_image_of_mem asEnd hB) hi.1
  intro j k hj hk l hlen hm R hR
  obtain ⟨r,hr,rfl⟩ := hR
  have he := ht _ _ hj hk (l.map asEnd.symm) (by simpa using hlen) (inverse_valid hm) _ hr
  rw [← inverse_prod l]
  simp only [← map_pow,← map_mul,trace_asEnd]
  exact he
end Matrices
end WState
