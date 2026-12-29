import WWeightBinary
import WWeightLower
import Mathlib.Order.Lattice.Nat

/-! The four minima over actual square matrices. Nonempty witness
sets are verified at each length, including n=2. -/
noncomputable section
namespace WState.Weight
open Matrix CycleMatrices
variable {D n k q : ℕ}

def w (n : ℕ) := sInf {D : ℕ | ∃ A B : Mat D ℂ, exactTrace A B n}
def wPlus (n : ℕ) := sInf {D : ℕ | ∃ A B : Mat D ℝ, NN A ∧ NN B ∧ exactTrace A B n}
def d (k q n : ℕ) := sInf {D : ℕ | ∃ T : ℕ → Mat D ℂ, Exact T q k n}
def dPlus (k q n : ℕ) := sInf
  {D : ℕ | ∃ T : ℕ → Mat D ℝ, (∀ j, NN (T j)) ∧ Exact T q k n}

theorem Exact.change {R S : Type*} [Semiring R] [Semiring S] {T : ℕ → Mat D R}
    (h : Exact T q k n) (f : R →+* S) : Exact (fun j => f.mapMatrix (T j)) q k n := by
  intro l hl hq
  have he : f.mapMatrix (l.map T).prod = (l.map (fun j => f.mapMatrix (T j))).prod := by
    rw [map_list_prod,List.map_map]
    rfl
  have hh := congrArg f (h l hl hq)
  rw [← he]
  simp only [Matrix.trace,Matrix.diag_apply,map_sum,RingHom.mapMatrix_apply,
    Matrix.map_apply] at hh ⊢
  rw [hh]
  split <;> simp

theorem w_realized (hn : 2 ≤ n) : ∃ A B : Mat (w n) ℂ, exactTrace A B n := by
  obtain ⟨A,B,_,_,ht⟩ := binary_all ℂ hn
  exact Nat.sInf_mem (s:={D : ℕ | ∃ X Y : Mat D ℂ, exactTrace X Y n}) ⟨n,A,B,ht⟩

theorem wPlus_realized (hn : 2 ≤ n) :
    ∃ A B : Mat (wPlus n) ℝ, NN A ∧ NN B ∧ exactTrace A B n := by
  obtain ⟨A,B,ha,hb,ht⟩ := binary_all ℝ hn
  exact Nat.sInf_mem (s:={D : ℕ | ∃ X Y : Mat D ℝ, NN X ∧ NN Y ∧ exactTrace X Y n})
    ⟨n,A,B,binary_nn ha,binary_nn hb,ht⟩

theorem d_realized (hn : 2 ≤ n) (hk : 1 ≤ k) (hu : k < n*q) :
    ∃ T : ℕ → Mat (d k q n) ℂ, Exact T q k n := by
  obtain ⟨A,B,h⟩ := w_realized hn
  exact Nat.sInf_mem (s:={D : ℕ | ∃ T : ℕ → Mat D ℂ, Exact T q k n})
    ⟨_,upper h hk hu⟩

theorem dPlus_realized (hn : 2 ≤ n) (hk : 1 ≤ k) (hu : k < n*q) :
    ∃ T : ℕ → Mat (dPlus k q n) ℝ, (∀ j, NN (T j)) ∧ Exact T q k n := by
  obtain ⟨A,B,ha,hb,h⟩ := wPlus_realized hn
  exact Nat.sInf_mem (s:={D : ℕ | ∃ T : ℕ → Mat D ℝ, (∀ j, NN (T j)) ∧ Exact T q k n})
    ⟨_,nonnegative_upper h ha hb hk hu⟩

theorem d_le {T : ℕ → Mat D ℂ} (h : Exact T q k n) : d k q n ≤ D :=
  Nat.sInf_le (s:={E : ℕ | ∃ U : ℕ → Mat E ℂ, Exact U q k n}) ⟨T,h⟩

theorem dPlus_le {T : ℕ → Mat D ℝ} (ht : ∀ j, NN (T j)) (h : Exact T q k n) :
    dPlus k q n ≤ D :=
  Nat.sInf_le (s:={E : ℕ | ∃ U : ℕ → Mat E ℝ, (∀ j, NN (U j)) ∧ Exact U q k n}) ⟨T,ht,h⟩

theorem wPlus_le {A B : Mat D ℝ} (ha : NN A) (hb : NN B) (h : exactTrace A B n) :
    wPlus n ≤ D :=
  Nat.sInf_le (s:={E : ℕ | ∃ X Y : Mat E ℝ, NN X ∧ NN Y ∧ exactTrace X Y n}) ⟨A,B,ha,hb,h⟩

theorem complex_le_nonneg (hn : 2 ≤ n) (hk : 1 ≤ k) (hu : k < n*q) :
    d k q n ≤ dPlus k q n := by
  obtain ⟨T,_,ht⟩ := dPlus_realized hn hk hu
  exact d_le (ht.change Complex.ofRealHom)

theorem minimum_lower (hn : 2 ≤ n) (hq : 1 ≤ q) (hk : 1 ≤ k) (hu : k < n*q) :
    n - sites (smaller k q n) q + 1 ≤ (d k q n)^2 := by
  obtain ⟨T,ht⟩ := d_realized hn hk hu
  exact lower ht hq hk hu

theorem minimum_upper (hn : 2 ≤ n) (hk : 1 ≤ k) (hu : k < n*q) :
    d k q n ≤ smaller k q n * w n := by
  obtain ⟨A,B,h⟩ := w_realized hn
  obtain ⟨T,ht⟩ := upper h hk hu
  exact d_le ht

theorem minimum_nonneg_upper (hn : 2 ≤ n) (hk : 1 ≤ k) (hu : k < n*q) :
    dPlus k q n ≤ smaller k q n * wPlus n := by
  obtain ⟨A,B,ha,hb,h⟩ := wPlus_realized hn
  obtain ⟨T,hnn,ht⟩ := nonnegative_upper h ha hb hk hu
  exact dPlus_le hnn ht

theorem reverse_minima (hn : 2 ≤ n) (hk : 1 ≤ k) (hu : k < n*q) :
    d (n*q-k) q n = d k q n ∧ dPlus (n*q-k) q n = dPlus k q n := by
  have h₁ : 1 ≤ n*q-k := by omega
  have h₂ : n*q-k < n*q := by omega
  obtain ⟨T,ht⟩ := d_realized hn hk hu
  obtain ⟨U,hU⟩ := d_realized hn h₁ h₂
  obtain ⟨P,hp,hP⟩ := dPlus_realized hn hk hu
  obtain ⟨Q,hq,hQ⟩ := dPlus_realized hn h₁ h₂
  constructor
  · refine le_antisymm (d_le (ht.reverse hu.le)) ?_
    have hh := hU.reverse h₂.le
    rw [Nat.sub_sub_self hu.le] at hh
    exact d_le hh
  refine le_antisymm (dPlus_le (fun _ => hp _) (hP.reverse hu.le)) ?_
  have hh := hQ.reverse h₂.le
  rw [Nat.sub_sub_self hu.le] at hh
  exact dPlus_le (fun _ => hq _) hh

end WState.Weight
