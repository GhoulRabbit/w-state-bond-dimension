import WBase

/-! The endomorphism at site i in a right-normalized word. -/
noncomputable section
namespace WState
open Module
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def vacuumInv (A : End ℂ V) (ha : IsUnit A) : End ℂ V := ↑(ha.unit⁻¹)

@[simp] theorem mul_vacuumInv (A : End ℂ V) (ha : IsUnit A) :
    A * vacuumInv A ha = 1 := ha.unit.mul_inv

@[simp] theorem vacuumInv_mul (A : End ℂ V) (ha : IsUnit A) :
    vacuumInv A ha * A = 1 := ha.unit.inv_mul

theorem vacuumInv_unit (A : End ℂ V) (ha : IsUnit A) : IsUnit (vacuumInv A ha) :=
  (ha.unit⁻¹).isUnit

theorem vacuumInv_pow (A : End ℂ V) (ha : IsUnit A) (i : ℕ) :
    vacuumInv A ha ^ i * A^i = 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,pow_succ' A,mul_assoc,← mul_assoc (vacuumInv A ha),vacuumInv_mul,
      one_mul,ih]

theorem pow_vacuumInv (A : End ℂ V) (ha : IsUnit A) (i : ℕ) :
    A^i * vacuumInv A ha ^ i = 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,pow_succ' (vacuumInv A ha),mul_assoc,← mul_assoc A,mul_vacuumInv,
      one_mul,ih]

def orbitMark (A B : End ℂ V) (ha : IsUnit A) (i : ℕ) : End ℂ V :=
  A^i * B * vacuumInv A ha * (vacuumInv A ha)^i

theorem append_vacuum (A X : End ℂ V) (ha : IsUnit A) (i : ℕ) :
    X * A * vacuumInv A ha ^ (i+1) = X * vacuumInv A ha ^ i := by
  rw [pow_succ',mul_assoc,← mul_assoc A,mul_vacuumInv,one_mul]

theorem append_mark (A B X : End ℂ V) (ha : IsUnit A) (i : ℕ) :
    X * B * vacuumInv A ha ^ (i+1) = (X * vacuumInv A ha ^ i) * orbitMark A B ha i := by
  rw [orbitMark,pow_succ',← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,mul_assoc X (vacuumInv A ha ^ i)
    (A^i),vacuumInv_pow,mul_one]

end WState
