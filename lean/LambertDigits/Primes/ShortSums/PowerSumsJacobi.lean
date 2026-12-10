import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Field.ZMod

/-!
# The linearized power-sum system

Nonsingularity is the linear part of nonsingular lifting in the classical
Vinogradov mean-value method. It establishes neither a mean value theorem
nor the required treatment of singular classes.

The determinant calculation uses the existing Vandermonde theory.
-/

noncomputable section

open Finset Matrix
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

/-- The power sum of degree `j + 1`; degree zero is not counted. -/
def powerSum {R : Type*} [CommSemiring R] {s : ℕ}
    (x : Fin s → R) (j : ℕ) : R :=
  ∑ i, x i ^ (j + 1)

/-- The matrix of the linearized first `k` power sums. -/
def powerSumJacobi {R : Type*} [CommSemiring R] {k : ℕ}
    (x : Fin k → R) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => ((i.val + 1 : ℕ) : R) * x j ^ i.val

theorem powerSumJacobi_det_factor {R : Type*} [CommRing R] {k : ℕ}
    (x : Fin k → R) :
    (powerSumJacobi x).det =
      (∏ i : Fin k, ((i.val + 1 : ℕ) : R)) * (Matrix.vandermonde x).det := by
  change (Matrix.of fun i j => ((i.val + 1 : ℕ) : R) *
    (Matrix.vandermonde x)ᵀ i j).det = _
  rw [Matrix.det_mul_column, Matrix.det_transpose]

theorem powerSumJacobi_det {R : Type*} [CommRing R] {k : ℕ}
    (x : Fin k → R) :
    (powerSumJacobi x).det = (k.factorial : R) *
      ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  rw [powerSumJacobi_det_factor, Matrix.det_vandermonde]
  congr 1
  rw [← Nat.cast_prod]
  exact congrArg (fun n : ℕ => (n : R))
    ((Fin.prod_univ_eq_prod_range (fun n : ℕ => n + 1) k).trans
      (Finset.prod_range_add_one_eq_factorial k))

theorem powerSumJacobi_det_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {k : ℕ} (x : Fin k → R) (hx : Function.Injective x)
    (hcoeff : ∀ i : Fin k, ((i.val + 1 : ℕ) : R) ≠ 0) :
    (powerSumJacobi x).det ≠ 0 := by
  rw [powerSumJacobi_det_factor]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hcoeff i))
    (Matrix.det_vandermonde_ne_zero_iff.mpr hx)

theorem powerSumJacobi_det_ne_zero_mod_prime {p k : ℕ} (hp : p.Prime)
    (hk : k < p) (x : Fin k → ZMod p) (hx : Function.Injective x) :
    (powerSumJacobi x).det ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  apply powerSumJacobi_det_ne_zero x hx
  intro i hi
  have hpos : 0 < i.val + 1 := Nat.succ_pos _
  have hlt : i.val + 1 < p := (Nat.succ_le_of_lt i.isLt).trans_lt hk
  exact (Nat.not_dvd_of_pos_of_lt hpos hlt)
    ((ZMod.natCast_eq_zero_iff (i.val + 1) p).mp hi)

theorem powerSumJacobi_mulVec_injective_mod_prime {p k : ℕ} (hp : p.Prime)
    (hk : k < p) (x : Fin k → ZMod p) (hx : Function.Injective x) :
    Function.Injective (fun h : Fin k → ZMod p => (powerSumJacobi x) *ᵥ h) := by
  let : Fact p.Prime := ⟨hp⟩
  exact Matrix.mulVec_injective_of_det_ne_zero
    (powerSumJacobi_det_ne_zero_mod_prime hp hk x hx)

theorem powerSumJacobi_mulVec_surjective_mod_prime {p k : ℕ} (hp : p.Prime)
    (hk : k < p) (x : Fin k → ZMod p) (hx : Function.Injective x) :
    Function.Surjective (fun h : Fin k → ZMod p => (powerSumJacobi x) *ᵥ h) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  exact Finite.surjective_of_injective
    (powerSumJacobi_mulVec_injective_mod_prime hp hk x hx)

/-- The linearized moment conditions have only the trivial solution. -/
theorem linearized_powerSums_eq_zero {p k : ℕ} (hp : p.Prime)
    (hk : k < p) (x h : Fin k → ZMod p) (hx : Function.Injective x)
    (hmom : ∀ i : Fin k,
      ((i.val + 1 : ℕ) : ZMod p) * (∑ j, x j ^ i.val * h j) = 0) :
    h = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  apply Matrix.eq_zero_of_mulVec_eq_zero
    (powerSumJacobi_det_ne_zero_mod_prime hp hk x hx)
  funext i
  simpa [powerSumJacobi, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    using hmom i

end LambertDigits.Primes.ShortSums
