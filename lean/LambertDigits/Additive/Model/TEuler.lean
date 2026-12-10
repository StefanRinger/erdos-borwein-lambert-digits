import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-! # The Euler product of the source set T

The evaluation uses the existing Euler product for completely multiplicative
functions and the Basel sum established in Mathlib.
-/

noncomputable section
open Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Additive.Model

private def invSquareHom : ℕ →*₀ ℝ where
  toFun n := ((n : ℝ) ^ 2)⁻¹
  map_zero' := by norm_num
  map_one' := by norm_num
  map_mul' m n := by simp [mul_pow, mul_comm]

private theorem invSquare_hasSum :
    HasSum (fun n : ℕ => invSquareHom n) (Real.pi ^ 2 / 6) := by
  change HasSum (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) (Real.pi ^ 2 / 6)
  simpa only [one_div] using hasSum_zeta_two

/-- The real Euler product for the squarefree numbers. -/
theorem primeSquarefree_hasProd :
    HasProd (fun p : Nat.Primes => 1 - ((p : ℕ) : ℝ)⁻¹ ^ 2)
      (6 / Real.pi ^ 2) := by
  have hnorm : (fun n : ℕ => ‖invSquareHom n‖) =
      (fun n : ℕ => invSquareHom n) := by
    funext n
    apply Real.norm_of_nonneg
    change 0 ≤ ((n : ℝ) ^ 2)⁻¹
    positivity
  have hs : Summable (fun n : ℕ => ‖invSquareHom n‖) := by
    rw [hnorm]
    exact invSquare_hasSum.summable
  have hp := EulerProduct.eulerProduct_completely_multiplicative_hasProd
    (f := invSquareHom) hs
  rw [invSquare_hasSum.tsum_eq] at hp
  have hi := hp.inv₀ (by positivity : Real.pi ^ 2 / 6 ≠ 0)
  simpa [invSquareHom, inv_pow, inv_div] using hi

/-- The local factor is 7/8 at 2 and 1-p^(-2) at every other prime. -/
def T_eulerFactor (p : ℕ) : ℝ :=
  if p = 2 then 7 / 8 else 1 - (p : ℝ)⁻¹ ^ 2

theorem T_euler_hasProd :
    HasProd (fun p : Nat.Primes => T_eulerFactor p) (7 / Real.pi ^ 2) := by
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hcor : HasProd
      (fun p : Nat.Primes => if p = p₂ then (7 : ℝ) / 6 else 1) (7 / 6) :=
    hasProd_ite_eq p₂ ((7 : ℝ) / 6)
  have hm := primeSquarefree_hasProd.mul hcor
  have hvalue : (6 / Real.pi ^ 2) * ((7 : ℝ) / 6) = 7 / Real.pi ^ 2 := by ring
  rw [hvalue] at hm
  apply hm.congr_fun
  intro p
  by_cases hp : (p : ℕ) = 2
  · have he : p = p₂ := Subtype.ext hp
    subst p
    norm_num [T_eulerFactor, p₂]
    rfl
  · have he : p ≠ p₂ := by
      intro h
      exact hp (congrArg Subtype.val h)
    simp [T_eulerFactor, hp, he]

#print axioms primeSquarefree_hasProd
#print axioms T_euler_hasProd

end LambertDigits.Additive.Model
