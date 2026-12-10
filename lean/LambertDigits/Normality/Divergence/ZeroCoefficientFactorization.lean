import LambertDigits.Normality.Divergence.ZeroSupportBasics
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # The exact resonant factorization of the coefficients

This is the identity `g(m)=υ(m)a^{E(m)}` preceding Step 1 of the relevant section.
Exceptional factors, including their valuation-zero values, stay in the
signed integer multiplier. Only active primes with valuation exactly one
contribute to the exponent.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Normality.Divergence
namespace MStarDataDiv

/-- Paper: zero:height. Copied local proof for the divergence data.
-/
def simpleActivePrimes {a : ℕ} (d : MStarDataDiv a) (n : ℕ) : Finset ℕ :=
  (n.factorization.support \ d.S₀).filter
    (fun p => p ∈ d.P₀ ∧ n.factorization p = 1)

/-- Paper: zero:height. Copied local proof for the divergence data.
-/
def activeExponent {a : ℕ} (d : MStarDataDiv a) (n : ℕ) : ℕ :=
  (d.simpleActivePrimes n).card

/-- Paper: zero:height. Copied local proof for the divergence data.
-/
def coefficientUnit {a : ℕ} (d : MStarDataDiv a) (n : ℕ) : ℤ :=
  (∏ p ∈ d.S₀, d.H p (n.factorization p)) *
    ∏ p ∈ (n.factorization.support \ d.S₀).filter
      (fun p => 2 ≤ n.factorization p), (d.G p (n.factorization p) : ℤ)

/-- Paper: zero:height. Copied local proof for the divergence data.
-/
theorem coeff_eq_unit_mul_pow {a : ℕ} (d : MStarDataDiv a) (n : ℕ) :
    d.coeff n = d.coefficientUnit n * (a : ℤ) ^ d.activeExponent n := by
  let T := n.factorization.support \ d.S₀
  have hfactor (p : ℕ) (hp : p ∈ T) :
      (d.G p (n.factorization p) : ℤ) =
        (if p ∈ d.P₀ ∧ n.factorization p = 1 then (a : ℤ) else 1) *
          (if 2 ≤ n.factorization p then (d.G p (n.factorization p) : ℤ) else 1) := by
    have hp' := mem_sdiff.mp hp
    have hprime : Nat.Prime p := by
      apply Nat.prime_of_mem_primeFactors
      simpa only [Nat.support_factorization] using hp'.1
    have hvpos : 0 < n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp'.1)
    by_cases hv : n.factorization p = 1
    · have hvsmall : ¬2 ≤ n.factorization p := by omega
      by_cases hactive : p ∈ d.P₀
      · rw [if_pos ⟨hactive, hv⟩, if_neg hvsmall, mul_one, hv,
          d.G_one_active p hactive]
      · rw [if_neg (fun h : p ∈ d.P₀ ∧ n.factorization p = 1 => hactive h.1),
          if_neg hvsmall, one_mul, hv, d.G_one_inactive p hprime hp'.2 hactive]
        norm_num
    · have hvlarge : 2 ≤ n.factorization p := by omega
      rw [if_neg (fun h : p ∈ d.P₀ ∧ n.factorization p = 1 => hv h.2),
        if_pos hvlarge, one_mul]
  have hprod : (∏ p ∈ T, (d.G p (n.factorization p) : ℤ)) =
      (a : ℤ) ^ d.activeExponent n *
        ∏ p ∈ T.filter (fun p => 2 ≤ n.factorization p),
          (d.G p (n.factorization p) : ℤ) := by
    calc
      _ = ∏ p ∈ T,
          (if p ∈ d.P₀ ∧ n.factorization p = 1 then (a : ℤ) else 1) *
            (if 2 ≤ n.factorization p then (d.G p (n.factorization p) : ℤ) else 1) :=
        prod_congr rfl hfactor
      _ = (∏ p ∈ T, if p ∈ d.P₀ ∧ n.factorization p = 1 then (a : ℤ) else 1) *
          ∏ p ∈ T, if 2 ≤ n.factorization p then (d.G p (n.factorization p) : ℤ) else 1 :=
        prod_mul_distrib
      _ = _ := by
        rw [← prod_filter, ← prod_filter, prod_const]
        rfl
  unfold coeff coefficientUnit
  change (∏ p ∈ d.S₀, d.H p (n.factorization p)) *
      (∏ p ∈ T, (d.G p (n.factorization p) : ℤ)) = _
  rw [hprod]
  ring

/-- Paper: zero:height. Copied local proof for the divergence data.
-/
theorem coeff_ne_zero_iff_unit {a : ℕ} (d : MStarDataDiv a) (n : ℕ) :
    d.coeff n ≠ 0 ↔ d.coefficientUnit n ≠ 0 := by
  have ha : (a : ℤ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by have := d.two_le_a; omega)
  rw [d.coeff_eq_unit_mul_pow]
  rw [mul_ne_zero_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, pow_ne_zero _ ha⟩⟩

/-- Paper: zero:height. Copied local proof for the divergence data.
-/
theorem coeff_resonant_real {c r : ℕ} (d : MStarDataDiv (c ^ r)) (n : ℕ) :
    (d.coeff n : ℝ) = (d.coefficientUnit n : ℝ) * (c : ℝ) ^ (r * d.activeExponent n) := by
  rw [d.coeff_eq_unit_mul_pow]
  push_cast
  rw [pow_mul]

end MStarDataDiv

#print axioms MStarDataDiv.coeff_eq_unit_mul_pow
#print axioms MStarDataDiv.coeff_resonant_real

end LambertDigits.Normality.Divergence
