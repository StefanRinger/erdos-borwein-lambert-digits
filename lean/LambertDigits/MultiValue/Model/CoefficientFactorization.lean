import LambertDigits.MultiValue.Model.Class
import LambertDigits.MultiValue.Model.ResonantWeights

/-! # Exact factorization by the active value classes

The height decomposition extracts the first local value separately in each prime class. Signed
exceptional factors, including their values at valuation zero, remain
in the integer unit. Repeated ordinary primes also remain in that unit.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.MultiValueData

open Finset
open scoped BigOperators Classical

variable {r : ℕ} {a : Fin r → ℕ} (d : MultiValueData a)

/-- class primes occurring with valuation exactly one.
-/
def simpleClassPrimes (b : Fin r) (n : ℕ) : Finset ℕ :=
  (n.factorization.support \ d.S₀).filter
    (fun p => p ∈ d.P b ∧ n.factorization p = 1)

/-- the exact valuation-one prime count of a class.
-/
def classExponent (b : Fin r) (n : ℕ) : ℕ :=
  (d.simpleClassPrimes b n).card

/-- the signed exceptional and repeated-prime factor.
No exceptional factor is replaced by a value from the active classes.
-/
def coefficientUnit (n : ℕ) : ℤ :=
  (∏ p ∈ d.S₀, d.H p (n.factorization p)) *
    ∏ p ∈ (n.factorization.support \ d.S₀).filter
      (fun p => 2 ≤ n.factorization p), (d.G p (n.factorization p) : ℤ)

/-- disjointness makes the local product over
class labels equal to the one value of the prime's class.
-/
theorem first_class_product {p : ℕ} {b : Fin r} (hb : p ∈ d.P b) :
    (∏ k : Fin r, if p ∈ d.P k then (a k : ℤ) else 1) = a b := by
  rw [Finset.prod_eq_single b]
  · rw [if_pos hb]
  · intro k _ hkb
    rw [if_neg (fun hk => hkb (d.class_unique hk hb))]
  · intro hnot
    exact (hnot (Finset.mem_univ b)).elim

/-- the combined class factor and repeated
factor recover one ordinary prime's actual local factor.
-/
theorem ordinary_factor_split (n p : ℕ)
    (hp : p ∈ n.factorization.support \ d.S₀) :
    (d.G p (n.factorization p) : ℤ) =
      (∏ b : Fin r, if p ∈ d.P b ∧ n.factorization p = 1 then (a b : ℤ) else 1) *
        (if 2 ≤ n.factorization p then (d.G p (n.factorization p) : ℤ) else 1) := by
  have hp' := mem_sdiff.mp hp
  have hprime : Nat.Prime p := by
    apply Nat.prime_of_mem_primeFactors
    simpa only [Nat.support_factorization] using hp'.1
  have hvpos : 0 < n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp'.1)
  by_cases hv : n.factorization p = 1
  · have hvsmall : ¬2 ≤ n.factorization p := by omega
    rw [if_neg hvsmall, mul_one]
    simp only [hv, and_true]
    by_cases hactive : p ∈ d.P₀
    · obtain ⟨b, hb⟩ := hactive
      rw [d.first_class_product hb, d.G_one_active b p hb]
    · have hnot (b : Fin r) : p ∉ d.P b := fun hb => hactive ⟨b, hb⟩
      simp only [hnot, if_false, Finset.prod_const_one]
      rw [d.G_one_inactive p hprime hp'.2 hactive]
      rfl
  · have hvlarge : 2 ≤ n.factorization p := by omega
    simp only [hv, and_false, if_false, Finset.prod_const_one,
      if_pos hvlarge, one_mul]

/-- the exact product of class powers
extracted from the ordinary local factors.
-/
theorem coeff_eq_unit_mul_class_powers (n : ℕ) :
    d.coeff n = d.coefficientUnit n *
      ∏ b : Fin r, (a b : ℤ) ^ d.classExponent b n := by
  let T := n.factorization.support \ d.S₀
  have hfirst :
      (∏ p ∈ T, ∏ b : Fin r,
        if p ∈ d.P b ∧ n.factorization p = 1 then (a b : ℤ) else 1) =
      ∏ b : Fin r, (a b : ℤ) ^ d.classExponent b n := by
    rw [Finset.prod_comm]
    apply prod_congr rfl
    intro b _
    rw [← prod_filter, prod_const]
    rfl
  have hprod : (∏ p ∈ T, (d.G p (n.factorization p) : ℤ)) =
      (∏ b : Fin r, (a b : ℤ) ^ d.classExponent b n) *
        ∏ p ∈ T.filter (fun p => 2 ≤ n.factorization p),
          (d.G p (n.factorization p) : ℤ) := by
    calc
      _ = ∏ p ∈ T,
          (∏ b : Fin r, if p ∈ d.P b ∧ n.factorization p = 1 then (a b : ℤ) else 1) *
            (if 2 ≤ n.factorization p then (d.G p (n.factorization p) : ℤ) else 1) :=
        prod_congr rfl (fun p hp => d.ordinary_factor_split n p hp)
      _ = _ := by
        rw [prod_mul_distrib, hfirst, ← prod_filter]
  unfold coeff coefficientUnit
  change (∏ p ∈ d.S₀, d.H p (n.factorization p)) *
    (∏ p ∈ T, (d.G p (n.factorization p) : ℤ)) = _
  rw [hprod]
  ring

/-- the extracted class powers never vanish, so the
support is exactly the support of the signed residual factor.
-/
theorem coeff_ne_zero_iff_unit (n : ℕ) :
    d.coeff n ≠ 0 ↔ d.coefficientUnit n ≠ 0 := by
  have hprod : (∏ b : Fin r, (a b : ℤ) ^ d.classExponent b n) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro b _
    apply pow_ne_zero
    exact_mod_cast (show a b ≠ 0 by have := d.two_le_value b; omega)
  rw [d.coeff_eq_unit_mul_class_powers, mul_ne_zero_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, hprod⟩⟩

/-- common powers give the exact weighted integer
height; each prime class keeps its own exponent.
-/
theorem coeff_resonant {c : ℕ} (weight : Fin r → ℕ)
    (hvalue : ∀ b, a b = c ^ weight b) (n : ℕ) :
    d.coeff n = d.coefficientUnit n *
      (c : ℤ) ^ weightedCount Finset.univ weight (fun b => d.classExponent b n) := by
  rw [d.coeff_eq_unit_mul_class_powers]
  congr 1
  simp_rw [hvalue, Nat.cast_pow]
  exact prod_common_powers Finset.univ (c : ℤ) weight (fun b => d.classExponent b n)

/-- the same exact weighted height in real scalar
series terms, with every exceptional prime treated by its actual factor.
-/
theorem coeff_resonant_real {c : ℕ} (weight : Fin r → ℕ)
    (hvalue : ∀ b, a b = c ^ weight b) (n : ℕ) :
    (d.coeff n : ℝ) = (d.coefficientUnit n : ℝ) *
      (c : ℝ) ^ weightedCount Finset.univ weight (fun b => d.classExponent b n) := by
  exact_mod_cast d.coeff_resonant weight hvalue n

end LambertDigits.MultiValue.Model.MultiValueData
