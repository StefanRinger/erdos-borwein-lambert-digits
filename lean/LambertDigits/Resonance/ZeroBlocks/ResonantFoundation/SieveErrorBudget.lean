import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.NoHit
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.CoreCollisions
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.RemainderCounts

/-!
# Explicit finite error budgets from the actual core families

The collision and pattern-count terms are discharged by the proved prime
inclusion masses and by injectivity of the prime product.  The remaining
analytic inputs are individual raw sieve errors and literal atom bounds.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant.ArithmeticSieveData

noncomputable def primeSquareMass (D : ArithmeticSieveData) : ℝ :=
  ∑ p ∈ D.primes, (p : ℝ)⁻¹ ^ 2

noncomputable def collisionBudget (D : ArithmeticSieveData) (C : ℝ) (r : ℕ) : ℝ :=
  if 2 ≤ r then (D.shifts.card : ℝ) ^ 2 * D.primeSquareMass * C ^ (r - 2) /
      ((r - 2).factorial : ℝ) else 0

theorem collisionWeight_le_budget (D : ArithmeticSieveData) (C : ℝ)
    (hcap : D.totalIntensity ≤ C) (r : ℕ) :
    D.collisionWeight r ≤ D.collisionBudget C r := by
  by_cases hr : 2 ≤ r
  · rw [collisionBudget, if_pos hr]
    have h := collisionMoment_disjoint_le D.shifts D.primes D.family
      (fun p hp => (D.prime_mem p hp).one_lt.le)
      (fun j hj d hd => mem_powerset.mpr (D.family_subset j hj d hd)) r hr
    change D.collisionWeight r ≤ (D.shifts.card : ℝ) ^ 2 * D.primeSquareMass *
      D.totalIntensity ^ (r - 2) / ((r - 2).factorial : ℝ) at h
    apply h.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ D.totalIntensity_nonneg hcap _) _
    unfold primeSquareMass
    positivity
  · have hz := collisionMoment_disjoint_eq_zero_of_le_one D.shifts D.primes D.family r (by omega)
    change D.collisionWeight r = 0 at hz
    rw [hz, collisionBudget, if_neg hr]

noncomputable def explicitMomentError (D : ArithmeticSieveData) (cut : ℕ)
    (ε remainder m C : ℝ) (r : ℕ) : ℝ :=
  ε * C ^ r / (r.factorial : ℝ) + D.collisionBudget C r +
    ((D.shifts.card : ℝ) * cut) ^ r * remainder +
      (r : ℝ) ^ 2 * m * C ^ (r - 1) / (r.factorial : ℝ)

theorem momentError_le_explicit (D : ArithmeticSieveData) (cut : ℕ)
    (ε remainder : ℕ → ℝ) (m C : ℝ) (r : ℕ)
    (hε : 0 ≤ ε r) (hrem : 0 ≤ remainder r) (hcap : D.totalIntensity ≤ C)
    (hcut : ∀ j ∈ D.shifts, ∀ d ∈ D.family j, primeProduct d ≤ cut) :
    D.momentError ε remainder m C r ≤
      D.explicitMomentError cut (ε r) (remainder r) m C r := by
  have hc := D.collisionWeight_le_budget C hcap r
  have hpat : (D.patternCount r : ℝ) ≤ ((D.shifts.card : ℝ) * cut) ^ r := by
    exact_mod_cast D.patternCount_le_product_cutoff r cut hcut
  have hp := mul_le_mul_of_nonneg_right hpat hrem
  have ht : ε r * (D.totalIntensity ^ r / (r.factorial : ℝ)) ≤
      ε r * (C ^ r / (r.factorial : ℝ)) := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ D.totalIntensity_nonneg hcap r) (by positivity)) hε
  unfold momentError explicitMomentError
  simp only [← mul_div_assoc] at ht ⊢
  linarith

theorem no_hit_lower_explicit (D : ArithmeticSieveData) (k cut : ℕ) (hk : 0 < k)
    (ε remainder : ℕ → ℝ) (m C : ℝ)
    (hε : ∀ r ∈ range (2 * k), 0 ≤ ε r)
    (hrem : ∀ r ∈ range (2 * k), 0 ≤ remainder r) (hm : 0 ≤ m)
    (hatom : ∀ j ∈ D.shifts, D.intensity j ≤ m)
    (hcap : D.totalIntensity ≤ C) (hdegree : 2 * C ≤ 2 * k + 1)
    (hcut : ∀ j ∈ D.shifts, ∀ d ∈ D.family j, primeProduct d ≤ cut)
    (hraw : ∀ r ∈ range (2 * k), D.RawExactPatternEstimate r (ε r) (remainder r)) :
    Real.exp (-D.totalIntensity) -
      2 * (Real.exp 1 * C / (2 * k : ℝ)) ^ (2 * k) -
      (∑ r ∈ range (2 * k), D.explicitMomentError cut (ε r) (remainder r) m C r) ≤
      ∑ n ∈ D.sample.filter (fun n => D.hitNumber n = 0), D.weight n := by
  have h := D.no_hit_filter_lower_from_raw k hk ε remainder m C hε hm hatom hcap hdegree hraw
  have herr := sum_le_sum (fun r hr => D.momentError_le_explicit cut ε remainder m C r
    (hε r hr) (hrem r hr) hcap hcut)
  have hbase : Real.exp 1 * D.totalIntensity / (2 * k : ℝ) ≤
      Real.exp 1 * C / (2 * k : ℝ) := by
    gcongr
  have hbase0 : 0 ≤ Real.exp 1 * D.totalIntensity / (2 * k : ℝ) := by
    have hΛ := D.totalIntensity_nonneg
    positivity
  have hp := pow_le_pow_left₀ hbase0 hbase (2 * k)
  linarith

end LambertDigits.Digits.Foundation.Resonant.ArithmeticSieveData
