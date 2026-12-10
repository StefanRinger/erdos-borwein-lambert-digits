import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Finite weighted geometry for the binary prime distance

All estimates act on the actual
finite complex sum before any real part or asymptotic error is taken.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Binary.Distance

variable {ι : Type*}

/-- The actual weighted squared pretentious distance on a finite set. -/
def finiteDistance (s : Finset ι) (w : ι → ℝ) (a b : ι → ℂ) : ℝ :=
  ∑ i ∈ s, w i * (1 - (a i * star (b i)).re)

theorem unitDisc_cost_nonneg {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    0 ≤ 1 - (a * star b).re := by
  have hnorm : ‖a * star b‖ ≤ 1 := by
    rw [norm_mul, norm_star]
    nlinarith [norm_nonneg a, norm_nonneg b]
  linarith [Complex.re_le_norm (a * star b)]

theorem unitDisc_norm_sub_sq {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a - b‖ ^ 2 ≤ 2 * (1 - (a * star b).re) := by
  have ha2 : ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
  have hb2 : ‖b‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg b]
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq]
  change ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (a * star b).re ≤ _
  linarith

theorem finiteDistance_nonneg (s : Finset ι) (w : ι → ℝ) (a b : ι → ℂ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    0 ≤ finiteDistance s w a b :=
  sum_nonneg fun i hi => mul_nonneg (hw i hi) (unitDisc_cost_nonneg (ha i hi) (hb i hi))

/-- Weighted Cauchy--Schwarz in the exact finite prime-block normalization. -/
theorem weighted_sum_norm_sq_le_distance
    (s : Finset ι) (w : ι → ℝ) (a b : ι → ℂ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖∑ i ∈ s, (w i : ℂ) * (a i - b i)‖ ^ 2 ≤
      2 * (∑ i ∈ s, w i) * finiteDistance s w a b := by
  have htriangle : ‖∑ i ∈ s, (w i : ℂ) * (a i - b i)‖ ≤
      ∑ i ∈ s, w i * ‖a i - b i‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul s hw
    (fun i hi => mul_nonneg (hw i hi) (sq_nonneg ‖a i - b i‖))
    (r := fun i => w i * ‖a i - b i‖)
    (fun i _ => by ring_nf; rfl)
  have hcost : (∑ i ∈ s, w i * ‖a i - b i‖ ^ 2) ≤
      2 * finiteDistance s w a b := by
    rw [finiteDistance, mul_sum]
    apply sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_left (unitDisc_norm_sub_sq (ha i hi) (hb i hi)) (hw i hi)
    nlinarith
  have hmass : 0 ≤ ∑ i ∈ s, w i := sum_nonneg hw
  have hnorm : 0 ≤ ‖∑ i ∈ s, (w i : ℂ) * (a i - b i)‖ := norm_nonneg _
  have hsq := pow_le_pow_left₀ hnorm htriangle 2
  have hprod := mul_le_mul_of_nonneg_left hcost hmass
  nlinarith

/-- a lower bound for the full phase sum and an
upper bound for the twist sum control the actual block distance. This
form keeps the twist error squared and avoids a sign condition on a
subtracted lower bound.
-/
theorem phase_sum_norm_sq_le_distance_add_twist
    (s : Finset ι) (w : ι → ℝ) (a b : ι → ℂ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖∑ i ∈ s, (w i : ℂ) * a i‖ ^ 2 ≤
      4 * (∑ i ∈ s, w i) * finiteDistance s w a b +
        2 * ‖∑ i ∈ s, (w i : ℂ) * b i‖ ^ 2 := by
  have hid : (∑ i ∈ s, (w i : ℂ) * a i) =
      (∑ i ∈ s, (w i : ℂ) * (a i - b i)) + ∑ i ∈ s, (w i : ℂ) * b i := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have htri : ‖∑ i ∈ s, (w i : ℂ) * a i‖ ≤
      ‖∑ i ∈ s, (w i : ℂ) * (a i - b i)‖ + ‖∑ i ∈ s, (w i : ℂ) * b i‖ := by
    rw [hid]
    exact norm_add_le _ _
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hadd := add_sq_le (a := ‖∑ i ∈ s, (w i : ℂ) * (a i - b i)‖)
    (b := ‖∑ i ∈ s, (w i : ℂ) * b i‖)
  have hc := weighted_sum_norm_sq_le_distance s w a b hw ha hb
  nlinarith

end LambertDigits.NumberFields.Binary.Distance
