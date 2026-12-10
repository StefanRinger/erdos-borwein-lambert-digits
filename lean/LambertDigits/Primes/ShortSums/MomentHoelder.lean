import LambertDigits.Primes.ShortSums.MomentIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # An actual Hölder estimate for consecutive Fourier moments -/

noncomputable section
open Finset MeasureTheory Complex
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

local instance (D : Type*) [Fintype D] : IsProbabilityMeasure (torusHaar D) :=
  torusHaar_probability D

/-- The real power of an even natural-number power simplifies exactly. -/
theorem rpow_even_nat_div {x : ℝ} (hx : 0 ≤ x) {r : ℕ} (hr : 0 < r) (j : ℕ) :
    (x ^ (2 * r)) ^ ((j : ℝ) / (r : ℝ)) = x ^ (2 * j) := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [← Real.rpow_natCast_mul hx]
  have he : ((2 * r : ℕ) : ℝ) * ((j : ℝ) / (r : ℝ)) = ((2 * j : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [he, Real.rpow_natCast]

/-- Hölder against 1 on a normalized torus, for the required integer moments. -/
theorem integral_moment_step {D : Type*} [Fintype D]
    (F : C(UnitAddTorus D, ℂ)) {b : ℕ} (hb : 2 ≤ b) :
    (∫ α : UnitAddTorus D, ‖F α‖ ^ (2 * (b - 1)) ∂torusHaar D) ≤
      (∫ α : UnitAddTorus D, ‖F α‖ ^ (2 * b) ∂torusHaar D) ^
        (((b - 1 : ℕ) : ℝ) / (b : ℝ)) := by
  have hr : 0 < b - 1 := by omega
  have hbR : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hsub : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ b by omega), Nat.cast_one]
  have hpq : ((b : ℝ) / ((b - 1 : ℕ) : ℝ)).HolderConjugate (b : ℝ) := by
    apply Real.HolderConjugate.symm
    apply (Real.holderConjugate_iff_eq_conjExponent hbR).mpr
    rw [hsub]
  have hcont : Continuous (fun α : UnitAddTorus D => ‖F α‖ ^ (2 * (b - 1))) :=
    F.continuous.norm.pow _
  have hmem : MemLp (fun α : UnitAddTorus D => ‖F α‖ ^ (2 * (b - 1)))
      (ENNReal.ofReal ((b : ℝ) / ((b - 1 : ℕ) : ℝ))) (torusHaar D) :=
    hcont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall (fun α : UnitAddTorus D =>
      pow_nonneg (norm_nonneg (F α)) _))
    (Filter.Eventually.of_forall (fun _ : UnitAddTorus D => (by norm_num : (0 : ℝ) ≤ 1)))
    hmem (memLp_const (1 : ℝ))
  have hpoint (α : UnitAddTorus D) :
      (‖F α‖ ^ (2 * (b - 1))) ^ ((b : ℝ) / ((b - 1 : ℕ) : ℝ)) = ‖F α‖ ^ (2 * b) :=
    rpow_even_nat_div (norm_nonneg _) hr b
  have hexp : 1 / ((b : ℝ) / ((b - 1 : ℕ) : ℝ)) = ((b - 1 : ℕ) : ℝ) / (b : ℝ) := by
    field_simp
  simpa only [mul_one, hpoint, Real.one_rpow, integral_const, probReal_univ, one_smul,
    hexp] using h

/-- Young’s weighted inequality, without a special case at b=2. -/
theorem collision_young {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    {b : ℕ} (hb : 2 ≤ b) :
    a ^ (2 : ℕ) * c ^ (2 * (b - 2)) ≤
      (1 / ((b - 1 : ℕ) : ℝ)) * a ^ (2 * (b - 1)) +
        (((b - 2 : ℕ) : ℝ) / ((b - 1 : ℕ) : ℝ)) * c ^ (2 * (b - 1)) := by
  have hr : 0 < b - 1 := by omega
  have hrR : (0 : ℝ) < (b - 1 : ℕ) := by exact_mod_cast hr
  have hweights : 1 / ((b - 1 : ℕ) : ℝ) +
      ((b - 2 : ℕ) : ℝ) / ((b - 1 : ℕ) : ℝ) = 1 := by
    rw [← add_div]
    apply (div_eq_one_iff_eq hrR.ne').mpr
    exact_mod_cast (show 1 + (b - 2) = b - 1 by omega)
  have h := Real.geom_mean_le_arith_mean2_weighted
    (show (0 : ℝ) ≤ 1 / ((b - 1 : ℕ) : ℝ) by positivity)
    (show (0 : ℝ) ≤ ((b - 2 : ℕ) : ℝ) / ((b - 1 : ℕ) : ℝ) by positivity)
    (pow_nonneg ha (2 * (b - 1))) (pow_nonneg hc (2 * (b - 1))) hweights
  have haeq : (a ^ (2 * (b - 1))) ^ (1 / ((b - 1 : ℕ) : ℝ)) = a ^ (2 : ℕ) := by
    simpa only [Nat.cast_one, Nat.mul_one] using rpow_even_nat_div ha hr 1
  rw [haeq, rpow_even_nat_div hc hr (b - 2)] at h
  exact h

#print axioms integral_moment_step
#print axioms collision_young

end LambertDigits.Primes.ShortSums
