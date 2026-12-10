import LambertDigits.Profiles.Adaptive.LocalClass
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! # The Poisson Gaussian characteristic-function limit at real intensities

The generic characteristic-function argument uses no profile-class hypothesis.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped Classical Topology NNReal
namespace LambertDigits.Profiles.Adaptive
set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:poissonmass (Lemma A.7), prop:bounded (Proposition F.33), Step 2.
The exact characteristic function of the centered normalized Poisson variable.
-/
theorem normalizedPoissonCharFun (r : ℝ≥0) (t : ℝ) :
    charFun ((poissonMeasure r).map
      (fun n : ℕ => ((n : ℝ) - r) / Real.sqrt r)) t =
      Complex.exp ((r : ℂ) *
        (Complex.exp (((t / Real.sqrt r : ℝ) : ℂ) * Complex.I) - 1 -
          ((t / Real.sqrt r : ℝ) : ℂ) * Complex.I)) := by
  have hmap : (poissonMeasure r).map
      (fun n : ℕ => ((n : ℝ) - r) / Real.sqrt r) =
      ((((poissonMeasure r).map (Nat.cast : ℕ → ℝ)).map
        (fun x : ℝ => x + (-(r : ℝ)))).map
        (fun x : ℝ => (Real.sqrt r)⁻¹ * x)) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) Measurable.of_discrete]
    congr 1
    funext n
    dsimp only [Function.comp_def]
    ring
  rw [hmap, charFun_map_mul, charFun_map_add_const,
    charFun_map_cast_poissonMeasure, ← Complex.exp_add]
  congr 1
  simp only [Real.inner_apply, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_inv, Complex.ofReal_div, div_eq_mul_inv]
  ring

/-- Paper: lem:poissonmass (Lemma A.7), prop:bounded (Proposition F.33), Step 2.
The third-order Taylor remainder suffices after multiplication by the
intensity: the normalized exponent has the Gaussian limit.
-/
theorem normalizedPoissonExponentTendsto (u : ℕ → ℝ)
    (hu : Tendsto u atTop atTop) (t : ℝ) :
    Tendsto (fun i => (u i : ℂ) *
      (Complex.exp (((t / Real.sqrt (u i) : ℝ) : ℂ) * Complex.I) - 1 -
        ((t / Real.sqrt (u i) : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 (-(t : ℂ) ^ 2 / 2)) := by
  by_cases ht : t = 0
  · subst t
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
  let z : ℕ → ℂ := fun i => ((t / Real.sqrt (u i) : ℝ) : ℂ) * Complex.I
  have hzlim : Tendsto z atTop (𝓝 0) := by
    have hr : Tendsto (fun i => t / Real.sqrt (u i)) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp hu).const_div_atTop t
    have hc := (Complex.continuous_ofReal.tendsto 0).comp hr
    simpa only [z, Function.comp_def, Complex.ofReal_zero, zero_mul] using
      hc.mul_const Complex.I
  have htaylor : Tendsto
      (fun w : ℂ => (Complex.exp w - 1 - w - w ^ 2 / 2) / w ^ 2)
      (𝓝 0) (𝓝 0) := by
    have hh := (Complex.exp_sub_sum_range_succ_isLittleO_pow 2).tendsto_div_nhds_zero
    convert hh using 1
    funext w
    simp only [Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.factorial_succ, Nat.factorial_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat, pow_zero, pow_one, zero_add, div_one]
    ring
  have hrem : Tendsto
      (fun i => (Complex.exp (z i) - 1 - z i - (z i) ^ 2 / 2) / (z i) ^ 2)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def] using htaylor.comp hzlim
  have hlim : Tendsto
      (fun i => (-(t : ℂ) ^ 2) *
        ((Complex.exp (z i) - 1 - z i - (z i) ^ 2 / 2) / (z i) ^ 2 + 1 / 2))
      atTop (𝓝 (-(t : ℂ) ^ 2 / 2)) := by
    convert (hrem.add_const (1 / 2)).const_mul (-(t : ℂ) ^ 2) using 1 <;> ring
  apply hlim.congr'
  filter_upwards [hu.eventually (eventually_gt_atTop 0)] with i hi
  have hspos : 0 < Real.sqrt (u i) := Real.sqrt_pos.2 hi
  have hsne : ((Real.sqrt (u i) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hspos.ne'
  have hune : (u i : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
  have hz : z i ≠ 0 := by
    dsimp [z]
    exact mul_ne_zero (by exact_mod_cast div_ne_zero ht hspos.ne') Complex.I_ne_zero
  have hsquare : ((Real.sqrt (u i) : ℝ) : ℂ) ^ 2 = (u i : ℂ) := by
    exact_mod_cast Real.sq_sqrt hi.le
  have hzsq : (u i : ℂ) * (z i) ^ 2 = -(t : ℂ) ^ 2 := by
    dsimp only [z]
    simp only [Complex.ofReal_div, mul_pow, div_pow, Complex.I_sq]
    rw [hsquare]
    field_simp
  change (-(t : ℂ) ^ 2) *
      ((Complex.exp (z i) - 1 - z i - (z i) ^ 2 / 2) / (z i) ^ 2 + 1 / 2) =
    (u i : ℂ) * (Complex.exp (z i) - 1 - z i)
  rw [← hzsq]
  field_simp
  <;> ring

/-- Paper: lem:poissonmass (Lemma A.7), prop:bounded (Proposition F.33), Step 2.
For every real intensity sequence tending to infinity, the one-dimensional
Poisson characteristic function tends to the standard Gaussian one.
-/
theorem normalizedPoissonCharFunTendsto (u : ℕ → ℝ≥0)
    (hu : Tendsto (fun i => (u i : ℝ)) atTop atTop) (t : ℝ) :
    Tendsto (fun i => charFun ((poissonMeasure (u i)).map
      (fun n : ℕ => ((n : ℝ) - u i) / Real.sqrt (u i))) t)
      atTop (𝓝 (charFun (gaussianReal 0 1) t)) := by
  simp_rw [normalizedPoissonCharFun]
  have h := Complex.continuous_exp.continuousAt.tendsto.comp
    (normalizedPoissonExponentTendsto (fun i => (u i : ℝ)) hu t)
  simpa only [Function.comp_def, charFun_gaussianReal, Complex.ofReal_zero,
    NNReal.coe_one, Complex.ofReal_one, mul_zero, zero_mul, one_mul, zero_sub, neg_div] using h

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.normalizedPoissonCharFun
#print axioms LambertDigits.Profiles.Adaptive.normalizedPoissonExponentTendsto
#print axioms LambertDigits.Profiles.Adaptive.normalizedPoissonCharFunTendsto
