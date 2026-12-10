/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfCorrelationScales
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfCorrelationFinite

/-! Uniform polynomial-scale correlations, with a genuine little-o witness. -/
namespace LambertDigits.Correlation.Construction
open LambertDigits.Correlation.Interface Filter
open scoped Topology
noncomputable section

/-- Paper: prop:half-import (Proposition E.16(i)), the free distance
    threshold yields a single uniform error o(lambda^(-2)) for every
    allowed pair of shifts, local values, prefix and dyadic interval. -/
theorem polynomialCorrelation_of_distanceCriterion (hD : DistanceCriterion) :
    ∃ C_AS : ℝ, 0 < C_AS ∧ ∃ error : ℝ → ℝ,
      Tendsto (fun X => (lam X) ^ (2 : ℕ) * error X) atTop (𝓝 0) ∧
      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ g₁ g₂ : ℕ → ℂ,
        PositiveBoundedMultiplicative g₁ → PositiveBoundedMultiplicative g₂ →
        DistanceLowerBound g₁ (X ^ (2 : ℕ)) (Real.log X ^ (1 / 125 : ℝ))
          (C_AS * Real.log (lam X) - 1) →
        ∀ (r h₁ h₂ : ℤ), h₁ ≠ h₂ →
          |(h₁ : ℝ)| ≤ halfShiftRadius X → |(h₂ : ℝ)| ≤ halfShiftRadius X →
          ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
            ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r 1 0 ⌊u⌋₊‖ / u ≤ error X ∧
            ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r 1 ⌊u⌋₊ ⌊2 * u⌋₊‖ / u ≤ error X := by
  obtain ⟨A₀,τ,C,L₀,hA₀,hτ,hτsmall,hC,hL₀,hcriterion⟩ := shiftedDistanceCriterion hD
  let K := 400 + 400 / τ
  have hK : 400 ≤ K := by
    dsimp [K]
    have hh : (0 : ℝ) ≤ 400 / τ := by positivity
    linarith
  have hprod : K * τ = 400 * τ + 400 := by dsimp [K]; field_simp <;> ring
  have hKT : 2 < K * τ := by rw [hprod]; linarith
  let C_AS := 24*K+1
  have hC_AS : 0 < C_AS := by dsimp [C_AS]; linarith
  let error := fun X : ℝ => 5*C*(halfPolynomialScale K X)^(-τ) + halfShiftRadius X / Real.sqrt X
  have herr : Tendsto (fun X => (lam X) ^ (2 : ℕ) * error X) atTop (𝓝 0) := by
    have hh := ((halfPolynomialSaving_tendsto_zero hKT).const_mul (5*C)).add
      halfShiftRadius_weighted_tendsto_zero
    have hh' : Tendsto (fun X : ℝ => 5*C*((lam X) ^ (2 : ℕ) * (halfPolynomialScale K X)^(-τ)) +
        (lam X) ^ (2 : ℕ) * halfShiftRadius X / Real.sqrt X) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_add] using hh
    apply hh'.congr'
    exact Eventually.of_forall (fun X => by dsimp [error]; ring)
  obtain ⟨Xg,hg⟩ := eventually_atTop.mp (halfPolynomialScale_eventually hK A₀ hA₀ L₀)
  obtain ⟨Xl,hl⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_lam).eventually_ge_atTop 1)
  obtain ⟨Xp,hp⟩ := eventually_atTop.mp (tendsto_lam.eventually_gt_atTop 0)
  refine ⟨C_AS,hC_AS,error,herr,max (Real.exp (Real.exp 1)) (max Xg (max Xl Xp)),
    le_max_left _ _,?_⟩
  intro X hXX g₁ g₂ hg₁ hg₂ hdist r h₁ h₂ hneq hh₁ hh₂ u hu huX
  have hr := (le_max_right _ _).trans hXX
  have hXg := (le_max_left _ _).trans hr
  have hXl := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hXp := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
  obtain ⟨hL,hX,hscale,hgeom,hgap,hRsmall,hsqrt⟩ := hg X hXg
  have hlog := hl X hXl
  dsimp only [Function.comp_def] at hlog
  have hlam := hp X hXp
  have hbudget : 24 * Real.log (halfPolynomialScale K X) ≤ C_AS * Real.log (lam X) - 1 := by
    rw [halfPolynomialScale,Real.log_rpow hlam]
    dsimp only [C_AS]
    nlinarith
  exact hcriterion (halfPolynomialScale K X) X (halfShiftRadius X) hL hX hscale
    (halfShiftRadius_nonneg X) hRsmall hgap hsqrt g₁ g₂ hg₁ hg₂
    (distanceLowerBound_mono hdist hgeom.modulus_upper hbudget) r h₁ h₂ hneq hh₁ hh₂ u hu huX

/-- Paper: prop:half-import (Proposition E.16(i)), the square-root
    branch eventually exceeds every fixed logarithmic distance budget. -/
theorem halfRoot_dominates_log (C : ℝ) (hC : 0 < C) :
    ∀ᶠ X : ℝ in atTop, C * Real.log (lam X) ≤ Real.sqrt (lam X) / 20 := by
  have hs := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show 0 < 1 / (20*C) by positivity)
  filter_upwards [tendsto_lam.eventually hs,tendsto_lam.eventually_ge_atTop 1]
    with X hsmall hlam
  have hlam0 : 0 < lam X := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hlam),Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hlam0 _),← Real.sqrt_eq_rpow] at hsmall
  have hh := mul_le_mul_of_nonneg_left hsmall hC.le
  have heq : C * (1/(20*C)*Real.sqrt (lam X)) = Real.sqrt (lam X)/20 := by field_simp <;> ring
  exact hh.trans_eq heq

#print axioms polynomialCorrelation_of_distanceCriterion
#print axioms halfRoot_dominates_log
end
end LambertDigits.Correlation.Construction
