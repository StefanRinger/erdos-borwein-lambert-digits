/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PartialAssembly

/-! Uniform exponential correlations from an arbitrary square-root distance,
including the literal minus-one loss in the half-density lemma. -/
namespace LambertDigits.Correlation.Construction
open LambertDigits.Correlation.Interface Filter
open scoped Topology
noncomputable section

/-- Paper: prop:half-import (Proposition E.16), the exponential correlation
    step under a general distance lower bound. The absolute C is chosen
    before the distance coefficient, and no active-density assumption enters. -/
theorem exponentialCorrelation_of_distanceCriterion (hD : DistanceCriterion) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
      ∃ a X₀ : ℝ, 0 < a ∧ Real.exp (Real.exp 1) ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ g₁ g₂ : ℕ → ℂ,
        PositiveBoundedMultiplicative g₁ → PositiveBoundedMultiplicative g₂ →
        DistanceLowerBound g₁ (X ^ (2 : ℕ)) (Real.log X ^ (1 / 125 : ℝ))
          (δ * Real.sqrt (lam X) - 1) →
        ∀ (r h₁ h₂ : ℤ) (ℓ : ℕ), 1 ≤ ℓ →
          (ℓ : ℝ) ≤ Real.exp (a * Real.sqrt (lam X)) → h₁ ≠ h₂ →
          |(h₁ : ℝ)| ≤ Real.exp (a * Real.sqrt (lam X)) →
          |(h₂ : ℝ)| ≤ Real.exp (a * Real.sqrt (lam X)) →
          ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
            (ℓ : ℝ) / u * ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r ℓ 0 ⌊u⌋₊‖ ≤
              C * Real.exp (-(a * Real.sqrt (lam X))) ∧
            (ℓ : ℝ) / u * ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r ℓ ⌊u⌋₊ ⌊2 * u⌋₊‖ ≤
              C * Real.exp (-(a * Real.sqrt (lam X))) := by
  obtain ⟨A₀, τ, C, L₀, hA₀, hτ, hτsmall, hC, hL₀, hcriterion⟩ := hD
  refine ⟨5 * C + 1, by positivity, ?_⟩
  intro δ hδ
  let b := partialScaleExponent (4 * δ)
  let a := asExponent b τ
  have hκ : 0 < 4 * δ := by positivity
  have hb : 0 < b := partialScaleExponent_pos hκ
  have ha : 0 < a := asExponent_pos hb hτ
  obtain ⟨Xg, hg⟩ := eventually_atTop.mp (partialScale_eventually hκ A₀ L₀)
  obtain ⟨Xt, ht⟩ := eventually_atTop.mp (as_eventual_scale_bounds hb hτ hτsmall)
  obtain ⟨Xd, hd⟩ := eventually_atTop.mp
    (tendsto_sqrt_lam.eventually_ge_atTop (2 / δ))
  refine ⟨a, max (Real.exp (Real.exp 1)) (max Xg (max Xt Xd)), ha, le_max_left _ _, ?_⟩
  intro X hXX g₁ g₂ hg₁ hg₂ hdist r h₁ h₂ ℓ hℓpos hℓ hneq hh₁ hh₂ u hu huX
  have hrest := (le_max_right _ _).trans hXX
  have hXgX : Xg ≤ X := (le_max_left _ _).trans hrest
  have hXtX : Xt ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hrest)
  have hXdX : Xd ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hrest)
  obtain ⟨hLlarge, hgeom, hscale⟩ := hg X hXgX
  obtain ⟨hX, hXsqrt, hRone, hgap, hRsmall, hboundary⟩ := ht X hXtX
  have hbudget : 24 * Real.log (siScale b X) ≤ δ * Real.sqrt (lam X) - 1 := by
    have hh := (div_le_iff₀ hδ).mp (hd X hXdX)
    dsimp only [b]
    rw [partialScale_distance_budget]
    nlinarith
  rcases positiveMultiplicative_one_cases hg₁ with hz₁ | hone₁
  · simp only [progressionSum_zero_left g₂ (fun n hn => positiveMultiplicative_zero hg₁ hz₁ hn),
      norm_zero, mul_zero]
    constructor <;> positivity
  rcases positiveMultiplicative_one_cases hg₂ with hz₂ | hone₂
  · simp only [progressionSum_zero_right g₁ (fun n hn => positiveMultiplicative_zero hg₂ hz₂ hn),
      norm_zero, mul_zero]
    constructor <;> positivity
  let f₁ := zeroNormalize g₁
  let f₂ := zeroNormalize g₂
  have hf₁ : UnitBoundedMultiplicative f₁ := zeroNormalize_multiplicative hg₁ hone₁
  have hf₂ : UnitBoundedMultiplicative f₂ := zeroNormalize_multiplicative hg₂ hone₂
  have hdist' := distanceLowerBound_zeroNormalize hdist
  have hℓR : (ℓ : ℝ) ≤ asRadius (asExponent b τ) X := hℓ
  have hℓL : (ℓ : ℝ) ≤ asRadius b X ^ (1 / 100 : ℝ) := by
    have hR0 := (asRadius_pos (asExponent b τ) X).le
    linarith
  have hordered : ∀ (fMinus fPlus : ℕ → ℂ) (m k : ℤ), m < k →
      UnitBoundedMultiplicative fMinus → UnitBoundedMultiplicative fPlus →
      (DistanceLowerBound fMinus (X ^ (2 : ℕ)) (Real.log X ^ (1 / 125 : ℝ))
          (δ * Real.sqrt (lam X) - 1) ∨
       DistanceLowerBound fPlus (X ^ (2 : ℕ)) (Real.log X ^ (1 / 125 : ℝ))
          (δ * Real.sqrt (lam X) - 1)) →
      |(m : ℝ)| ≤ asRadius a X → |(k : ℝ)| ≤ asRadius a X →
      (ℓ : ℝ) / u * ‖progressionCorrelationSum fMinus fPlus m k r ℓ 0 ⌊u⌋₊‖ ≤
          (5 * C + 1) * Real.exp (-(a * Real.sqrt (lam X))) ∧
      (ℓ : ℝ) / u * ‖progressionCorrelationSum fMinus fPlus m k r ℓ ⌊u⌋₊ ⌊2 * u⌋₊‖ ≤
          (5 * C + 1) * Real.exp (-(a * Real.sqrt (lam X))) := by
    intro fMinus fPlus m k hmk hfMinus hfPlus hact hm hk
    let h : ℕ := (k - m).toNat
    have hhcast : (h : ℤ) = k - m := Int.toNat_of_nonneg (by omega)
    have hhpos : 1 ≤ h := by omega
    have heq : m + (h : ℤ) = k := by omega
    have hhr : (h : ℝ) = (k : ℝ) - (m : ℝ) := by exact_mod_cast hhcast
    have hhbound : (h : ℝ) ≤ 2 * asRadius a X := by
      rcases abs_le.mp hm with ⟨hmlo, hmhi⟩
      rcases abs_le.mp hk with ⟨hklo, hkhi⟩
      linarith
    have hhL : (h : ℝ) ≤ asRadius b X ^ (1 / 100 : ℝ) := hhbound.trans hgap
    have hd : DistanceLowerBound fMinus (X ^ (2 : ℕ))
        ((2 * siScale b X) ^ (5 : ℕ)) (24 * Real.log (siScale b X)) ∨
        DistanceLowerBound fPlus (X ^ (2 : ℕ))
        ((2 * siScale b X) ^ (5 : ℕ)) (24 * Real.log (siScale b X)) := by
      rcases hact with hmAct | hpAct
      · exact Or.inl (distanceLowerBound_mono hmAct hgeom.modulus_upper hbudget)
      · exact Or.inr (distanceLowerBound_mono hpAct hgeom.modulus_upper hbudget)
    have hpref : ∀ x : ℝ, Real.sqrt X / 2 ≤ x → x ≤ 3 * X →
        ‖pPrefix fMinus fPlus h ℓ (r + m) x‖ ≤
          C * x * Real.exp (-(b * τ * Real.sqrt (lam X))) := by
      intro x hxlo hxhi
      have hxpos : 0 < x := (div_pos (Real.sqrt_pos.mpr hX) (by norm_num)).trans_le hxlo
      have hc := hcriterion (siScale b X) hLlarge X hX hscale x hxlo hxhi
        fMinus fPlus (positiveBounded_of_normalized hfMinus)
        (positiveBounded_of_normalized hfPlus) hd h ℓ (r + m)
        hhpos hhL hℓpos hℓL
      have hc' := (div_le_iff₀ hxpos).mp hc
      change ‖pPrefix fMinus fPlus h ℓ (r + m) x‖ ≤
        C * (siScale b X) ^ (-τ) * x at hc'
      calc
        _ ≤ C * (siScale b X) ^ (-τ) * x := hc'
        _ = C * x * Real.exp (-(b * τ * Real.sqrt (lam X))) := by
          rw [topPrefix_saving_eq]
          ring
    have hx := ordered_progression_estimates hfMinus.1 hfPlus.1 hb hτ hC
      hX hXsqrt hRsmall hboundary h ℓ r m hℓR hm hu huX hpref
    simpa only [heq] using hx
  have hresult :
      (ℓ : ℝ) / u * ‖progressionCorrelationSum f₁ f₂ h₁ h₂ r ℓ 0 ⌊u⌋₊‖ ≤
          (5 * C + 1) * Real.exp (-(a * Real.sqrt (lam X))) ∧
      (ℓ : ℝ) / u * ‖progressionCorrelationSum f₁ f₂ h₁ h₂ r ℓ ⌊u⌋₊ ⌊2 * u⌋₊‖ ≤
          (5 * C + 1) * Real.exp (-(a * Real.sqrt (lam X))) := by
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · exact hordered f₁ f₂ h₁ h₂ hlt hf₁ hf₂ (Or.inl hdist') hh₁ hh₂
    · have hs := hordered f₂ f₁ h₂ h₁ hgt hf₂ hf₁ (Or.inr hdist') hh₂ hh₁
      simpa only [progressionCorrelationSum_swap f₂ f₁ h₂ h₁ r ℓ] using hs
  simpa only [f₁, f₂, progressionSum_zeroNormalize] using hresult

#print axioms exponentialCorrelation_of_distanceCriterion
end
end LambertDigits.Correlation.Construction
