/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.Normalization
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PartialScales
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.Top
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.TopPrefix

/-! # Partially active AS from the free criterion and the half-cutoff distance

The ordered-shift and endpoint arguments are reused from `Correlation/Top.lean`.
Only the source of the prefix estimate changes. The final constant is
chosen before the density parameter, as required by Theorem E.1.
-/

namespace LambertDigits.Correlation.Construction

open LambertDigits.Correlation.Interface Filter
open scoped Topology

noncomputable section

/-- Paper: thm:AS (Theorem E.1). The distance criterion and the exact
half-cutoff bound imply the full partial correlation bound, with one C
chosen before κ and with all progression, shift and interval quantifiers. -/
theorem partialCorrelationBound_of_distance (hD : DistanceCriterion) :
    ∃ C : ℝ, 0 < C ∧
      ∀ κ : ℝ, 0 < κ → PartialPrimeDistance κ → PartialCorrelationBound C κ := by
  obtain ⟨A₀, τ, C, L₀, hA₀, hτ, hτsmall, hC, hL₀, hcriterion⟩ := hD
  refine ⟨5 * C + 1, by positivity, ?_⟩
  intro κ hκ hprime
  let b := partialScaleExponent κ
  let a := asExponent b τ
  have hb : 0 < b := partialScaleExponent_pos hκ
  have ha : 0 < a := asExponent_pos hb hτ
  refine ⟨a, ha, ?_⟩
  intro A hA B hB
  obtain ⟨Xp, hXp, hp⟩ := hprime A hA B hB
  obtain ⟨Xg, hg⟩ := eventually_atTop.mp (partialScale_eventually hκ A₀ L₀)
  obtain ⟨Xt, ht⟩ := eventually_atTop.mp (as_eventual_scale_bounds hb hτ hτsmall)
  refine ⟨max Xp (max Xg Xt), hXp.trans (le_max_left _ _), ?_⟩
  intro X hXX P₀ hP₀ g₁ g₂ ϑ hg₁ hg₂ hactive haway r h₁ h₂ ℓ
    hℓpos hℓ hneq hh₁ hh₂ u hu huX
  have hXpX : Xp ≤ X := (le_max_left _ _).trans hXX
  have hXgX : Xg ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hXX)
  have hXtX : Xt ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hXX)
  obtain ⟨hLlarge, hgeom, hscale⟩ := hg X hXgX
  obtain ⟨hX, hXsqrt, hRone, hgap, hRsmall, hboundary⟩ := ht X hXtX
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
  have hactive' : PartialPrimeValues P₀ A X f₁ ϑ :=
    partialPrimeValues_zeroNormalize hactive
  have hℓR : (ℓ : ℝ) ≤ asRadius (asExponent b τ) X := hℓ
  have hℓL : (ℓ : ℝ) ≤ asRadius b X ^ (1 / 100 : ℝ) := by
    have hR0 := (asRadius_pos (asExponent b τ) X).le
    linarith
  have hordered : ∀ (fMinus fPlus : ℕ → ℂ) (m k : ℤ), m < k →
      UnitBoundedMultiplicative fMinus → UnitBoundedMultiplicative fPlus →
      (PartialPrimeValues P₀ A X fMinus ϑ ∨ PartialPrimeValues P₀ A X fPlus ϑ) →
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
      · exact Or.inl (partialDistance_at_scale hgeom
          (hp X hXpX P₀ hP₀ fMinus ϑ (positiveBounded_of_normalized hfMinus) hmAct haway))
      · exact Or.inr (partialDistance_at_scale hgeom
          (hp X hXpX P₀ hP₀ fPlus ϑ (positiveBounded_of_normalized hfPlus) hpAct haway))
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
    · exact hordered f₁ f₂ h₁ h₂ hlt hf₁ hf₂ (Or.inl hactive') hh₁ hh₂
    · have hs := hordered f₂ f₁ h₂ h₁ hgt hf₂ hf₁ (Or.inr hactive') hh₂ hh₁
      simpa only [progressionCorrelationSum_swap f₂ f₁ h₂ h₁ r ℓ] using hs
  simpa only [f₁, f₂, progressionSum_zeroNormalize] using hresult

/-- Paper: thm:AS (Theorem E.1), preserving one absolute C for all
noncritical positive densities from their half-cutoff estimates. -/
theorem partialUniform_of_distance (hD : DistanceCriterion)
    (hprime : ∀ κ : ℝ, 0 < κ → κ ≤ 1 → κ ≠ (1 / 2 : ℝ) → PartialPrimeDistance κ) :
    TheoremASPartialUniform := by
  obtain ⟨C, hC, hbound⟩ := partialCorrelationBound_of_distance hD
  exact ⟨C, hC, fun κ hκ hκone hκhalf => hbound κ hκ (hprime κ hκ hκone hκhalf)⟩

/-- Paper: thm:AS (Theorem E.1), fixed-density specialization of the
family with its common absolute constant. -/
theorem partialUniform_specialize (h : TheoremASPartialUniform)
    {κ : ℝ} (hκ : 0 < κ) (hκone : κ ≤ 1) (hκhalf : κ ≠ (1 / 2 : ℝ)) :
    TheoremASPartial κ := by
  obtain ⟨C, hC, hbound⟩ := h
  exact ⟨C, hC, hbound κ hκ hκone hκhalf⟩

#check @partialCorrelationBound_of_distance
#print axioms partialCorrelationBound_of_distance
#print axioms partialUniform_of_distance
#print axioms partialUniform_specialize

end
end LambertDigits.Correlation.Construction
