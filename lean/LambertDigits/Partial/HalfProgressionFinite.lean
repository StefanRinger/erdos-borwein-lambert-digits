

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfCorrelationTranslation

/-! Arbitrary signed shifts from the free distance criterion. -/
namespace LambertDigits.Partial
open LambertDigits.Correlation.Construction LambertDigits.Correlation.Interface Filter
open scoped Topology
noncomputable section

/-- Paper: prop:half-import (Proposition E.16(i)), free auxiliary scale,
    exact signed shifts, any admitted positive progression modulus,
    and explicit uniform raw translation error. The constant and raw
    error are independent of the modulus. -/
theorem shiftedProgressionDistanceCriterion (hD : DistanceCriterion) :
    ∃ (A₀ : ℕ) (τ C L₀ : ℝ),
      1000 ≤ A₀ ∧ 0 < τ ∧ τ ≤ (1 / 100 : ℝ) ∧ 0 < C ∧ 2 ≤ L₀ ∧
      ∀ L X R : ℝ, L₀ ≤ L → 0 < X → L ^ A₀ ≤ Real.log X / 3 →
        0 ≤ R → R ≤ Real.sqrt X / 4 → 2 * R ≤ L ^ (1 / 100 : ℝ) →
        8 ≤ Real.sqrt X →
        ∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℝ) ≤ L ^ (1 / 100 : ℝ) →
        ∀ g₁ g₂ : ℕ → ℂ, PositiveBoundedMultiplicative g₁ →
          PositiveBoundedMultiplicative g₂ →
          DistanceLowerBound g₁ (X ^ (2 : ℕ)) ((2 * L) ^ (5 : ℕ)) (24 * Real.log L) →
          ∀ (r h₁ h₂ : ℤ), h₁ ≠ h₂ → |(h₁ : ℝ)| ≤ R → |(h₂ : ℝ)| ≤ R →
            ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
              ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r ℓ 0 ⌊u⌋₊‖ / u ≤
                5 * C * L ^ (-τ) + R / Real.sqrt X ∧
              ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r ℓ ⌊u⌋₊ ⌊2 * u⌋₊‖ / u ≤
                5 * C * L ^ (-τ) + R / Real.sqrt X := by
  obtain ⟨A₀,τ,C,L₀,hA₀,hτ,hτsmall,hC,hL₀,hcriterion⟩ := hD
  refine ⟨A₀,τ,C,L₀,hA₀,hτ,hτsmall,hC,hL₀,?_⟩
  intro L X R hL hX hscale hR0 hRsmall hgap hXsqrt ℓ hℓ hℓmax g₁ g₂ hg₁ hg₂ hdist r h₁ h₂ hneq hh₁ hh₂ u hu huX
  have hLtwo : 2 ≤ L := hL₀.trans hL
  have hLone : 1 ≤ L := by linarith
  have hE0 : 0 ≤ L ^ (-τ) := (Real.rpow_pos_of_pos (by linarith) _).le
  have herror0 : 0 ≤ 5 * C * L ^ (-τ) + R / Real.sqrt X := by positivity
  rcases positiveMultiplicative_one_cases hg₁ with hz₁ | hone₁
  · simp only [progressionSum_zero_left g₂ (fun n hn => positiveMultiplicative_zero hg₁ hz₁ hn),norm_zero,zero_div]
    exact ⟨herror0,herror0⟩
  rcases positiveMultiplicative_one_cases hg₂ with hz₂ | hone₂
  · simp only [progressionSum_zero_right g₁ (fun n hn => positiveMultiplicative_zero hg₂ hz₂ hn),norm_zero,zero_div]
    exact ⟨herror0,herror0⟩
  let f₁ := zeroNormalize g₁
  let f₂ := zeroNormalize g₂
  have hf₁ := zeroNormalize_multiplicative hg₁ hone₁
  have hf₂ := zeroNormalize_multiplicative hg₂ hone₂
  have hd' := distanceLowerBound_zeroNormalize hdist
  have hordered : ∀ (fMinus fPlus : ℕ → ℂ) (m k : ℤ), m < k →
      UnitBoundedMultiplicative fMinus → UnitBoundedMultiplicative fPlus →
      (DistanceLowerBound fMinus (X ^ (2 : ℕ)) ((2 * L) ^ (5 : ℕ)) (24 * Real.log L) ∨
       DistanceLowerBound fPlus (X ^ (2 : ℕ)) ((2 * L) ^ (5 : ℕ)) (24 * Real.log L)) →
      |(m : ℝ)| ≤ R → |(k : ℝ)| ≤ R →
      ‖progressionCorrelationSum fMinus fPlus m k r ℓ 0 ⌊u⌋₊‖ / u ≤
        5 * C * L ^ (-τ) + R / Real.sqrt X ∧
      ‖progressionCorrelationSum fMinus fPlus m k r ℓ ⌊u⌋₊ ⌊2 * u⌋₊‖ / u ≤
        5 * C * L ^ (-τ) + R / Real.sqrt X := by
    intro fMinus fPlus m k hmk hfMinus hfPlus hd hm hk
    let h : ℕ := (k-m).toNat
    have hhcast : (h : ℤ) = k-m := Int.toNat_of_nonneg (by omega)
    have hhpos : 1 ≤ h := by omega
    have heq : m+(h : ℤ)=k := by omega
    have hhr : (h : ℝ)=(k : ℝ)-(m : ℝ) := by exact_mod_cast hhcast
    have hhbound : (h : ℝ) ≤ L ^ (1/100 : ℝ) := by
      have hmlo := (abs_le.mp hm).1
      have hkhi := (abs_le.mp hk).2
      linarith
    have hpref : ∀ x : ℝ, Real.sqrt X / 2 ≤ x → x ≤ 3 * X →
        ‖pPrefix fMinus fPlus h ℓ (r+m) x‖ ≤ C*x*L^(-τ) := by
      intro x hxlo hxhi
      have hxpos : 0 < x := (div_pos (Real.sqrt_pos.mpr hX) (by norm_num)).trans_le hxlo
      have hh := hcriterion L hL X hX hscale x hxlo hxhi fMinus fPlus
        (positiveBounded_of_normalized hfMinus) (positiveBounded_of_normalized hfPlus)
        hd h ℓ (r+m) hhpos hhbound hℓ hℓmax
      have hh' := (div_le_iff₀ hxpos).mp hh
      change ‖pPrefix fMinus fPlus h ℓ (r+m) x‖ ≤ C*L^(-τ)*x at hh'
      nlinarith
    have hb := orderedCorrelation_prefix_estimates hfMinus.1 hfPlus.1 hC hX hXsqrt
      hR0 hE0 hRsmall h ℓ r m hm hu huX hpref
    rw [heq] at hb
    have hu0 : 0 < u := (Real.sqrt_pos.mpr hX).trans_le hu
    have herr : R/u ≤ R/Real.sqrt X :=
      div_le_div_of_nonneg_left hR0 (Real.sqrt_pos.mpr hX) hu
    constructor
    · calc
        _ ≤ (2*C*u*L^(-τ)+R)/u := div_le_div_of_nonneg_right hb.1 hu0.le
        _ = 2*C*L^(-τ)+R/u := by field_simp <;> ring
        _ ≤ 5*C*L^(-τ)+R/Real.sqrt X := by nlinarith
    · calc
        _ ≤ (5*C*u*L^(-τ))/u := div_le_div_of_nonneg_right hb.2 hu0.le
        _ = 5*C*L^(-τ) := by field_simp
        _ ≤ _ := le_add_of_nonneg_right (div_nonneg hR0 (Real.sqrt_nonneg X))
  have hresult :
      ‖progressionCorrelationSum f₁ f₂ h₁ h₂ r ℓ 0 ⌊u⌋₊‖ / u ≤ 5*C*L^(-τ)+R/Real.sqrt X ∧
      ‖progressionCorrelationSum f₁ f₂ h₁ h₂ r ℓ ⌊u⌋₊ ⌊2*u⌋₊‖ / u ≤ 5*C*L^(-τ)+R/Real.sqrt X := by
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · exact hordered f₁ f₂ h₁ h₂ hlt hf₁ hf₂ (Or.inl hd') hh₁ hh₂
    · have hh := hordered f₂ f₁ h₂ h₁ hgt hf₂ hf₁ (Or.inr hd') hh₂ hh₁
      simpa only [progressionCorrelationSum_swap f₂ f₁ h₂ h₁ r ℓ] using hh
  simpa only [f₁,f₂,progressionSum_zeroNormalize] using hresult

#print axioms shiftedProgressionDistanceCriterion
end
end LambertDigits.Partial
