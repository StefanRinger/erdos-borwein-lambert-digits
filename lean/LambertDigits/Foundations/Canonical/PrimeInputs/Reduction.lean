import LambertDigits.Foundations.Canonical.PrimeInputs.Assumptions
import LambertDigits.PrimeInputs.Parameter
import LambertDigits.PrimeInputs.CorrelationIntegral

/-! # TT 3.1(ii) and the prime distance imply Proposition

The only analytic input besides TT here is (3.58). All constants are
chosen before A. The functions remain fixed throughout the u integral.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace LambertDigits.PrimeInputs

/-- The pure reduction step, with no additional analytic assumption of our own. -/
theorem correlation_import_from_tt_and_prime_distance
    (hTT : TaoTeraevainen31ii) (hPrim : primeDistance) :
    LambertDigits.Collision.correlationImport := by
  obtain ⟨c, K, C_E, C_K, H, hc, hK, hCE, hCK, hH, hTT⟩ := hTT
  obtain ⟨c₁, hc₁, hPrim⟩ := hPrim
  let a := choiceA c₁ c
  let C := 2 * C_E + C_K / 2
  have ha : 0 < a := choice_a_pos hc₁ hc
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨a, C, ha, hC, ?_⟩
  intro A hA
  obtain ⟨X_P, hXP, hPrim⟩ := hPrim A hA
  obtain ⟨X_B, hBounds⟩ :=
    eventually_atTop.mp (eventually_parameter_bounds hc₁ hc hH K)
  refine ⟨max (max X_P X_B) 2,
    hXP.trans ((le_max_left X_P X_B).trans (le_max_left _ _)), ?_⟩
  intro X hX g₁ g₂ ϑ hg₁ hg₂ hp hϑ
  have hXPX : X_P ≤ X :=
    (le_max_left X_P X_B).trans ((le_max_left _ _).trans hX)
  have hXBX : X_B ≤ X :=
    (le_max_right X_P X_B).trans ((le_max_left _ _).trans hX)
  have hXTX : 2 ≤ X := (le_max_right _ _).trans hX
  obtain ⟨hX1, _hlambda, hL1, hLlog, hKL, hWrange, hShift, hSqrt, hDecay⟩ :=
    hBounds X hXBX
  have hM := hPrim X hXPX g₁ ϑ ⟨hg₁, hp, hϑ⟩
  have hNonpret : K * choiceL c₁ X ≤
      Real.exp (M g₁ (X ^ (2 : ℕ)) (modulusBound X)) :=
    hKL.trans (Real.exp_le_exp.mpr hM)
  obtain ⟨E, hE, hEI, hEmass, hGood⟩ :=
    hTT X hXTX g₁ g₂ hg₁ hg₂ (choiceL c₁ X) hL1 hLlog hNonpret
  intro W b h₁ h₂ hW hWa hb hh₁ hh₂ hne
  have hOff := hGood W b h₁ h₂ hW (hWa.trans hWrange)
    (hb.trans hShift) (hh₁.trans hShift) (hh₂.trans hShift) hne
  have hIntegral := correlation_integral_le g₁ g₂ hg₁.1 hg₂.1 hW b h₁ h₂
    hX1 (hWa.trans hSqrt) hCK.le (Real.rpow_nonneg (Real.exp_pos _).le _)
    hE hEI hEmass hOff
  exact hIntegral.trans (mul_le_mul_of_nonneg_left hDecay hC.le)

/-- The reduction contract. -/
theorem correlation_reduction : correlationReduction :=
  correlation_import_from_tt_and_prime_distance

#print axioms correlation_import_from_tt_and_prime_distance
#print axioms correlation_reduction

end LambertDigits.PrimeInputs
