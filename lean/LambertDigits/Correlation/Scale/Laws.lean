import LambertDigits.Correlation.Scale.CollisionConclusion
import LambertDigits.Correlation.Scale.PureLaws

noncomputable section
open Filter LambertDigits.Digits.Laws
open scoped Topology

namespace LambertDigits.Correlation.Scale

theorem hitting_laws_from_h_star (hH : LambertDigits.Correlation.Logarithmic.hStar) :
    hitLawTauScales elementaryMarkDensity ∧ hitLawMinusScales :=
  FromCollision.hitting_laws (collision_from_h_star hH)

theorem logarithmic_hitting_laws (hH : LambertDigits.Correlation.Logarithmic.hStar) :
    hitLawTauLog elementaryMarkDensity ∧ hitLawMinusLog :=
  FromCollision.logarithmic_hitting_laws (collision_from_h_star hH)

theorem logarithmic_circle_laws (hH : LambertDigits.Correlation.Logarithmic.hStar) :
    Tendsto (logCircleEmpirical 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) atTop
      (𝓝 (finiteCirclePush (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec))) ∧
    Tendsto (logCircleEmpirical 2 qTwo) atTop (𝓝 (finiteCirclePush unmarkedCircleLaw)) :=
  FromCollision.logarithmic_circle_laws (collision_from_h_star hH)

theorem erdos_borwein_scales_circle_law (hH : LambertDigits.Correlation.Logarithmic.hStar) :
    ∃ Y : Set ℝ, LogFullScaleSet Y ∧
      Tendsto (scaleCircleEmpirical 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))
        (atTop ⊓ 𝓟 Y)
        (𝓝 (finiteCirclePush (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec))) ∧
      Tendsto (uniformScaleCircleEmpirical 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))
        (atTop ⊓ 𝓟 Y)
        (𝓝 (probabilityCirclePush (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec))) :=
  FromCollision.erdos_borwein_scales_circle_law (collision_from_h_star hH)

theorem q_two_scales_circle_law (hH : LambertDigits.Correlation.Logarithmic.hStar) :
    ∃ Y : Set ℝ, LogFullScaleSet Y ∧
      Tendsto (scaleCircleEmpirical 2 qTwo) (atTop ⊓ 𝓟 Y)
        (𝓝 (finiteCirclePush unmarkedCircleLaw)) ∧
      Tendsto (uniformScaleCircleEmpirical 2 qTwo) (atTop ⊓ 𝓟 Y)
        (𝓝 (probabilityCirclePush unmarkedCircleLaw)) :=
  FromCollision.q_two_scales_circle_law (collision_from_h_star hH)

theorem erdosBorwein_word_law (hH : LambertDigits.Correlation.Logarithmic.hStar) (R v : ℕ) (hv : v < 2 ^ R) :
    Tendsto (logWordFrequencyReal 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v) atTop
      (𝓝 ((tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real
        (binaryWordInterval R v))) ∧
    binaryParityLower ^ R ≤
      (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real (binaryWordInterval R v) ∧
    (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real (binaryWordInterval R v) ≤
      binaryParityUpper ^ R :=
  FromCollision.erdosBorwein_word_law (collision_from_h_star hH) R v hv

theorem qTwo_word_law (hH : LambertDigits.Correlation.Logarithmic.hStar) (R v : ℕ) (hv : v < 2 ^ R) :
    Tendsto (logWordFrequencyReal 2 R qTwo v) atTop
      (𝓝 (unmarkedCircleLaw.real (binaryWordInterval R v))) ∧
    binaryParityLower ^ R ≤ unmarkedCircleLaw.real (binaryWordInterval R v) ∧
    unmarkedCircleLaw.real (binaryWordInterval R v) ≤ binaryParityUpper ^ R :=
  FromCollision.qTwo_word_law (collision_from_h_star hH) R v hv

theorem erdosBorwein_not_normal (hH : LambertDigits.Correlation.Logarithmic.hStar) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) :=
  FromCollision.erdosBorwein_not_normal (collision_from_h_star hH)

theorem qTwo_not_normal (hH : LambertDigits.Correlation.Logarithmic.hStar) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 qTwo :=
  FromCollision.qTwo_not_normal (collision_from_h_star hH)

theorem q_two_scales_word_laws (hH : LambertDigits.Correlation.Logarithmic.hStar) :
    ∃ 𝒴 : Set ℝ, LogFullScaleSet 𝒴 ∧ NeBot (atTop ⊓ 𝓟 𝒴) ∧
      ∀ R v : ℕ, v < 2 ^ R →
        Tendsto (scaleWordFrequency 2 R qTwo v) (atTop ⊓ 𝓟 𝒴)
          (𝓝 (unmarkedCircleLaw.real (binaryWordInterval R v))) ∧
        Tendsto (uniformScaleWordFrequency 2 R qTwo v) (atTop ⊓ 𝓟 𝒴)
          (𝓝 (unmarkedCircleLaw.real (binaryWordInterval R v))) ∧
        binaryParityLower ^ R ≤ unmarkedCircleLaw.real (binaryWordInterval R v) ∧
        unmarkedCircleLaw.real (binaryWordInterval R v) ≤ binaryParityUpper ^ R :=
  FromCollision.q_two_scales_word_laws (collision_from_h_star hH)

theorem erdos_borwein_scales_word_laws (hH : LambertDigits.Correlation.Logarithmic.hStar) :
    ∃ 𝒴 : Set ℝ, LogFullScaleSet 𝒴 ∧ NeBot (atTop ⊓ 𝓟 𝒴) ∧
      ∀ R v : ℕ, v < 2 ^ R →
        Tendsto (scaleWordFrequency 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v)
          (atTop ⊓ 𝓟 𝒴) (𝓝 ((tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real (binaryWordInterval R v))) ∧
        Tendsto (uniformScaleWordFrequency 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v)
          (atTop ⊓ 𝓟 𝒴) (𝓝 ((tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real (binaryWordInterval R v))) ∧
        binaryParityLower ^ R ≤ (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real (binaryWordInterval R v) ∧
        (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real (binaryWordInterval R v) ≤ binaryParityUpper ^ R :=
  FromCollision.erdos_borwein_scales_word_laws (collision_from_h_star hH)

theorem logarithmic_fourier_limits (hH : LambertDigits.Correlation.Logarithmic.hStar) (k : ℤ) :
    Tendsto (logMeanReal (fun m => phaseChar
      ((k : ℝ) * ((2 : ℝ) ^ m * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)))) atTop
      (𝓝 (fourierLimitTau elementaryMarkDensity k)) ∧
    Tendsto (logMeanReal (fun m => phaseChar ((k : ℝ) * ((2 : ℝ) ^ m * qTwo)))) atTop
      (𝓝 (fourierLimitMinus k)) :=
  FromCollision.logarithmic_fourier_limits (collision_from_h_star hH) k

#check @hitting_laws_from_h_star
#check @logarithmic_hitting_laws
#check @logarithmic_circle_laws
#check @erdos_borwein_scales_circle_law
#check @q_two_scales_circle_law
#check @erdosBorwein_word_law
#check @qTwo_word_law
#check @erdosBorwein_not_normal
#check @qTwo_not_normal
#check @q_two_scales_word_laws
#check @erdos_borwein_scales_word_laws
#check @logarithmic_fourier_limits

#print axioms hitting_laws_from_h_star
#print axioms logarithmic_hitting_laws
#print axioms logarithmic_circle_laws
#print axioms erdos_borwein_scales_circle_law
#print axioms q_two_scales_circle_law
#print axioms erdosBorwein_word_law
#print axioms qTwo_word_law
#print axioms erdosBorwein_not_normal
#print axioms qTwo_not_normal
#print axioms q_two_scales_word_laws
#print axioms erdos_borwein_scales_word_laws
#print axioms logarithmic_fourier_limits

end LambertDigits.Correlation.Scale
