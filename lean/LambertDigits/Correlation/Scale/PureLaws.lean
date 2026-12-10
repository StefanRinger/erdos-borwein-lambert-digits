import LambertDigits.Correlation.Scale.HittingLaws
import LambertDigits.Digits.Laws.ScalesWords

noncomputable section
open Filter LambertDigits.Digits.Laws
open scoped Topology

namespace LambertDigits.Correlation.Scale.FromCollision

theorem hitting_laws (hK : collisionFromLog) :
    hitLawTauScales elementaryMarkDensity ∧ hitLawMinusScales :=
  hitting_laws_from_collision hK

theorem logarithmic_hitting_laws (hK : collisionFromLog) :
    hitLawTauLog elementaryMarkDensity ∧ hitLawMinusLog :=
  ⟨hit_law_tau_scales_imp_log elementaryMarkDensity (hitting_laws hK).1,
    hit_law_minus_scales_imp_log (hitting_laws hK).2⟩

theorem logarithmic_circle_laws (hK : collisionFromLog) :
    Tendsto (logCircleEmpirical 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) atTop
      (𝓝 (finiteCirclePush (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec))) ∧
    Tendsto (logCircleEmpirical 2 qTwo) atTop (𝓝 (finiteCirclePush unmarkedCircleLaw)) :=
  ⟨erdosBorwein_two_log_circle_limit elementaryMarkDensity_spec
      (logarithmic_hitting_laws hK).1,
    qTwo_log_circle_limit (logarithmic_hitting_laws hK).2⟩

theorem erdos_borwein_scales_circle_law (hK : collisionFromLog) :
    ∃ Y : Set ℝ, LogFullScaleSet Y ∧
      Tendsto (scaleCircleEmpirical 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))
        (atTop ⊓ 𝓟 Y)
        (𝓝 (finiteCirclePush (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec))) ∧
      Tendsto (uniformScaleCircleEmpirical 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))
        (atTop ⊓ 𝓟 Y)
        (𝓝 (probabilityCirclePush (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec))) :=
  erdosBorwein_two_scale_circle_limits elementaryMarkDensity_spec (hitting_laws hK).1

theorem q_two_scales_circle_law (hK : collisionFromLog) :
    ∃ Y : Set ℝ, LogFullScaleSet Y ∧
      Tendsto (scaleCircleEmpirical 2 qTwo) (atTop ⊓ 𝓟 Y)
        (𝓝 (finiteCirclePush unmarkedCircleLaw)) ∧
      Tendsto (uniformScaleCircleEmpirical 2 qTwo) (atTop ⊓ 𝓟 Y)
        (𝓝 (probabilityCirclePush unmarkedCircleLaw)) :=
  qTwo_scale_circle_limits (hitting_laws hK).2

theorem erdosBorwein_word_law (hK : collisionFromLog) (R v : ℕ) (hv : v < 2 ^ R) :
    Tendsto (logWordFrequencyReal 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v) atTop
      (𝓝 ((tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real
        (binaryWordInterval R v))) ∧
    binaryParityLower ^ R ≤
      (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real (binaryWordInterval R v) ∧
    (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real (binaryWordInterval R v) ≤
      binaryParityUpper ^ R :=
  erdosBorwein_two_log_word_law elementaryMarkDensity_spec (logarithmic_hitting_laws hK).1 R v hv

theorem qTwo_word_law (hK : collisionFromLog) (R v : ℕ) (hv : v < 2 ^ R) :
    Tendsto (logWordFrequencyReal 2 R qTwo v) atTop
      (𝓝 (unmarkedCircleLaw.real (binaryWordInterval R v))) ∧
    binaryParityLower ^ R ≤ unmarkedCircleLaw.real (binaryWordInterval R v) ∧
    unmarkedCircleLaw.real (binaryWordInterval R v) ≤ binaryParityUpper ^ R :=
  qTwo_log_word_law (logarithmic_hitting_laws hK).2 R v hv

theorem erdosBorwein_not_normal (hK : collisionFromLog) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) :=
  LambertDigits.Digits.Laws.erdosBorwein_two_not_normal elementaryMarkDensity_spec
    (logarithmic_hitting_laws hK).1

theorem qTwo_not_normal (hK : collisionFromLog) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 qTwo :=
  LambertDigits.Digits.Laws.qTwo_not_normal (logarithmic_hitting_laws hK).2

theorem q_two_scales_word_laws (hK : collisionFromLog) :
    ∃ 𝒴 : Set ℝ, LogFullScaleSet 𝒴 ∧ NeBot (atTop ⊓ 𝓟 𝒴) ∧
      ∀ R v : ℕ, v < 2 ^ R →
        Tendsto (scaleWordFrequency 2 R qTwo v) (atTop ⊓ 𝓟 𝒴)
          (𝓝 (unmarkedCircleLaw.real (binaryWordInterval R v))) ∧
        Tendsto (uniformScaleWordFrequency 2 R qTwo v) (atTop ⊓ 𝓟 𝒴)
          (𝓝 (unmarkedCircleLaw.real (binaryWordInterval R v))) ∧
        binaryParityLower ^ R ≤ unmarkedCircleLaw.real (binaryWordInterval R v) ∧
        unmarkedCircleLaw.real (binaryWordInterval R v) ≤ binaryParityUpper ^ R :=
  qTwo_scale_word_laws (hitting_laws hK).2

theorem erdos_borwein_scales_word_laws (hK : collisionFromLog) :
    ∃ 𝒴 : Set ℝ, LogFullScaleSet 𝒴 ∧ NeBot (atTop ⊓ 𝓟 𝒴) ∧
      ∀ R v : ℕ, v < 2 ^ R →
        Tendsto (scaleWordFrequency 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v)
          (atTop ⊓ 𝓟 𝒴) (𝓝 ((tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real (binaryWordInterval R v))) ∧
        Tendsto (uniformScaleWordFrequency 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v)
          (atTop ⊓ 𝓟 𝒴) (𝓝 ((tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real (binaryWordInterval R v))) ∧
        binaryParityLower ^ R ≤ (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real (binaryWordInterval R v) ∧
        (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real (binaryWordInterval R v) ≤ binaryParityUpper ^ R :=
  erdosBorwein_two_scale_word_laws elementaryMarkDensity_spec (hitting_laws hK).1

theorem logarithmic_fourier_limits (hK : collisionFromLog) (k : ℤ) :
    Tendsto (logMeanReal (fun m => phaseChar
      ((k : ℝ) * ((2 : ℝ) ^ m * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)))) atTop
      (𝓝 (fourierLimitTau elementaryMarkDensity k)) ∧
    Tendsto (logMeanReal (fun m => phaseChar ((k : ℝ) * ((2 : ℝ) ^ m * qTwo)))) atTop
      (𝓝 (fourierLimitMinus k)) :=
  ⟨erdosBorwein_two_fourier_logReal_limit elementaryMarkDensity_spec
      (logarithmic_hitting_laws hK).1 k,
    qTwo_fourier_logReal_limit (logarithmic_hitting_laws hK).2 k⟩

#check @hitting_laws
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

#print axioms hitting_laws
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

end LambertDigits.Correlation.Scale.FromCollision
