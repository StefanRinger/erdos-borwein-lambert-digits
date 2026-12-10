import LambertDigits.Digits.Laws.Connection
import LambertDigits.Digits.Laws.ScalesLog
import LambertDigits.Digits.Laws.TailEndpoints
import LambertDigits.Digits.Laws.BaileyFourier
import LambertDigits.Digits.Laws.LogUniformDistribution
import LambertDigits.Digits.Laws.FourierConnection
import LambertDigits.Digits.Laws.WordEndpoints
import LambertDigits.Digits.Laws.ScalesSelection
import LambertDigits.Digits.Laws.Undilation
import LambertDigits.Digits.Laws.NormalReflection
import LambertDigits.Digits.Laws.MarksDensitiesExistence
import LambertDigits.Digits.Laws.ScalesWords

/-! All external mathematical inputs occur in the theorem statements.
The propositions used in these theorems are defined exclusively in
the assumptions module. In particular, no literature axiom is declared here.

The nonnormality argument needs no existence of a limit for the original
Fourier averages. Precisely their failure to converge to zero is
established beforehand in the assembly module.
-/

open Filter
open scoped Topology

namespace LambertDigits.Digits.Laws.Endpoints

/-- The canonical main theorem: mark densities are established elementarily;
the logarithmic hit count law is exactly the sole remaining external input. -/
theorem erdosBorwein_two_not_normal_from_hit_law
    (hT : hitLawTauLog elementaryMarkDensity) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) :=
  erdosBorwein_two_not_normal elementaryMarkDensity_spec hT

theorem erdosBorwein_two_not_normal_from_scale_hit_law
    (hT : hitLawTauScales elementaryMarkDensity) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) :=
  erdosBorwein_two_not_normal elementaryMarkDensity_spec
    (hit_law_tau_scales_imp_log elementaryMarkDensity hT)

/-- Requirement 3: the unmarked series, using only the logarithmic hit count law. -/
theorem qTwo_not_normal_from_log (hT : hitLawMinusLog) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 qTwo := qTwo_not_normal hT

/-- Requirement 4: E(2), with the logarithmic hit count law and the actual
natural mark densities from Lemma.
-/
theorem erdosBorwein_two_not_normal_from_log {π : MarkDensity}
    (hπ : marksDensities π) (hT : hitLawTauLog π) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) :=
  erdosBorwein_two_not_normal hπ hT

/-- Requirement 5: scale form implies logarithmic form, without a factor log 2. -/
theorem unmarked_scale_implies_log (hT : hitLawMinusScales) :
    hitLawMinusLog := hit_law_minus_scales_imp_log hT

/-- Requirement 5, marked form; existence of densities is not assumed
for the purely analytic transfer. -/
theorem marked_scale_implies_log (π : MarkDensity) (hT : hitLawTauScales π) :
    hitLawTauLog π := hit_law_tau_scales_imp_log π hT

theorem qTwo_not_normal_from_scale (hT : hitLawMinusScales) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 qTwo :=
  qTwo_not_normal (unmarked_scale_implies_log hT)

theorem erdosBorwein_two_not_normal_from_scale {π : MarkDensity}
    (hπ : marksDensities π) (hT : hitLawTauScales π) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) :=
  erdosBorwein_two_not_normal hπ (marked_scale_implies_log π hT)

/-- Requirement 6: the ordinary Fourier averages of the Bailey–Crandall
sequence fail to converge to zero under the same two inputs. -/
theorem baileyCrandall_mean_not_zero_from_log {π : MarkDensity}
    (hπ : marksDensities π) (hT : hitLawTauLog π) :
    ¬ Tendsto (fun N : ℕ =>
      (∑ d ∈ Finset.Icc 1 N, phaseChar (baileyCrandall d)) / (N : ℂ))
        atTop (𝓝 0) :=
  baileyCrandall_cesaro_not_tendsto_zero (erdosBorwein_two_log_not_tendsto_zero hπ hT)

theorem baileyCrandall_mean_not_zero_from_scale {π : MarkDensity}
    (hπ : marksDensities π) (hT : hitLawTauScales π) :
    ¬ Tendsto (fun N : ℕ =>
      (∑ d ∈ Finset.Icc 1 N, phaseChar (baileyCrandall d)) / (N : ℂ))
        atTop (𝓝 0) :=
  baileyCrandall_mean_not_zero_from_log hπ (marked_scale_implies_log π hT)

theorem baileyCrandall_not_uniform_from_log {π : MarkDensity}
    (hπ : marksDensities π) (hT : hitLawTauLog π) :
    ¬ IsEquidistributedModOne baileyCrandall :=
  baileyCrandall_not_equidistributed (erdosBorwein_two_log_not_tendsto_zero hπ hT)

theorem baileyCrandall_not_log_uniform_from_log {π : MarkDensity}
    (hπ : marksDensities π) (hT : hitLawTauLog π) :
    ¬ IsLogEquidistributedModOne baileyCrandall :=
  baileyCrandall_not_log_equidistributed (erdosBorwein_two_log_not_tendsto_zero hπ hT)

/-- Extension 7: existence of a limit at every integer frequency, in the
exact integer mark product formula of the paper. -/
theorem erdosBorwein_all_fourier_limits {π : MarkDensity}
    (hπ : marksDensities π) (hT : hitLawTauLog π) (k : ℤ) :
    Tendsto (logMeanReal (fun m => phaseChar
      ((k : ℝ) * ((2 : ℝ) ^ m * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))))
      atTop (𝓝 (∏' j : ℕ, Complex.exp (∑' u : ℕ,
        (integerMarkDensity π hπ u : ℂ) *
          (phaseChar ((k : ℝ) * (u : ℝ) / (2 : ℝ) ^ (j + 1)) - 1)))) :=
  erdosBorwein_two_fourier_logReal_limit_integer_marks hπ hT k

/-- Extension 8: logarithmic frequency of every word and explicit p/q bounds. -/
theorem erdosBorwein_word_law {π : MarkDensity}
    (hπ : marksDensities π) (hT : hitLawTauLog π)
    (R v : ℕ) (hv : v < 2 ^ R) :
    Tendsto (logWordFrequencyReal 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v) atTop
      (𝓝 ((tauCircleLaw π hπ).real (binaryWordInterval R v))) ∧
    binaryParityLower ^ R ≤ (tauCircleLaw π hπ).real (binaryWordInterval R v) ∧
    (tauCircleLaw π hπ).real (binaryWordInterval R v) ≤ binaryParityUpper ^ R :=
  erdosBorwein_two_log_word_law hπ hT R v hv

theorem qTwo_word_law (hT : hitLawMinusLog) (R v : ℕ) (hv : v < 2 ^ R) :
    Tendsto (logWordFrequencyReal 2 R qTwo v) atTop
      (𝓝 (unmarkedCircleLaw.real (binaryWordInterval R v))) ∧
    binaryParityLower ^ R ≤ unmarkedCircleLaw.real (binaryWordInterval R v) ∧
    unmarkedCircleLaw.real (binaryWordInterval R v) ≤ binaryParityUpper ^ R :=
  qTwo_log_word_law hT R v hv

theorem erdosBorwein_every_word_infinite {π : MarkDensity}
    (hπ : marksDensities π) (hT : hitLawTauLog π)
    (R v : ℕ) (hv : v < 2 ^ R) :
    Set.Infinite {m : ℕ | LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 2 R
      (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) m = v} :=
  erdosBorwein_two_every_binary_word_infinite hπ hT R v hv

theorem qTwo_every_word_infinite (hT : hitLawMinusLog)
    (R v : ℕ) (hv : v < 2 ^ R) :
    Set.Infinite {m : ℕ | LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 2 R qTwo m = v} :=
  qTwo_every_binary_word_infinite hT R v hv

/-- Extension 10: sign reversal and absolute value in the original normality definition. -/
theorem normality_absolute_value {B : ℕ} (hB : 2 ≤ B) (x : ℝ) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B |x| ↔ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x :=
  isNormal_abs_iff hB x

/-- The ordinary Bailey–Crandall contradiction also canonically needs
no additional density assumption. -/
theorem baileyCrandall_mean_not_zero_from_hit_law
    (hT : hitLawTauLog elementaryMarkDensity) :
    ¬ Tendsto (fun N : ℕ =>
      (∑ d ∈ Finset.Icc 1 N, phaseChar (baileyCrandall d)) / (N : ℂ))
        atTop (𝓝 0) :=
  baileyCrandall_mean_not_zero_from_log elementaryMarkDensity_spec hT

theorem baileyCrandall_not_uniform_from_hit_law
    (hT : hitLawTauLog elementaryMarkDensity) :
    ¬ IsEquidistributedModOne baileyCrandall :=
  baileyCrandall_not_uniform_from_log elementaryMarkDensity_spec hT

theorem erdosBorwein_every_word_infinite_from_hit_law
    (hT : hitLawTauLog elementaryMarkDensity)
    (R v : ℕ) (hv : v < 2 ^ R) :
    Set.Infinite {m : ℕ | LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 2 R
      (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) m = v} :=
  erdosBorwein_every_word_infinite elementaryMarkDensity_spec hT R v hv

/-- The canonical complete product formula with only the hit assumption. -/
theorem erdosBorwein_all_fourier_limits_from_hit_law
    (hT : hitLawTauLog elementaryMarkDensity) (k : ℤ) :
    Tendsto (logMeanReal (fun m => phaseChar
      ((k : ℝ) * ((2 : ℝ) ^ m * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))))
      atTop (𝓝 (∏' j : ℕ, Complex.exp (∑' u : ℕ,
        (integerMarkDensity elementaryMarkDensity elementaryMarkDensity_spec u : ℂ) *
          (phaseChar ((k : ℝ) * (u : ℝ) / (2 : ℝ) ^ (j + 1)) - 1)))) :=
  erdosBorwein_all_fourier_limits elementaryMarkDensity_spec hT k

/-- Canonical word laws: logarithmic frequencies and the two explicit bounds. -/
theorem erdosBorwein_word_law_from_hit_law
    (hT : hitLawTauLog elementaryMarkDensity)
    (R v : ℕ) (hv : v < 2 ^ R) :
    Tendsto (logWordFrequencyReal 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v) atTop
      (𝓝 ((tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real
        (binaryWordInterval R v))) ∧
    binaryParityLower ^ R ≤
      (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real
        (binaryWordInterval R v) ∧
    (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real
      (binaryWordInterval R v) ≤ binaryParityUpper ^ R :=
  erdosBorwein_word_law elementaryMarkDensity_spec hT R v hv

/-- An explicit positive bound separates the limit from zero. -/
theorem erdosBorwein_fourier_limit_norm_lower (k : ℤ) :
    Real.exp (-(8 * Real.pi * |(k : ℝ)|)) ≤
      ‖fourierLimitTau elementaryMarkDensity k‖ :=
  norm_fourierLimitTau_ge elementaryMarkDensity_spec k

/-- Theorem, canonical form: both dyadic orbit measures on exactly
one logarithmically full scale set, including actual equal weighting.
-/
theorem erdosBorwein_scale_circle_law_from_hit_law
    (hT : hitLawTauScales elementaryMarkDensity) :
    ∃ 𝒴 : Set ℝ, LogFullScaleSet 𝒴 ∧
      Tendsto (scaleCircleEmpirical 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))
        (atTop ⊓ 𝓟 𝒴)
        (𝓝 (finiteCirclePush
          (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec))) ∧
      Tendsto (uniformScaleCircleEmpirical 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))
        (atTop ⊓ 𝓟 𝒴)
        (𝓝 (probabilityCirclePush
          (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec))) :=
  erdosBorwein_two_scale_circle_limits elementaryMarkDensity_spec hT

theorem qTwo_scale_circle_law_from_hit_law (hT : hitLawMinusScales) :
    ∃ 𝒴 : Set ℝ, LogFullScaleSet 𝒴 ∧
      Tendsto (scaleCircleEmpirical 2 qTwo) (atTop ⊓ 𝓟 𝒴)
        (𝓝 (finiteCirclePush unmarkedCircleLaw)) ∧
      Tendsto (uniformScaleCircleEmpirical 2 qTwo) (atTop ⊓ 𝓟 𝒴)
        (𝓝 (probabilityCirclePush unmarkedCircleLaw)) :=
  qTwo_scale_circle_limits hT

/-- Also the direct scale route of the paper: no passage to logarithmic
test averages, but the Fourier contradiction on the original scale set. -/
theorem erdosBorwein_two_not_normal_direct_from_scale_hit_law
    (hT : hitLawTauScales elementaryMarkDensity) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) :=
  erdosBorwein_two_not_normal_direct_scale elementaryMarkDensity_spec hT

/-- The visible core contradiction with real logarithmic endpoints.
The proof does not use existence of an original Fourier limit. -/
theorem erdosBorwein_log_fourier_not_zero_from_hit_law
    (hT : hitLawTauLog elementaryMarkDensity) :
    ¬ Tendsto (logMeanReal (fun m => phaseChar
      ((2 : ℝ) ^ m * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))) atTop (𝓝 0) := by
  intro h
  exact erdosBorwein_two_log_not_tendsto_zero elementaryMarkDensity_spec hT
    (logMean_tendsto_of_logMeanReal h)

theorem qTwo_log_fourier_not_zero_from_hit_law (hT : hitLawMinusLog) :
    ¬ Tendsto (logMeanReal (fun m => phaseChar ((2 : ℝ) ^ m * qTwo)))
      atTop (𝓝 0) := by
  intro h
  exact qTwo_log_not_tendsto_zero hT (logMean_tendsto_of_logMeanReal h)

/-- The canonical scale form of the ordinary Bailey–Crandall contradiction. -/
theorem baileyCrandall_mean_not_zero_from_scale_hit_law
    (hT : hitLawTauScales elementaryMarkDensity) :
    ¬ Tendsto (fun N : ℕ =>
      (∑ d ∈ Finset.Icc 1 N, phaseChar (baileyCrandall d)) / (N : ℂ))
        atTop (𝓝 0) :=
  baileyCrandall_mean_not_zero_from_scale elementaryMarkDensity_spec hT

theorem baileyCrandall_not_uniform_from_scale_hit_law
    (hT : hitLawTauScales elementaryMarkDensity) :
    ¬ IsEquidistributedModOne baileyCrandall :=
  baileyCrandall_not_uniform_from_hit_law
    (hit_law_tau_scales_imp_log elementaryMarkDensity hT)

end LambertDigits.Digits.Laws.Endpoints

#print axioms LambertDigits.Digits.Laws.elementaryMarkDensity_spec
#print axioms LambertDigits.Digits.Laws.Endpoints.erdosBorwein_two_not_normal_from_hit_law
#print axioms LambertDigits.Digits.Laws.Endpoints.erdosBorwein_two_not_normal_from_scale_hit_law
#print axioms LambertDigits.Digits.Laws.Endpoints.qTwo_not_normal_from_log
#print axioms LambertDigits.Digits.Laws.Endpoints.erdosBorwein_two_not_normal_from_log
#print axioms LambertDigits.Digits.Laws.Endpoints.unmarked_scale_implies_log
#print axioms LambertDigits.Digits.Laws.Endpoints.marked_scale_implies_log
#print axioms LambertDigits.Digits.Laws.Endpoints.qTwo_not_normal_from_scale
#print axioms LambertDigits.Digits.Laws.Endpoints.erdosBorwein_two_not_normal_from_scale
#print axioms LambertDigits.Digits.Laws.erdosBorwein_scale_tail_bound_expanded
#print axioms LambertDigits.Digits.Laws.baileyCrandall_eq_fract
#print axioms LambertDigits.Digits.Laws.bcError_bounds
#print axioms LambertDigits.Digits.Laws.Endpoints.baileyCrandall_mean_not_zero_from_log
#print axioms LambertDigits.Digits.Laws.Endpoints.baileyCrandall_mean_not_zero_from_scale
#print axioms LambertDigits.Digits.Laws.Endpoints.baileyCrandall_not_uniform_from_log
#print axioms LambertDigits.Digits.Laws.Endpoints.baileyCrandall_not_log_uniform_from_log
#print axioms LambertDigits.Digits.Laws.Endpoints.erdosBorwein_all_fourier_limits
#print axioms LambertDigits.Digits.Laws.Endpoints.erdosBorwein_word_law
#print axioms LambertDigits.Digits.Laws.Endpoints.qTwo_word_law
#print axioms LambertDigits.Digits.Laws.Endpoints.erdosBorwein_every_word_infinite
#print axioms LambertDigits.Digits.Laws.Endpoints.qTwo_every_word_infinite
#print axioms LambertDigits.Digits.Laws.exists_common_logFull_scaleSet
#print axioms LambertDigits.Digits.Laws.scaleMean_tendsto_of_dilationDistance
#print axioms LambertDigits.Digits.Laws.Endpoints.normality_absolute_value
#print axioms LambertDigits.Digits.Laws.Endpoints.baileyCrandall_mean_not_zero_from_hit_law
#print axioms LambertDigits.Digits.Laws.Endpoints.baileyCrandall_not_uniform_from_hit_law
#print axioms LambertDigits.Digits.Laws.Endpoints.erdosBorwein_every_word_infinite_from_hit_law
#print axioms LambertDigits.Digits.Laws.Endpoints.erdosBorwein_all_fourier_limits_from_hit_law
#print axioms LambertDigits.Digits.Laws.Endpoints.erdosBorwein_word_law_from_hit_law
#print axioms LambertDigits.Digits.Laws.Endpoints.erdosBorwein_fourier_limit_norm_lower
#print axioms LambertDigits.Digits.Laws.Endpoints.erdosBorwein_scale_circle_law_from_hit_law
#print axioms LambertDigits.Digits.Laws.Endpoints.qTwo_scale_circle_law_from_hit_law
#print axioms LambertDigits.Digits.Laws.LogFullScaleSet.neBot
#print axioms LambertDigits.Digits.Laws.normal_fourier_scale
#print axioms LambertDigits.Digits.Laws.Endpoints.erdosBorwein_two_not_normal_direct_from_scale_hit_law
#print axioms LambertDigits.Digits.Laws.qTwo_scale_word_laws
#print axioms LambertDigits.Digits.Laws.erdosBorwein_two_scale_word_laws
#print axioms LambertDigits.Digits.Laws.Endpoints.erdosBorwein_log_fourier_not_zero_from_hit_law
#print axioms LambertDigits.Digits.Laws.Endpoints.qTwo_log_fourier_not_zero_from_hit_law
#print axioms LambertDigits.Digits.Laws.Endpoints.baileyCrandall_mean_not_zero_from_scale_hit_law
#print axioms LambertDigits.Digits.Laws.Endpoints.baileyCrandall_not_uniform_from_scale_hit_law
