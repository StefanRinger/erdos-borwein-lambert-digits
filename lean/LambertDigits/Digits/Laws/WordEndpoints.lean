import LambertDigits.Digits.Laws.LogCircle
import LambertDigits.Digits.Laws.CircleMeasureAdapter
import LambertDigits.Digits.Laws.CircleEndpoints
import LambertDigits.Digits.Laws.CompoundPoisson
import LambertDigits.Digits.Laws.FourierConnection
import LambertDigits.Digits.Laws.ScalesLog
import LambertDigits.Digits.Laws.CircleCharacteristic

/-!
# Concrete logarithmic word laws for Q₂ and E(2)

The limiting measures are the actual Poisson series measures. Their
absence of atoms and word masses are established in the measure model;
the arithmetic Fourier limits are then identified with them without an
additional measure assumption. All word conditions use the canonical definition.
-/

open Filter MeasureTheory
open scoped Topology

namespace LambertDigits.Digits.Laws

noncomputable section

/-- The canonical half-interval of a binary word with numeric code v. -/
def binaryWordInterval (R v : ℕ) : Set ℝ :=
  Set.Ico ((v : ℝ) / (2 : ℝ) ^ R) (((v : ℝ) + 1) / (2 : ℝ) ^ R)

/-- Connecting an atomless real model with canonical support. -/
theorem logWordFrequency_tendsto_of_realLaw {B : ℕ} (hB : 0 < B) (α : ℝ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (hs : ∀ᵐ x ∂μ, x ∈ Set.Ico (0 : ℝ) 1)
    (h : ∀ k : ℤ,
      Tendsto (logMean (fun m => phaseChar ((k : ℝ) * ((B : ℝ) ^ m * α))))
        atTop (𝓝 (∫ x : ℝ, phaseChar ((k : ℝ) * x) ∂μ))) (R v : ℕ) :
    Tendsto (logWordFrequency B R α v) atTop
      (𝓝 (μ.real (Set.Ico ((v : ℝ) / (B : ℝ) ^ R)
        (((v : ℝ) + 1) / (B : ℝ) ^ R)))) := by
  letI : NullSingletonClass (finiteCirclePush μ : Measure UnitAddCircle) := by
    simpa only [toMeasure_finiteCirclePush] using circlePush_nullSingletonClass μ hs
  have hf : ∀ k : ℤ,
      Tendsto (logMean (fun m => phaseChar ((k : ℝ) * ((B : ℝ) ^ m * α))))
        atTop (𝓝 (circleFourier (finiteCirclePush μ) k)) := by
    intro k
    rw [circleFourier_finiteCirclePush]
    exact h k
  have hw := logWordFrequency_tendsto_of_fourier hB α hf R v
  simpa only [finiteCirclePush_circleCylinder_real μ hs] using hw

/-- The same concrete measure transfer at every real upper summation endpoint. -/
theorem logWordFrequencyReal_tendsto_of_realLaw {B : ℕ} (hB : 0 < B) (α : ℝ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (hs : ∀ᵐ x ∂μ, x ∈ Set.Ico (0 : ℝ) 1)
    (h : ∀ k : ℤ,
      Tendsto (logMean (fun m => phaseChar ((k : ℝ) * ((B : ℝ) ^ m * α))))
        atTop (𝓝 (∫ x : ℝ, phaseChar ((k : ℝ) * x) ∂μ))) (R v : ℕ) :
    Tendsto (logWordFrequencyReal B R α v) atTop
      (𝓝 (μ.real (Set.Ico ((v : ℝ) / (B : ℝ) ^ R)
        (((v : ℝ) + 1) / (B : ℝ) ^ R)))) :=
  logWordFrequencyReal_tendsto_of_nat B R α v
    (logWordFrequency_tendsto_of_realLaw hB α μ hs h R v)

theorem unmarkedCircleLaw_canonical_ae :
    ∀ᵐ x ∂unmarkedCircleLaw, x ∈ Set.Ico (0 : ℝ) 1 :=
  ae_mem_unitInterval_of_measure_eq_one _ (binaryCircleLaw_Ico poissonOne)

theorem tauCircleLaw_canonical_ae (π : MarkDensity) (hπ : marksDensities π) :
    ∀ᵐ x ∂tauCircleLaw π hπ, x ∈ Set.Ico (0 : ℝ) 1 :=
  ae_mem_unitInterval_of_measure_eq_one _ (binaryCircleLaw_Ico (tauColumnLaw π hπ))

/-- The actual unmarked circle law is the logarithmic weak orbit limit. -/
theorem qTwo_log_circle_limit (hT : hitLawMinusLog) :
    Tendsto (logCircleEmpirical 2 qTwo) atTop
      (𝓝 (finiteCirclePush unmarkedCircleLaw)) := by
  apply logCircleEmpirical_tendsto_of_fourier
  intro k
  rw [circleFourier_finiteCirclePush, unmarkedCircleLaw_fourier]
  exact qTwo_fourier_log_limit hT k

/-- The actual marked circle law is the logarithmic weak orbit limit. -/
theorem erdosBorwein_two_log_circle_limit {π : MarkDensity}
    (hπ : marksDensities π) (hT : hitLawTauLog π) :
    Tendsto (logCircleEmpirical 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) atTop
      (𝓝 (finiteCirclePush (tauCircleLaw π hπ))) := by
  apply logCircleEmpirical_tendsto_of_fourier
  intro k
  rw [circleFourier_finiteCirclePush, tauCircleLaw_fourier]
  exact erdosBorwein_two_fourier_log_limit hπ hT k

/-- Logarithmic word frequencies of Q₂ under exactly the unmarked hit assumption. -/
theorem qTwo_log_word_frequency (hT : hitLawMinusLog) (R v : ℕ) :
    Tendsto (logWordFrequency 2 R qTwo v) atTop
      (𝓝 (unmarkedCircleLaw.real (binaryWordInterval R v))) := by
  refine logWordFrequency_tendsto_of_realLaw (by decide : 0 < 2) qTwo
    unmarkedCircleLaw unmarkedCircleLaw_canonical_ae ?_ R v
  intro k
  rw [unmarkedCircleLaw_fourier]
  exact qTwo_fourier_log_limit hT k

theorem qTwo_log_word_frequency_real (hT : hitLawMinusLog) (R v : ℕ) :
    Tendsto (logWordFrequencyReal 2 R qTwo v) atTop
      (𝓝 (unmarkedCircleLaw.real (binaryWordInterval R v))) :=
  logWordFrequencyReal_tendsto_of_nat 2 R qTwo v (qTwo_log_word_frequency hT R v)

/-- Corollary for E(2): the established atomless measure and the
same two arithmetic inputs as in the nonnormality theorem.
-/
theorem erdosBorwein_two_log_word_frequency {π : MarkDensity}
    (hπ : marksDensities π) (hT : hitLawTauLog π) (R v : ℕ) :
    Tendsto (logWordFrequency 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v) atTop
      (𝓝 ((tauCircleLaw π hπ).real (binaryWordInterval R v))) := by
  refine logWordFrequency_tendsto_of_realLaw (by decide : 0 < 2)
    (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) (tauCircleLaw π hπ)
    (tauCircleLaw_canonical_ae π hπ) ?_ R v
  intro k
  rw [tauCircleLaw_fourier]
  exact erdosBorwein_two_fourier_log_limit hπ hT k

theorem erdosBorwein_two_log_word_frequency_real {π : MarkDensity}
    (hπ : marksDensities π) (hT : hitLawTauLog π) (R v : ℕ) :
    Tendsto (logWordFrequencyReal 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v) atTop
      (𝓝 ((tauCircleLaw π hπ).real (binaryWordInterval R v))) :=
  logWordFrequencyReal_tendsto_of_nat 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v
    (erdosBorwein_two_log_word_frequency hπ hT R v)

/-- Frequency and explicit p/q bounds for every valid unmarked binary word. -/
theorem qTwo_log_word_law (hT : hitLawMinusLog) (R v : ℕ) (hv : v < 2 ^ R) :
    Tendsto (logWordFrequencyReal 2 R qTwo v) atTop
      (𝓝 (unmarkedCircleLaw.real (binaryWordInterval R v))) ∧
    binaryParityLower ^ R ≤ unmarkedCircleLaw.real (binaryWordInterval R v) ∧
    unmarkedCircleLaw.real (binaryWordInterval R v) ≤ binaryParityUpper ^ R :=
  ⟨qTwo_log_word_frequency_real hT R v, unmarkedCircleLaw_Ico_bounds R v hv⟩

/-- Frequency and explicit p/q bounds for every valid binary word of E(2). -/
theorem erdosBorwein_two_log_word_law {π : MarkDensity}
    (hπ : marksDensities π) (hT : hitLawTauLog π) (R v : ℕ) (hv : v < 2 ^ R) :
    Tendsto (logWordFrequencyReal 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v) atTop
      (𝓝 ((tauCircleLaw π hπ).real (binaryWordInterval R v))) ∧
    binaryParityLower ^ R ≤ (tauCircleLaw π hπ).real (binaryWordInterval R v) ∧
    (tauCircleLaw π hπ).real (binaryWordInterval R v) ≤ binaryParityUpper ^ R :=
  ⟨erdosBorwein_two_log_word_frequency_real hπ hT R v,
    tauCircleLaw_Ico_bounds π hπ R v hv⟩

/-- Every fixed valid binary word occurs infinitely often in Q₂. -/
theorem qTwo_every_binary_word_infinite (hT : hitLawMinusLog)
    (R v : ℕ) (hv : v < 2 ^ R) :
    Set.Infinite {m : ℕ | LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 2 R qTwo m = v} :=
  infinite_word_occurrences_of_logFrequency 2 R qTwo v
    ((pow_pos binaryParityLower_pos R).trans_le (unmarkedCircleLaw_Ico_bounds R v hv).1)
    (qTwo_log_word_frequency hT R v)

/-- Every fixed valid binary word occurs infinitely often in E(2). -/
theorem erdosBorwein_two_every_binary_word_infinite {π : MarkDensity}
    (hπ : marksDensities π) (hT : hitLawTauLog π) (R v : ℕ) (hv : v < 2 ^ R) :
    Set.Infinite {m : ℕ | LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) m = v} :=
  infinite_word_occurrences_of_logFrequency 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v
    ((pow_pos binaryParityLower_pos R).trans_le (tauCircleLaw_Ico_bounds π hπ R v hv).1)
    (erdosBorwein_two_log_word_frequency hπ hT R v)

theorem qTwo_log_word_law_from_scale (hT : hitLawMinusScales)
    (R v : ℕ) (hv : v < 2 ^ R) :
    Tendsto (logWordFrequencyReal 2 R qTwo v) atTop
      (𝓝 (unmarkedCircleLaw.real (binaryWordInterval R v))) ∧
    binaryParityLower ^ R ≤ unmarkedCircleLaw.real (binaryWordInterval R v) ∧
    unmarkedCircleLaw.real (binaryWordInterval R v) ≤ binaryParityUpper ^ R :=
  qTwo_log_word_law (hit_law_minus_scales_imp_log hT) R v hv

theorem erdosBorwein_two_log_word_law_from_scale {π : MarkDensity}
    (hπ : marksDensities π) (hT : hitLawTauScales π) (R v : ℕ) (hv : v < 2 ^ R) :
    Tendsto (logWordFrequencyReal 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v) atTop
      (𝓝 ((tauCircleLaw π hπ).real (binaryWordInterval R v))) ∧
    binaryParityLower ^ R ≤ (tauCircleLaw π hπ).real (binaryWordInterval R v) ∧
    (tauCircleLaw π hπ).real (binaryWordInterval R v) ≤ binaryParityUpper ^ R :=
  erdosBorwein_two_log_word_law hπ (hit_law_tau_scales_imp_log π hT) R v hv

theorem qTwo_every_binary_word_infinite_from_scale (hT : hitLawMinusScales)
    (R v : ℕ) (hv : v < 2 ^ R) :
    Set.Infinite {m : ℕ | LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 2 R qTwo m = v} :=
  qTwo_every_binary_word_infinite (hit_law_minus_scales_imp_log hT) R v hv

theorem erdosBorwein_two_every_binary_word_infinite_from_scale {π : MarkDensity}
    (hπ : marksDensities π) (hT : hitLawTauScales π) (R v : ℕ) (hv : v < 2 ^ R) :
    Set.Infinite {m : ℕ | LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) m = v} :=
  erdosBorwein_two_every_binary_word_infinite hπ (hit_law_tau_scales_imp_log π hT) R v hv

end
end LambertDigits.Digits.Laws

#print axioms LambertDigits.Digits.Laws.qTwo_log_circle_limit
#print axioms LambertDigits.Digits.Laws.erdosBorwein_two_log_circle_limit
#print axioms LambertDigits.Digits.Laws.qTwo_log_word_law
#print axioms LambertDigits.Digits.Laws.erdosBorwein_two_log_word_law
#print axioms LambertDigits.Digits.Laws.qTwo_every_binary_word_infinite
#print axioms LambertDigits.Digits.Laws.erdosBorwein_two_every_binary_word_infinite
