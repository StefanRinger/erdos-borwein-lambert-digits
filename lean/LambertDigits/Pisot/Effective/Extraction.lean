import LambertDigits.Pisot.Effective.WordRate
import LambertDigits.Pisot.Effective.ConjugateProgram

/-! # Algebraic input for the relative Pisot rate and for Parry mixing -/

noncomputable section
open Real LambertDigits.Pisot.Geometry LambertDigits.Normality.Divergence
  LambertDigits.Rates LambertDigits.Rates.Pisot LambertDigits.Rates.Effective
namespace LambertDigits.Pisot.Rates.Effective

/-- The two natural-number programs required for the algebraic input. -/
theorem extraction : HasComputableConjugateExtraction ∧ HasComputableParryConstants :=
  ⟨computable_conjugate_extraction, computable_parry_constants⟩

/-- The roots named by the approximation program give the spectral data
for the relative bound. The constants in the finite-type inequality and
the active-mass crossing are the same inputs as in the integer case. -/
theorem rate_from_code {β : ℝ} (hβ : IsPisot β) :
    ∃ c : ConjugateCertificate β,
      (∀ i p, ‖c.value i - conjugateProgramValue Grid.program (minimalPolynomialCode β) i.val p‖ ≤
        ((2 : ℝ)^p)⁻¹) ∧
      ∀ {a : ℕ} (d : MStarDataDiv a) {g : ℕ → ℤ}, (∀ n : ℕ, 0 < n → g n = d.coeff n) →
        ∀ {κ c₀ : ℝ} (hk : 2 ≤ κ) (hc₀ : 0 < c₀)
          (ht : ∀ p : ℤ, ∀ r : ℕ, 1 ≤ r →
            c₀ * (r : ℝ)^(-κ) ≤ |Real.log β / Real.log a - (p : ℝ)/r|)
          {crossing : ℝ → ℝ}, IsMassCrossing d.P₀ crossing →
        let t := rateDataFromConjugates (a := a) hβ c κ c₀ hk hc₀ ht
        let C := computedWordConstant hβ t
        let Y₀ := computedScaleThreshold d hβ t crossing
        0 < C ∧ 3 ≤ Y₀ ∧ ∀ M : ℕ, |betaSeries β g| < β^M →
          (∀ Y : ℝ, Y₀ ≤ Y → ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
            |wordFrequency (fun n => greedyDigit β (|betaSeries β g|/β^M) (n+M)) r Y w -
              (parryMeasure β).real (greedyCylinder β r w)| ≤
              C * pisotWordRate (log (activeMass d.P₀ Y))) ∧
          (∀ N : ℕ, Y₀^2 ≤ (N : ℝ) → ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
            |prefixWordFrequency (fun n => greedyDigit β (|betaSeries β g|/β^M) (n+M)) r N w -
              (parryMeasure β).real (greedyCylinder β r w)| ≤
              C * pisotWordRate (log (activeMass d.P₀ N - 1)) + 5/sqrt N) := by
  obtain ⟨c,hc⟩ := roots_of_code hβ
  refine ⟨c,hc,?_⟩
  intro a d g hg κ c₀ hk hc₀ ht crossing hcrossing
  exact computed_word_rate_relative hβ d hg
    (rateDataFromConjugates hβ c κ c₀ hk hc₀ ht) hcrossing

/-- Additional witnesses for the unchanged public rate and mixing types. -/
def witnesses := PProd.mk extraction (@rate_from_code)

end LambertDigits.Pisot.Rates.Effective

#print axioms LambertDigits.Pisot.Rates.Effective.extraction
#print axioms LambertDigits.Pisot.Rates.Effective.rate_from_code
#print axioms LambertDigits.Pisot.Rates.Effective.witnesses
