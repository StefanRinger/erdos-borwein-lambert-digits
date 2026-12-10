import LambertDigits.Foundations.Analytic.RealRemainderConclusion
import LambertDigits.Foundations.Analytic.RealEntropyBoundary
import LambertDigits.Foundations.Analytic.RealScaleGrowth
import LambertDigits.Foundations.Analytic.RealAdditiveStatistics
import LambertDigits.Foundations.Analytic.AdditiveRecordStructure

/-! literal real additive-frame the corresponding statement closure.
The true additive dummy-payload datum is used for Q/Ecap, and its active
prime count is definitionally the same actual the corresponding statement observable.
-/
noncomputable section
open Filter Real LambertDigits.Normality.Divergence
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:Frest (Lemma F.3), both actual additive remainder
entropy bounds with lambda exactly loglogY and true dummy payload one. -/
theorem realAdditiveRemainderEntropy :
    ∃ C4 Ccap : ℝ, 0 < C4 ∧ 0 < Ccap ∧ ∀ᶠ Y : ℝ in atTop,
      ∃ hN : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus (LambertDigits.Arithmetic.Model.PaperParameter.D Y) : ℝ) ≤ LambertDigits.Arithmetic.Model.PaperParameter.N Y,
      RealRemainderEntropyAt additiveRecordData (LambertDigits.Arithmetic.Model.PaperParameter.N Y)
        (LambertDigits.Arithmetic.Model.PaperParameter.D Y) (LambertDigits.Foundations.Entropy.ExampleParameters.primeWindowSet Y) hN
        (LambertDigits.Arithmetic.Model.PaperParameter.nu Y) C4 Ccap := by
  obtain ⟨C, hC, hOutside⟩ := realAdditiveOmittedPrimeStatistics
  obtain ⟨hC4, hCcap⟩ := realRemainderConstantsPos additiveRecordData hC
  refine ⟨realRemainderLogConstant additiveRecordData C, realRemainderCapConstant,
    hC4, hCcap, ?_⟩
  have hQ := LambertDigits.Foundations.Entropy.ExampleParameters.framework_modulus_le_n_rpow (1 / 4) (by norm_num)
  have hrep := realRepeatedMomentTendstoZero LambertDigits.Arithmetic.Model.PaperParameter.N
    (fun Y => LambertDigits.Foundations.Entropy.frameworkModulus (LambertDigits.Arithmetic.Model.PaperParameter.D Y)) LambertDigits.Arithmetic.Model.PaperParameter.D
    LambertDigits.Arithmetic.Model.PaperParameter.N_tendsto hQ LambertDigits.Arithmetic.Model.PaperParameter.D_tendsto
  have hsmall := realSmallMomentTendstoOne LambertDigits.Arithmetic.Model.PaperParameter.N
    (fun Y => LambertDigits.Foundations.Entropy.frameworkModulus (LambertDigits.Arithmetic.Model.PaperParameter.D Y)) LambertDigits.Arithmetic.Model.PaperParameter.N_tendsto hQ
  filter_upwards [hOutside, LambertDigits.Arithmetic.Model.PaperParameter.N_tendsto.eventually_ge_atTop 4,
    LambertDigits.Arithmetic.Model.PaperParameter.D_tendsto.eventually_ge_atTop 2,
    LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto).eventually_ge_atTop 1,
    hrep.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    hsmall.eventually_le_const (by norm_num : (1 : ℝ) < 2)]
      with Y hOut hNlarge hD hnu hlognu hrepeated hsmallY
  obtain ⟨hN, hOut⟩ := hOut
  have hS : ∀ p ∈ additiveRecordData.S₀, p ≤ LambertDigits.Arithmetic.Model.PaperParameter.D Y := by
    simp only [additiveRecordDataLiteral.2, Finset.notMem_empty, false_implies, implies_true]
  change RealOutsideStatisticsAt (D := LambertDigits.Arithmetic.Model.PaperParameter.D Y) additiveRecordData
    (LambertDigits.Foundations.Entropy.ExampleParameters.primeWindowSet Y)
    (LambertDigits.Foundations.Entropy.framework_modulus_pos (LambertDigits.Arithmetic.Model.PaperParameter.D Y)) hN
    (LambertDigits.Arithmetic.Model.PaperParameter.nu Y) C (realAdditiveVarianceCenter Y) at hOut
  exact ⟨hN, realRemainderEntropyAtOfOutside additiveRecordData
    (LambertDigits.Foundations.Entropy.ExampleParameters.primeWindowSet Y) hN hNlarge hD hS hC hnu hlognu
    hrepeated hsmallY (realAdditiveVarianceCenter Y) hOut⟩

end LambertDigits.Foundations.Analytic
