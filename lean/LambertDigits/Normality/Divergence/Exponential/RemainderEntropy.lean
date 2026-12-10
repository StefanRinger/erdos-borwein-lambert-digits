import LambertDigits.Normality.Divergence.Exponential.RemainderLimit
import LambertDigits.Normality.Divergence.Exponential.RemainderCapacity
import LambertDigits.Normality.Divergence.Exponential.Frame
import LambertDigits.Normality.Divergence.TailAsymptotics

noncomputable section
open Finset Filter Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence.Exponential.ModelData
open APMoments
variable {a : ℕ} {d : MStarDataDiv a} (C : ModelData d)

/-- Paper: lem:Frest (Lemma F.3), normalization at the literal active parameters. -/
theorem paperRestFiniteBudget_eq_terms {B : ℕ}
    (h : C.PaperParameters B) (Y : ℕ) :
    C.paperRestFiniteBudget Y (3*C.scale Y) =
      ((C.D Y*(C.J Y+1)+1 : ℕ) : ℝ) * RemainderLimit.restEntropyTerms d Y := by
  simp only [paperRestFiniteBudget, C.scale_eq_actual h, h.D_eq, h.Q_eq, h.w_eq, h.z_eq,
    RemainderLimit.restEntropyTerms, ReadDensity.readDensity]
  ring

/-- Paper: lem:Frest (Lemma F.3), normalization at the literal active parameters. -/
theorem paperRestFiniteBudget_normalized_tendsto_zero {B : ℕ}
    (h : C.PaperParameters B) (hB : 2 ≤ B) :
    Tendsto (fun Y => C.paperRestFiniteBudget Y (3*C.scale Y) / C.capacity B Y) atTop (𝓝 0) := by
  have hlim := (RemainderLimit.restEntropyTerms_tendsto_zero d).const_mul (10/log (B : ℝ))
  simp only [mul_zero] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [C.ambient_capacity_bound_eventually h hB] with Y hcap
    rw [C.paperRestFiniteBudget_eq_terms h Y]
    exact div_nonneg (mul_nonneg (by positivity) (RemainderLimit.restEntropyTerms_nonneg d Y)) hcap.1.le
  · filter_upwards [C.ambient_capacity_bound_eventually h hB] with Y hcap
    rw [C.paperRestFiniteBudget_eq_terms h Y]
    calc
      _ = ((((C.D Y*(C.J Y+1)+1 : ℕ) : ℝ) / C.capacity B Y) *
          RemainderLimit.restEntropyTerms d Y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcap.2 (RemainderLimit.restEntropyTerms_nonneg d Y)

/-- Paper: lem:Frest (Lemma F.3), every finite arithmetic premise holds for the actual active parameters. -/
theorem paperRest_budget_applies_eventually {B : ℕ}
    (h : C.PaperParameters B) (hB : 2 ≤ B)
    (pivot : ∀ Y s, C.PaperProtocolValue Y s → C.Source Y → C.PivotRecord Y) :
    ∀ᶠ Y in atTop, 0 ≤ (C.withPaperRemainder pivot).remainderCost B Y ∧
      (C.withPaperRemainder pivot).remainderCost B Y ≤
        C.paperRestFiniteBudget Y (3*C.scale Y) / C.capacity B Y := by
  filter_upwards [d.eventually_two_modulusNat_le_sampleSize,
    C.exceptional_primes_small_of_paperParameters h,
    C.ambient_offset_bound_eventually h hB,
    C.ambient_capacity_bound_eventually h hB] with Y hAP hSY hT hcap
  have hQ : 0 < C.Q Y := by rw [h.Q_eq]; exact d.modulusNat_pos Y
  have hN : 2*C.Q Y ≤ C.scale Y := by
    simpa only [h.Q_eq, C.scale_eq_actual h] using hAP
  have hD : 0 < C.D Y := by rw [h.D_eq]; exact d.dilationNat_pos Y
  have hmod : ∀ p ∈ (C.Q Y).factorization.support, p ≤ C.D Y := by
    simp only [h.Q_eq, h.D_eq]
    intro p hp
    rw [Nat.support_factorization] at hp
    exact dilationCRTModulus_prime_support (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
  have hread : ∀ r ∈ Ioc (C.D Y/2) (C.D Y), r ∣ C.Q Y := by
    intro r hr
    rw [h.D_eq] at hr
    rw [h.Q_eq]
    exact dvd_dilationCRTModulus (by have := (mem_Ioc.mp hr).1; omega) (mem_Ioc.mp hr).2
  have hcut : ∀ p ∈ smallPrimeWindow (C.D Y), C.D Y ≤ p^(C.Q Y).factorization p := by
    intro p hp
    rw [h.D_eq] at hp
    rw [h.D_eq, h.Q_eq]
    exact (dilationCRTModulus_small_prime_power (mem_smallPrimeWindow.mp hp).1
      (mem_smallPrimeWindow.mp hp).2).le
  have hX : ∀ s ∈ range (C.Q Y), ∀ t ∈ range (C.D Y*(C.J Y+1)+1),
      ∀ n ∈ apClass (C.scale Y) (C.Q Y) s, n+t ≤ 3*C.scale Y := by
    intro s hs t ht n hn
    have ht' : t ≤ C.D Y*(C.J Y+1) := by have := mem_range.mp ht; omega
    have hn' := (mem_Ioc.mp (mem_filter.mp hn).1).2
    omega
  constructor
  · change 0 ≤ (((∑ s ∈ range (C.Q Y), apEntropy
        ((C.withPaperRemainder pivot).remainder Y s) (C.scale Y) (C.Q Y) s) / C.Q Y) / C.capacity B Y)
    apply div_nonneg (div_nonneg ?_ (Nat.cast_nonneg _)) hcap.1.le
    apply sum_nonneg
    intro s hs
    rw [← apSample_H _ s hQ hN]
    exact Sample.H_nonneg _ _
  · exact C.withPaperRemainder_remainderCost_le pivot B Y (3*C.scale Y)
      hQ hN hD hmod hSY hread hcut hX hcap.1.le

/-- Paper: lem:Frest (Lemma F.3), the genuine finite V/Q/Ecap remainder has negligible normalized entropy. -/
theorem remainderEntropy_of_paperParameters {B : ℕ}
    (h : C.PaperParameters B) (hB : 2 ≤ B)
    (pivot : ∀ Y s, C.PaperProtocolValue Y s → C.Source Y → C.PivotRecord Y) :
    (C.withPaperRemainder pivot).RemainderEntropy B := by
  have hfinite := C.paperRest_budget_applies_eventually h hB pivot
  exact squeeze_zero' (hfinite.mono (fun _ h => h.1)) (hfinite.mono (fun _ h => h.2))
    (C.paperRestFiniteBudget_normalized_tendsto_zero h hB)

#print axioms remainderEntropy_of_paperParameters
end LambertDigits.Normality.Divergence.Exponential.ModelData
