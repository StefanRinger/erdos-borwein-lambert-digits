import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RemainderDensity
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RemainderEncoding
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.EntropyConnection

/-!
# Vanishing entropy of the actual finite MStar remainder

The finite code is the genuine image of the shared V/Q/Ecap protocol on
the original AP. Every moment, read-density and numerical scale bound is
proved. There is no external divisor theorem, entropy hypothesis, or
coefficient-determinacy premise in the final result.
-/

namespace LambertDigits.Resonance.Geometry.Converse

open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open APMoments
open scoped Classical Topology
noncomputable section

namespace ExponentialParameters

def restEntropyTerms {a : ℕ} (d : MStarData a) (Y : ℕ) : ℝ :=
  readDensity Y * largeRecordEntropyBudget d (N Y) (Q Y) (D Y) (3*N Y) (w Y) (z Y) +
    (((smallPrimeWindow (D Y)).card : ℝ)/(D Y : ℝ)) *
      natMeanEntropyBound (smallResidualMomentBound (N Y) (Q Y) (3*N Y))

theorem restEntropyTerms_nonneg {a : ℕ} (d : MStarData a) (Y : ℕ) :
    0 ≤ restEntropyTerms d Y := by
  have hQ : 0 < repeatedMomentBound (N Y) (Q Y) (D Y) (3*N Y) := by
    have hd : (0 : ℝ) < D Y := Nat.cast_pos.mpr (D_pos Y)
    unfold repeatedMomentBound
    positivity
  have hV := outsideMomentBound_pos (D Y) (w Y) (z Y) (N Y) (Q Y) (3*N Y)
  have hsmall := natMeanEntropyBound_nonneg (smallResidualMomentBound_pos (N Y) (Q Y) (3*N Y))
  have hG : 0 ≤ log (8*d.majorantBase^2 : ℕ) := by
    apply log_nonneg
    have hk : 1 ≤ d.majorantBase := by have := d.two_le_majorantBase; omega
    exact_mod_cast (show 1 ≤ 8*d.majorantBase^2 by nlinarith [one_le_pow₀ hk (n := 2)])
  have hlarge : 0 ≤ largeRecordEntropyBudget d (N Y) (Q Y) (D Y) (3*N Y) (w Y) (z Y) := by
    unfold largeRecordEntropyBudget
    exact add_nonneg (add_nonneg (log_nonneg (by linarith)) zero_le_one)
      (add_nonneg (natMeanEntropyBound_nonneg hQ) (mul_nonneg hQ.le hG))
  exact add_nonneg (mul_nonneg (readDensity_nonneg Y) hlarge) (mul_nonneg (by positivity) hsmall)

theorem restEntropyTerms_tendsto_zero {a : ℕ} (d : MStarData a) :
    Tendsto (restEntropyTerms d) atTop (𝓝 0) := by
  change Tendsto (fun Y => restEntropyTerms d Y) atTop (𝓝 0)
  simpa only [restEntropyTerms, zero_add] using
    (readDensity_largeRecord_entropy_tendsto_zero d).add small_prime_entropy_tendsto_zero

end ExponentialParameters

namespace ExponentialData

variable {a : ℕ} {d : MStarData a} (C : ExponentialData d)

theorem paperRestFiniteBudget_eq_terms {eta : ℝ} {B : ℕ}
    (h : C.PaperParameter eta B) (Y : ℕ) :
    C.paperRestFiniteBudget Y (3*C.scale Y) =
      ((C.D Y*(C.J Y+1)+1 : ℕ) : ℝ) * ExponentialParameters.restEntropyTerms d Y := by
  simp only [paperRestFiniteBudget, C.scale_eq_paper h, h.D_eq, h.Q_eq, h.w_eq, h.z_eq,
    ExponentialParameters.restEntropyTerms, ExponentialParameters.readDensity]
  ring

theorem ambient_capacity_bound_eventually {eta : ℝ} {B : ℕ}
    (h : C.PaperParameter eta B) (heta : 0 < eta) (hB : 2 ≤ B) :
    ∀ᶠ Y in atTop, 0 < C.capacity B Y ∧
      (((C.D Y*(C.J Y+1)+1 : ℕ) : ℝ) / C.capacity B Y) ≤ 10 / log (B : ℝ) := by
  filter_upwards [ExponentialParameters.ell_tendsto.eventually_ge_atTop 1,
    ExponentialParameters.J_add_one_le_two_lambda_sq_eventually heta hB]
    with Y hL hJ
  have hCYL : 0 < C.L Y := by rw [h.L_eq]; omega
  have hCYD : 1 ≤ C.D Y := by rw [h.D_eq]; exact ExponentialParameters.D_pos Y
  have hcap := C.capacity_pos hB hCYL hCYD
  refine ⟨hcap, ?_⟩
  have hJ4 : ((C.J Y+1 : ℕ) : ℝ) ≤ 4*(C.L Y : ℝ) := by
    have hf := Nat.lt_floor_add_one (ExponentialParameters.lambda Y ^ 2)
    change ExponentialParameters.lambda Y ^ 2 < (ExponentialParameters.ell Y : ℝ)+1 at hf
    have hLr : (1 : ℝ) ≤ ExponentialParameters.ell Y := by exact_mod_cast hL
    rw [h.J_eq, h.L_eq]
    push_cast
    linarith
  have hDreal : (1 : ℝ) ≤ C.D Y := by exact_mod_cast hCYD
  have hLreal : (1 : ℝ) ≤ C.L Y := by exact_mod_cast hCYL
  have hc : C.D Y ≤ 2*(Ioc (C.D Y/2) (C.D Y)).card := by rw [Nat.card_Ioc]; omega
  have hcr : (C.D Y : ℝ) ≤ 2*((Ioc (C.D Y/2) (C.D Y)).card : ℝ) := by exact_mod_cast hc
  have hn : ((C.D Y*(C.J Y+1)+1 : ℕ) : ℝ) ≤
      10*((Ioc (C.D Y/2) (C.D Y)).card : ℝ)*(C.L Y : ℝ) := by
    have hjmul := mul_le_mul_of_nonneg_left hJ4 (Nat.cast_nonneg (C.D Y) : (0 : ℝ) ≤ C.D Y)
    have hcmul := mul_le_mul_of_nonneg_right hcr (show 0 ≤ (C.L Y : ℝ) by positivity)
    push_cast at hjmul ⊢
    nlinarith [mul_le_mul hDreal hLreal (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (0 : ℝ) ≤ C.D Y)]
  apply (div_le_iff₀ hcap).mpr
  have hl : log (B : ℝ) ≠ 0 := (log_pos (by exact_mod_cast (show 1 < B by omega))).ne'
  exact hn.trans_eq (by unfold capacity; field_simp [hl])

theorem paperRestFiniteBudget_normalized_tendsto_zero {eta : ℝ} {B : ℕ}
    (h : C.PaperParameter eta B) (heta : 0 < eta) (hB : 2 ≤ B) :
    Tendsto (fun Y => C.paperRestFiniteBudget Y (3*C.scale Y) / C.capacity B Y) atTop (𝓝 0) := by
  have hlim := (ExponentialParameters.restEntropyTerms_tendsto_zero d).const_mul (10/log (B : ℝ))
  simp only [mul_zero] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [C.ambient_capacity_bound_eventually h heta hB] with Y hcap
    rw [C.paperRestFiniteBudget_eq_terms h Y]
    exact div_nonneg (mul_nonneg (by positivity) (ExponentialParameters.restEntropyTerms_nonneg d Y)) hcap.1.le
  · filter_upwards [C.ambient_capacity_bound_eventually h heta hB] with Y hcap
    rw [C.paperRestFiniteBudget_eq_terms h Y]
    calc
      _ = ((((C.D Y*(C.J Y+1)+1 : ℕ) : ℝ) / C.capacity B Y) *
          ExponentialParameters.restEntropyTerms d Y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcap.2 (ExponentialParameters.restEntropyTerms_nonneg d Y)

/-- All finite arithmetic premises of the true protocol budget eventually
hold at the paper scales, on every original residue and read offset. -/
theorem paperRest_budget_applies_eventually {eta : ℝ} {B : ℕ}
    (h : C.PaperParameter eta B) (heta : 0 < eta) (hB : 2 ≤ B)
    (pivot : ∀ Y s, C.PaperProtocolValue Y s → C.Source Y → C.PivotRecord Y) :
    ∀ᶠ Y in atTop, 0 ≤ (C.withPaperRemainder pivot).remainderCost B Y ∧
      (C.withPaperRemainder pivot).remainderCost B Y ≤
        C.paperRestFiniteBudget Y (3*C.scale Y) / C.capacity B Y := by
  have hS : ∀ᶠ Y in atTop, ∀ p ∈ d.S₀, p ≤ ExponentialParameters.D Y := by
    filter_upwards [ExponentialParameters.D_tendsto.eventually_ge_atTop (d.S₀.sup id)] with Y hD
    intro p hp
    exact (le_sup hp).trans hD
  filter_upwards [ExponentialParameters.AP_size_eventually, hS,
    ExponentialParameters.T_le_N_eventually heta hB,
    C.ambient_capacity_bound_eventually h heta hB] with Y hAP hSY hT hcap
  have hQ : 0 < C.Q Y := by rw [h.Q_eq]; exact ExponentialParameters.Q_pos Y
  have hN : 2*C.Q Y ≤ C.scale Y := by simpa only [h.Q_eq, C.scale_eq_paper h] using hAP
  have hD : 0 < C.D Y := by rw [h.D_eq]; exact ExponentialParameters.D_pos Y
  have hmod : ∀ p ∈ (C.Q Y).factorization.support, p ≤ C.D Y := by
    simpa only [h.Q_eq, h.D_eq] using ExponentialParameters.Q_prime_support Y
  have hS' : ∀ p ∈ d.S₀, p ≤ C.D Y := by simpa only [h.D_eq] using hSY
  have hread : ∀ r ∈ Ioc (C.D Y/2) (C.D Y), r ∣ C.Q Y := by
    intro r hr
    rw [h.D_eq] at hr
    rw [h.Q_eq]
    exact ExponentialParameters.dilation_dvd_Q Y hr
  have hcut : ∀ p ∈ smallPrimeWindow (C.D Y), C.D Y ≤ p^(C.Q Y).factorization p := by
    intro p hp
    rw [h.D_eq] at hp
    rw [h.D_eq, h.Q_eq]
    exact (ExponentialParameters.Q_prime_power Y hp).le
  have hX : ∀ s ∈ range (C.Q Y), ∀ t ∈ range (C.D Y*(C.J Y+1)+1),
      ∀ n ∈ apClass (C.scale Y) (C.Q Y) s, n+t ≤ 3*C.scale Y := by
    intro s hs t ht n hn
    have ht' : t ≤ C.D Y*(C.J Y+1) := by have := mem_range.mp ht; omega
    have hTR : C.D Y*(C.J Y+1) ≤ C.scale Y := by
      simpa only [h.D_eq, h.J_eq, C.scale_eq_paper h, ExponentialParameters.T] using hT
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
      hQ hN hD hmod hS' hread hcut hX hcap.1.le

/-- The actual finite V/Q/Ecap remainder has negligible normalized
entropy. This theorem has no unproved arithmetic or entropy premise. -/
theorem remainder_entropy_of_paper_parameters {eta : ℝ} {B : ℕ}
    (h : C.PaperParameter eta B) (heta : 0 < eta) (hB : 2 ≤ B)
    (pivot : ∀ Y s, C.PaperProtocolValue Y s → C.Source Y → C.PivotRecord Y) :
    (C.withPaperRemainder pivot).remainderEntropy B := by
  have hfinite := C.paperRest_budget_applies_eventually h heta hB pivot
  exact squeeze_zero' (hfinite.mono (fun _ h => h.1)) (hfinite.mono (fun _ h => h.2))
    (C.paperRestFiniteBudget_normalized_tendsto_zero h heta hB)

#print axioms paperRestFiniteBudget_normalized_tendsto_zero
#print axioms paperRest_budget_applies_eventually
#print axioms remainder_entropy_of_paper_parameters

end ExponentialData
end
end LambertDigits.Resonance.Geometry.Converse
