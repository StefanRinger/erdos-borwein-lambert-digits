import LambertDigits.Foundations.Analytic.MergedAntipinning
import LambertDigits.NumberFields.Galois.ResonanceEmptyModel

/-! the literal merged maximum-atom majorant tends to zero.
Provenance: the actual entropy normalization and the eventual parameter
selection are taken from `LambertDigits.NumberFields.Galois.PartiallyActiveEmptyField.field_normBudget` and
model_void_eventually. This file transfers those existing estimates to
the literal maximum-atom right side of the corresponding statement by a proved monotonicity
comparison. It never defines eta_0 as 2/sqrt(mu).
-/

noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Classical Topology

namespace LambertDigits.Foundations.Analytic
open LambertDigits.NumberFields.Galois LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Galois.PartiallyActiveEmptyField
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Paper: eq:arith-merged-antipin (Equation B.48), the literal maximum
right side is bounded by the existing practical majorant once the actual
entropy density is bounded. -/
theorem mergedMaximumMajorantLePractical (r C : ℕ) (hr : 0 < r) (Y η A : ℝ)
    (F : ReadField (Fin (Q Y)) (LambertDigits.Additive.Model.TameParameters.J C Y η) (k C Y))
    (hμ : 2 ≤ ActiveSourceModel.mean d.factors.P₀ Y)
    (hm1 : 0 ≤ m1 Y)
    (hsmall : (Nat.ceil ((r : ℝ) / t) : ℝ) * ActiveSourceModel.eta d.factors.P₀ Y < 1)
    (hK : F.Kbar / LambertDigits.Additive.Model.TameParameters.I C Y η ≤ normBudget A η Y) :
    mergedMaximumAntipinningMajorant d r C Y η F ≤
      2 * Real.sqrt ((Nat.ceil ((r : ℝ) / t) : ℝ) * ActiveSourceModel.eta d.factors.P₀ Y) +
        3 * m1 Y * normBudget A η Y /
          Real.log (1 / ((Nat.ceil ((r : ℝ) / t) : ℝ) *
            ActiveSourceModel.eta d.factors.P₀ Y)) := by
  let e := (Nat.ceil ((r : ℝ) / t) : ℝ) * ActiveSourceModel.eta d.factors.P₀ Y
  have he0 : 0 < e :=
    (mergedPoissonMaximumCapPos d hr Y).trans_le (mergedPoissonMaximumCapLePractical d r hμ)
  have hlog : 0 < Real.log (1 / e) := Real.log_pos ((one_lt_div he0).mpr hsmall)
  have hΓ : 0 ≤ 3 * m1 Y * F.Kbar / LambertDigits.Additive.Model.TameParameters.I C Y η :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm1) F.Kbar_nonneg) (Nat.cast_nonneg _)
  have hmono := antipinningAtomMajorantMonotone (mergedPoissonMaximumCapPos d hr Y)
    (mergedPoissonMaximumCapLePractical d r hμ) hsmall hΓ
  have hnum := mul_le_mul_of_nonneg_left hK (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hm1)
  have hbudget : (3 * m1 Y * F.Kbar / LambertDigits.Additive.Model.TameParameters.I C Y η) /
      Real.log (1 / e) ≤ 3 * m1 Y * normBudget A η Y / Real.log (1 / e) := by
    have hh := div_le_div_of_nonneg_right hnum hlog.le
    calc
      _ = ((3 * m1 Y) * (F.Kbar / LambertDigits.Additive.Model.TameParameters.I C Y η)) /
          Real.log (1 / e) := by ring
      _ ≤ ((3 * m1 Y) * normBudget A η Y) / Real.log (1 / e) := hh
      _ = _ := by ring
  calc
    mergedMaximumAntipinningMajorant d r C Y η F =
        Real.sqrt (mergedPoissonMaximumCap d r Y) +
          (3 * m1 Y * F.Kbar / LambertDigits.Additive.Model.TameParameters.I C Y η) /
            Real.log (1 / mergedPoissonMaximumCap d r Y) := by
      unfold mergedMaximumAntipinningMajorant
      ring
    _ ≤ Real.sqrt e + (3 * m1 Y * F.Kbar / LambertDigits.Additive.Model.TameParameters.I C Y η) /
        Real.log (1 / e) := hmono
    _ ≤ 2 * Real.sqrt e + 3 * m1 Y * normBudget A η Y / Real.log (1 / e) :=
      add_le_add (by nlinarith [Real.sqrt_nonneg e]) hbudget

/-- Paper: eq:arith-merged-antipin (Equation B.48), a single vanishing
practical bound controls the literal maximum-atom majorant uniformly in
all actual merged fields and their original couplings. -/
theorem mergedMaximumMajorantUniformBound (r C : ℕ) (hr : 0 < r) {η : ℝ}
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ good : Fin (Q Y) → Prop,
      ∀ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
      0 ≤ mergedMaximumAntipinningMajorant d r C Y η (field d r C Y η good K) ∧
      mergedMaximumAntipinningMajorant d r C Y η (field d r C Y η good K) ≤
        2 * Real.sqrt ((Nat.ceil ((r : ℝ) / t) : ℝ) * ActiveSourceModel.eta d.factors.P₀ Y) +
          3 * m1 Y * normBudget A η Y /
            Real.log (1 / ((Nat.ceil ((r : ℝ) / t) : ℝ) *
              ActiveSourceModel.eta d.factors.P₀ Y)) := by
  obtain ⟨A, hA, hTeiler⟩ := LambertDigits.Arithmetic.Model.divisor_density_lemma_a5
  refine ⟨A, hA, ?_⟩
  have hη1 : η ≤ 1 := by linarith
  have hratio := (LambertDigits.Additive.Model.TameParameters.normalization_tendsto C).eventually
    (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hsmall := (ActiveSourceModel.scaled_eta_tendsto d.factors.κ₀_pos
    d.factors.active_mertens (Nat.ceil ((r : ℝ) / t) : ℝ)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [D_tendsto.eventually_ge_atTop 3,
    lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1,
    LambertDigits.Additive.Model.TameParameters.eventually_x0_lt_ell C, hratio, hsmall,
    (ActiveSourceModel.mean_tendsto d.factors.κ₀_pos
      d.factors.active_mertens).eventually_ge_atTop 2]
      with Y hD hlam hnu hx hratioY hsmallY hμ
  intro good K
  have hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y := by
    intro a ha haD
    exact dvd_Q_of_le_D_sq hlam hnu ha
      (haD.trans (le_self_pow (Nat.succ_le_of_lt (D_pos Y)) (by decide : (2 : ℕ) ≠ 0)))
  have hKJ := field_normBudget d r C hA.le hη hηhalf hdQ hx hratioY (hTeiler _ hD) good K
  have hJ : (0 : ℝ) < LambertDigits.Additive.Model.TameParameters.J C Y η := by
    exact_mod_cast LambertDigits.Additive.Model.TameParameters.J_pos C Y hη hη1 hx
  have hJI : LambertDigits.Additive.Model.TameParameters.J C Y η ≤ LambertDigits.Additive.Model.TameParameters.I C Y η := by
    apply Nat.mul_le_mul_left
    unfold LambertDigits.Additive.Model.TameParameters.LPrime
    omega
  have hJI' : (LambertDigits.Additive.Model.TameParameters.J C Y η : ℝ) ≤
      LambertDigits.Additive.Model.TameParameters.I C Y η := by exact_mod_cast hJI
  have hKI : (field d r C Y η good K).Kbar / LambertDigits.Additive.Model.TameParameters.I C Y η ≤
      normBudget A η Y :=
    (div_le_div_of_nonneg_left (field d r C Y η good K).Kbar_nonneg hJ hJI').trans hKJ
  have hm1 : 0 ≤ m1 Y := Real.rpow_nonneg (by linarith) _
  have hcap0 := mergedPoissonMaximumCapPos d hr Y
  have hcap1 := (mergedPoissonMaximumCapLePractical d r hμ).trans_lt hsmallY
  have hlog : 0 < Real.log (1 / mergedPoissonMaximumCap d r Y) :=
    Real.log_pos ((one_lt_div hcap0).mpr hcap1)
  refine ⟨?_, mergedMaximumMajorantLePractical d r C hr Y η A _ hμ hm1 hsmallY hKI⟩
  unfold mergedMaximumAntipinningMajorant
  exact add_nonneg (Real.sqrt_nonneg _)
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm1)
      (field d r C Y η good K).Kbar_nonneg) (mul_nonneg (Nat.cast_nonneg _) hlog.le))

/-- Paper: eq:arith-merged-antipin (Equation B.48), the exact displayed
right side with the actual maximum atom is o(1) for every fixed eta. -/
theorem actualMergedMaximumMajorantTendsto (r C : ℕ) (hr : 0 < r) {η : ℝ}
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, ReadField (Fin (Q Y)) (LambertDigits.Additive.Model.TameParameters.J C Y η) (k C Y))
    (hmodel : ∀ᶠ Y in l,
      ∃ (good : Fin (Q Y) → Prop)
        (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s),
        F Y = field d r C Y η good K) :
    Tendsto (fun Y : ℝ => mergedMaximumAntipinningMajorant d r C Y η (F Y)) l (𝓝 0) := by
  obtain ⟨A, hA, hbound⟩ := mergedMaximumMajorantUniformBound d r C hr hη hηhalf
  have hzero := (ActiveSourceModel.scaled_S2_majorant_tendsto d.factors.κ₀_pos
    d.factors.active_mertens (mergedReadMultiplicityPos d hr) A η).mono_left hl
  apply squeeze_zero' _ _ hzero
  · filter_upwards [hmodel, hbound.filter_mono hl] with Y hY hb
    obtain ⟨good, K, hF⟩ := hY
    rw [hF]
    exact (hb good K).1
  · filter_upwards [hmodel, hbound.filter_mono hl] with Y hY hb
    obtain ⟨good, K, hF⟩ := hY
    rw [hF]
    exact (hb good K).2

#print axioms mergedMaximumMajorantLePractical
#print axioms mergedMaximumMajorantUniformBound
#print axioms actualMergedMaximumMajorantTendsto
end LambertDigits.Foundations.Analytic
