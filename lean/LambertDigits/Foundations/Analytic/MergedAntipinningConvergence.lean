import LambertDigits.Foundations.Analytic.MergedAntipinningRates
import LambertDigits.Foundations.Analytic.MergedCanonicalField

/-! the original merged conditional square sum and its literal majorant.
The first endpoint retains the actual conditional square sum and the
literal maximum-atom right side. The two limit endpoints separately state
that the displayed right side and the actual S_2/I tend to zero.
Parameter selection follows `LambertDigits.NumberFields.Galois.PartiallyActiveEmptyField.model_void_eventually`,
with the sharp read-fibre cap and the original incidence denominator.
-/

noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Classical Topology

namespace LambertDigits.Foundations.Analytic
open LambertDigits.NumberFields.Galois LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Galois.PartiallyActiveEmptyField
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Paper: eq:arith-merged-antipin (Equation B.48), the exact finite
maximum-atom inequality holds eventually for every actual merged field
and every original coupling at the same real scale. -/
theorem mergedMaximumAntipinningEventually (r C : ℕ) (hr : 0 < r)
    (hC : d.C ≤ (C : ℝ)) {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ good : Fin (Q Y) → Prop,
      ∀ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
        (LambertDigits.Probability.Coupling.toCore (field d r C Y η good K)).S2 /
          LambertDigits.Additive.Model.TameParameters.I C Y η ≤
            mergedMaximumAntipinningMajorant d r C Y η (field d r C Y η good K) := by
  have hη1 : η ≤ 1 := by linarith
  have hS : ∀ᶠ Y : ℝ in atTop, ∀ p ∈ d.factors.S₀, p ≤ D Y :=
    (Finset.eventually_all _).mpr (fun p _ => D_tendsto.eventually_ge_atTop p)
  have hsmall := (mergedPoissonMaximumCapTendsto d r).eventually
    (ge_mem_nhds (Real.exp_pos (-6)))
  filter_upwards [hS, hsmall, LambertDigits.Additive.Model.TameParameters.eventually_x0_lt_ell C,
    lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1]
      with Y hSY hsmallY hx hlam hnu
  intro good K
  have hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y := by
    intro a ha haD
    exact dvd_Q_of_le_D_sq hlam hnu ha
      (haD.trans (le_self_pow (Nat.succ_le_of_lt (D_pos Y)) (by decide : (2 : ℕ) ≠ 0)))
  have hL : 0 < LambertDigits.Additive.Model.TameParameters.LPrime C Y := by
    unfold LambertDigits.Additive.Model.TameParameters.LPrime
    omega
  have hI : 0 < LambertDigits.Additive.Model.TameParameters.I C Y η :=
    Nat.mul_pos (M_pos Y hη hη1) hL
  have hm1 : 0 ≤ m1 Y := Real.rpow_nonneg (by linarith) _
  exact mergedMaximumAtomAntipinningBound d r C hr hC Y η hηhalf hSY hdQ
    good K hI hm1 hsmallY

/-- Paper: eq:arith-merged-antipin (Equation B.48), the actual finite
conditional square sum, divided by I, tends to zero on every real cofinal
scale for every family of actual merged fields. -/
theorem actualMergedS2Tendsto (r C : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, ReadField (Fin (Q Y)) (LambertDigits.Additive.Model.TameParameters.J C Y η) (k C Y))
    (hmodel : ∀ᶠ Y in l,
      ∃ (good : Fin (Q Y) → Prop)
        (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s),
        F Y = field d r C Y η good K) :
    Tendsto (fun Y : ℝ => (LambertDigits.Probability.Coupling.toCore (F Y)).S2 /
      LambertDigits.Additive.Model.TameParameters.I C Y η) l (𝓝 0) := by
  apply squeeze_zero'
    (Eventually.of_forall (fun Y => div_nonneg (LambertDigits.Probability.Coupling.toCore (F Y)).S2_nonneg
      (Nat.cast_nonneg _))) _
    (actualMergedMaximumMajorantTendsto d r C hr hη hηhalf hl F hmodel)
  filter_upwards [hmodel,
    (mergedMaximumAntipinningEventually d r C hr hC hη hηhalf).filter_mono hl]
      with Y hY hb
  obtain ⟨good, K, hF⟩ := hY
  rw [hF]
  exact hb good K

/-- Paper: eq:arith-merged-antipin (Equation B.48), the printed finite
maximum-atom bound for the actual canonical merged field, with exact
h_*=ceil(r/t), original S_2, original I, and the real threshold m_1. -/
theorem canonicalMergedAntipinningEventually (r C : ℕ) (hr : 0 < r)
    (hC : d.C ≤ (C : ℝ)) {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    ∀ᶠ Y : ℝ in atTop,
      (LambertDigits.Probability.Coupling.toCore (canonicalMergedField d r C Y η)).S2 /
        LambertDigits.Additive.Model.TameParameters.I C Y η ≤
      Real.sqrt ((Nat.ceil ((r : ℝ) / t) : ℝ) *
        poissonMaximumAtom (ActiveSourceModel.mean d.factors.P₀ Y)) +
      3 * m1 Y * (canonicalMergedField d r C Y η).Kbar /
        ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) *
          Real.log (1 / ((Nat.ceil ((r : ℝ) / t) : ℝ) *
            poissonMaximumAtom (ActiveSourceModel.mean d.factors.P₀ Y)))) := by
  filter_upwards [canonicalMergedFieldEventuallyActual d r C η,
    mergedMaximumAntipinningEventually d r C hr hC hη hηhalf] with Y hY hb
  obtain ⟨K, hF⟩ := hY
  rw [hF]
  exact hb (goodClass C Y) K

/-- Paper: eq:arith-merged-antipin (Equation B.48), the literal displayed
maximum-atom right side is o_eta(1) for the actual canonical merged field. -/
theorem canonicalMergedMaximumMajorantTendsto (r C : ℕ) (hr : 0 < r)
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) {l : Filter ℝ} (hl : l ≤ atTop) :
    Tendsto (fun Y : ℝ => mergedMaximumAntipinningMajorant d r C Y η
      (canonicalMergedField d r C Y η)) l (𝓝 0) := by
  apply actualMergedMaximumMajorantTendsto d r C hr hη hηhalf hl
    (fun Y => canonicalMergedField d r C Y η)
  filter_upwards [(canonicalMergedFieldEventuallyActual d r C η).filter_mono hl] with Y hY
  obtain ⟨K, hK⟩ := hY
  exact ⟨goodClass C Y, K, hK⟩

/-- Paper: eq:arith-merged-antipin (Equation B.48), the actual canonical
conditional square sum divided by I tends to zero on the real source. -/
theorem canonicalMergedS2Tendsto (r C : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) {l : Filter ℝ} (hl : l ≤ atTop) :
    Tendsto (fun Y : ℝ => (LambertDigits.Probability.Coupling.toCore (canonicalMergedField d r C Y η)).S2 /
      LambertDigits.Additive.Model.TameParameters.I C Y η) l (𝓝 0) := by
  apply actualMergedS2Tendsto d r C hr hC hη hηhalf hl
    (fun Y => canonicalMergedField d r C Y η)
  filter_upwards [(canonicalMergedFieldEventuallyActual d r C η).filter_mono hl] with Y hY
  obtain ⟨K, hK⟩ := hY
  exact ⟨goodClass C Y, K, hK⟩

#print axioms mergedMaximumAntipinningEventually
#print axioms actualMergedS2Tendsto
#print axioms canonicalMergedAntipinningEventually
#print axioms canonicalMergedMaximumMajorantTendsto
#print axioms canonicalMergedS2Tendsto
end LambertDigits.Foundations.Analytic
