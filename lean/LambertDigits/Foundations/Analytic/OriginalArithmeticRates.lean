import LambertDigits.Foundations.Analytic.OriginalArithmeticAtoms
import LambertDigits.Foundations.Analytic.OriginalPoissonRate
import LambertDigits.Foundations.Analytic.ArithmeticMajorantBudget
import LambertDigits.Foundations.Analytic.ArithmeticAntipinningConvergence
import LambertDigits.Arithmetic.Model.MinusKernelRates

/-!
# The full printed antipinning rate for the original arithmetic fields

All statements are uniform over the actual source mask and original
coupling at each real scale. The displayed middle expression uses the
attained maximum Poisson atom and the unchanged original incidence count.
-/

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model
open scoped Classical Topology

namespace LambertDigits.Foundations.Analytic
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

/-- Paper: eq:arith-antipin (Equation B.40), the exact displayed middle
expression for an original full-prime field and its incidence count. -/
def originalMaximumMajorant {S : Type} [Fintype S] {J k : ℕ}
    (Y : ℝ) (I : ℕ) (F : ReadField S J k) : ℝ :=
  Real.sqrt (poissonMaximumAtom (poissonMean Y)) +
    3 * m1 Y * F.Kbar /
      ((I : ℝ) * Real.log (1 / poissonMaximumAtom (poissonMean Y)))

/-- Paper: eq:arith-antipin (Equation B.40), both printed inequalities
for the actual original plus-omega field, uniformly over its source mask
and unchanged coupling at every sufficiently large real scale. -/
theorem plusOmegaAntipinningBounds {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ good : Fin (Q Y) → Prop,
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        (LambertDigits.Probability.Coupling.toCore (LambertDigits.Arithmetic.Model.PaperArray.kernelField Y η good K)).S2 /
          (I Y η : ℝ) ≤
            originalMaximumMajorant Y (I Y η) (LambertDigits.Arithmetic.Model.PaperArray.kernelField Y η good K) ∧
        originalMaximumMajorant Y (I Y η) (LambertDigits.Arithmetic.Model.PaperArray.kernelField Y η good K) ≤
          B * arithmeticAntipinningRate Y := by
  obtain ⟨A, hA, hDensity⟩ := LambertDigits.Arithmetic.Model.divisor_density_lemma_a5
  obtain ⟨B, hB, hrate⟩ := originalAntipinningMajorantBound hA.le hη
  refine ⟨B, hB, ?_⟩
  have hratio := normalization_tendsto.eventually
    (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))
  filter_upwards [hrate, D_tendsto.eventually_ge_atTop 3,
    lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1,
    eventually_x0_lt_ell, hratio, poisson_mean_tendsto.eventually_ge_atTop 2,
    eta0_tendsto.eventually (ge_mem_nhds (Real.exp_pos (-6)))]
      with Y hrateY hD hlam hnu hx hr hμ hcap
  intro good K
  have hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y := by
    intro a ha haD
    exact dvd_Q_of_le_D_sq hlam hnu ha
      (haD.trans (le_self_pow (Nat.succ_le_of_lt (D_pos Y))
        (by decide : (2 : ℕ) ≠ 0)))
  have hJ : 0 < J Y η := J_pos Y hη (by linarith) hx
  have hJI : J Y η ≤ I Y η := by
    simpa only [LambertDigits.Additive.Model.TameParameters.J_one, LambertDigits.Additive.Model.TameParameters.I_one]
      using arithmeticCentralCountLeIncidence 1 Y η
  have hI : 0 < I Y η := hJ.trans_le hJI
  have hm1 : 0 ≤ m1 Y := Real.rpow_nonneg (by linarith) _
  have hmax := poissonMaximumAtomPos (poisson_mean_nonneg Y)
  have hmaxcap : poissonMaximumAtom (poissonMean Y) ≤ eta0 Y :=
    poissonMaximumAtomLePracticalCap hμ
  have hcap1 : eta0 Y < 1 :=
    hcap.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hbudget := LambertDigits.Arithmetic.Model.PaperArray.kernel_field_norm_budget
    LambertDigits.Probability.Coupling.core_budget_contract LambertDigits.Probability.Coupling.core_projection_contract
    hA.le hη hηhalf hdQ hx hr (hDensity _ hD) good K
  constructor
  · exact plusOmegaMaximumAntipinning Y η hηhalf hdQ good K hI
      (hmaxcap.trans hcap) hm1
  · have hb := arithmeticMajorantLeBudget (I := (I Y η : ℝ))
      hmax hmaxcap hcap1 hm1 (LambertDigits.Arithmetic.Model.PaperArray.kernelField Y η good K).Kbar_nonneg
      (by exact_mod_cast hJ) (by exact_mod_cast hJI) hbudget
    apply hb.trans
    apply le_trans _ hrateY
    linarith [Real.sqrt_nonneg (eta0 Y)]

/-- Paper: eq:arith-antipin (Equation B.40), the actual plus-omega
maximum-atom majorant and finite square sum are uniformly o(1), with a
single real threshold preceding every source mask and original coupling. -/
theorem plusOmegaAntipinningUniformZero {η : ℝ} (hη : 0 < η)
    (hηhalf : η ≤ 1 / 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ good : Fin (Q Y) → Prop,
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        (LambertDigits.Probability.Coupling.toCore (LambertDigits.Arithmetic.Model.PaperArray.kernelField Y η good K)).S2 /
          (I Y η : ℝ) ≤
            originalMaximumMajorant Y (I Y η) (LambertDigits.Arithmetic.Model.PaperArray.kernelField Y η good K) ∧
        originalMaximumMajorant Y (I Y η) (LambertDigits.Arithmetic.Model.PaperArray.kernelField Y η good K) ≤ ε := by
  obtain ⟨B, _hB, hbound⟩ := plusOmegaAntipinningBounds hη hηhalf
  have hlim : Tendsto (fun Y : ℝ => B * arithmeticAntipinningRate Y) atTop (𝓝 0) := by
    simpa only [mul_zero] using arithmeticAntipinningRateTendsto.const_mul B
  apply eventually_atTop.mp
  filter_upwards [hbound, hlim.eventually (ge_mem_nhds hε)] with Y hY hsmall
  intro good K
  exact ⟨(hY good K).1, (hY good K).2.trans hsmall⟩

/-- Paper: eq:arith-antipin (Equation B.40), both printed inequalities
for the actual original minus-omega field, uniformly over its source mask
and unchanged coupling at every sufficiently large real scale. -/
theorem minusOmegaAntipinningBounds {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ good : Fin (Q Y) → Prop,
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        (LambertDigits.Probability.Coupling.toCore (LambertDigits.Arithmetic.Model.MinusArray.kernelField Y η good K)).S2 /
          (I Y η : ℝ) ≤
            originalMaximumMajorant Y (I Y η) (LambertDigits.Arithmetic.Model.MinusArray.kernelField Y η good K) ∧
        originalMaximumMajorant Y (I Y η) (LambertDigits.Arithmetic.Model.MinusArray.kernelField Y η good K) ≤
          B * arithmeticAntipinningRate Y := by
  obtain ⟨A, hA, hDensity⟩ := LambertDigits.Arithmetic.Model.divisor_density_lemma_a5
  obtain ⟨B, hB, hrate⟩ := originalAntipinningMajorantBound hA.le hη
  refine ⟨B, hB, ?_⟩
  have hratio := normalization_tendsto.eventually
    (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))
  filter_upwards [hrate, D_tendsto.eventually_ge_atTop 3,
    lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1,
    eventually_x0_lt_ell, hratio, poisson_mean_tendsto.eventually_ge_atTop 2,
    eta0_tendsto.eventually (ge_mem_nhds (Real.exp_pos (-6)))]
      with Y hrateY hD hlam hnu hx hr hμ hcap
  intro good K
  have hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y := by
    intro a ha haD
    exact dvd_Q_of_le_D_sq hlam hnu ha
      (haD.trans (le_self_pow (Nat.succ_le_of_lt (D_pos Y))
        (by decide : (2 : ℕ) ≠ 0)))
  have hJ : 0 < J Y η := J_pos Y hη (by linarith) hx
  have hJI : J Y η ≤ I Y η := by
    simpa only [LambertDigits.Additive.Model.TameParameters.J_one, LambertDigits.Additive.Model.TameParameters.I_one]
      using arithmeticCentralCountLeIncidence 1 Y η
  have hI : 0 < I Y η := hJ.trans_le hJI
  have hm1 : 0 ≤ m1 Y := Real.rpow_nonneg (by linarith) _
  have hmax := poissonMaximumAtomPos (poisson_mean_nonneg Y)
  have hmaxcap : poissonMaximumAtom (poissonMean Y) ≤ eta0 Y :=
    poissonMaximumAtomLePracticalCap hμ
  have hcap1 : eta0 Y < 1 :=
    hcap.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hbudget := LambertDigits.Arithmetic.Model.MinusArray.kernel_field_norm_budget
    LambertDigits.Probability.Coupling.core_budget_contract LambertDigits.Probability.Coupling.core_projection_contract
    hA.le hη hηhalf hdQ hx hr (hDensity _ hD) good K
  constructor
  · exact minusOmegaMaximumAntipinning Y η hηhalf hdQ good K hI
      (hmaxcap.trans hcap) hm1
  · have hb := arithmeticMajorantLeBudget (I := (I Y η : ℝ))
      hmax hmaxcap hcap1 hm1 (LambertDigits.Arithmetic.Model.MinusArray.kernelField Y η good K).Kbar_nonneg
      (by exact_mod_cast hJ) (by exact_mod_cast hJI) hbudget
    apply hb.trans
    apply le_trans _ hrateY
    linarith [Real.sqrt_nonneg (eta0 Y)]

/-- Paper: eq:arith-antipin (Equation B.40), the actual minus-omega
maximum-atom majorant and finite square sum are uniformly o(1), with a
single real threshold preceding every source mask and original coupling. -/
theorem minusOmegaAntipinningUniformZero {η : ℝ} (hη : 0 < η)
    (hηhalf : η ≤ 1 / 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ good : Fin (Q Y) → Prop,
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        (LambertDigits.Probability.Coupling.toCore (LambertDigits.Arithmetic.Model.MinusArray.kernelField Y η good K)).S2 /
          (I Y η : ℝ) ≤
            originalMaximumMajorant Y (I Y η) (LambertDigits.Arithmetic.Model.MinusArray.kernelField Y η good K) ∧
        originalMaximumMajorant Y (I Y η) (LambertDigits.Arithmetic.Model.MinusArray.kernelField Y η good K) ≤ ε := by
  obtain ⟨B, _hB, hbound⟩ := minusOmegaAntipinningBounds hη hηhalf
  have hlim : Tendsto (fun Y : ℝ => B * arithmeticAntipinningRate Y) atTop (𝓝 0) := by
    simpa only [mul_zero] using arithmeticAntipinningRateTendsto.const_mul B
  apply eventually_atTop.mp
  filter_upwards [hbound, hlim.eventually (ge_mem_nhds hε)] with Y hY hsmall
  intro good K
  exact ⟨(hY good K).1, (hY good K).2.trans hsmall⟩

/-- Paper: eq:arith-antipin (Equation B.40), both printed inequalities
for the actual original tame additive plus field, with its enlarged
incidence count and unchanged real source. The bound is uniform over
all source masks and all actual enlarged couplings. -/
theorem tamePlusAntipinningBounds {f : ℕ → ℕ} (hf : LambertDigits.Additive.Model.additive f) (C : ℕ)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ good : Fin (Q Y) → Prop,
      ∀ K : ∀ s : Fin (Q Y), LambertDigits.Additive.Model.TameParameters.ModelCoupling C Y s,
        (LambertDigits.Probability.Coupling.toCore (LambertDigits.Additive.Model.TameModel.modelField f C Y η good K)).S2 /
          (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) ≤
            originalMaximumMajorant Y (LambertDigits.Additive.Model.TameParameters.I C Y η)
              (LambertDigits.Additive.Model.TameModel.modelField f C Y η good K) ∧
        originalMaximumMajorant Y (LambertDigits.Additive.Model.TameParameters.I C Y η)
          (LambertDigits.Additive.Model.TameModel.modelField f C Y η good K) ≤
            B * arithmeticAntipinningRate Y := by
  obtain ⟨A, hA, hDensity⟩ := LambertDigits.Arithmetic.Model.divisor_density_lemma_a5
  obtain ⟨B, hB, hrate⟩ := originalAntipinningMajorantBound hA.le hη
  refine ⟨B, hB, ?_⟩
  have hratio := (LambertDigits.Additive.Model.TameParameters.normalization_tendsto C).eventually
    (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))
  filter_upwards [hrate, D_tendsto.eventually_ge_atTop 3,
    lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1,
    LambertDigits.Additive.Model.TameParameters.eventually_x0_lt_ell C, hratio,
    poisson_mean_tendsto.eventually_ge_atTop 2,
    eta0_tendsto.eventually (ge_mem_nhds (Real.exp_pos (-6)))]
      with Y hrateY hD hlam hnu hx hr hμ hcap
  intro good K
  have hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y := by
    intro a ha haD
    exact dvd_Q_of_le_D_sq hlam hnu ha
      (haD.trans (le_self_pow (Nat.succ_le_of_lt (D_pos Y))
        (by decide : (2 : ℕ) ≠ 0)))
  have hJ : 0 < LambertDigits.Additive.Model.TameParameters.J C Y η :=
    LambertDigits.Additive.Model.TameParameters.J_pos C Y hη (by linarith) hx
  have hJI := arithmeticCentralCountLeIncidence C Y η
  have hI : 0 < LambertDigits.Additive.Model.TameParameters.I C Y η := hJ.trans_le hJI
  have hm1 : 0 ≤ m1 Y := Real.rpow_nonneg (by linarith) _
  have hmax := poissonMaximumAtomPos (poisson_mean_nonneg Y)
  have hmaxcap : poissonMaximumAtom (poissonMean Y) ≤ eta0 Y :=
    poissonMaximumAtomLePracticalCap hμ
  have hcap1 : eta0 Y < 1 :=
    hcap.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hbudget := LambertDigits.Additive.Model.TameModel.model_field_norm_budget f C
    hA.le hη hηhalf hdQ hx hr (hDensity _ hD) good K
  constructor
  · exact tamePlusMaximumAntipinning hf C hC Y η hηhalf hdQ good K hI
      (hmaxcap.trans hcap) hm1
  · have hb := arithmeticMajorantLeBudget
      (I := (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ))
      hmax hmaxcap hcap1 hm1 (LambertDigits.Additive.Model.TameModel.modelField f C Y η good K).Kbar_nonneg
      (by exact_mod_cast hJ) (by exact_mod_cast hJI) hbudget
    apply hb.trans
    apply le_trans _ hrateY
    linarith [Real.sqrt_nonneg (eta0 Y)]

/-- Paper: eq:arith-antipin (Equation B.40), the actual tame additive
plus maximum-atom majorant and finite square sum are uniformly o(1)
over source masks and the original enlarged couplings. -/
theorem tamePlusAntipinningUniformZero {f : ℕ → ℕ} (hf : LambertDigits.Additive.Model.additive f) (C : ℕ)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ good : Fin (Q Y) → Prop,
      ∀ K : ∀ s : Fin (Q Y), LambertDigits.Additive.Model.TameParameters.ModelCoupling C Y s,
        (LambertDigits.Probability.Coupling.toCore (LambertDigits.Additive.Model.TameModel.modelField f C Y η good K)).S2 /
          (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) ≤
            originalMaximumMajorant Y (LambertDigits.Additive.Model.TameParameters.I C Y η)
              (LambertDigits.Additive.Model.TameModel.modelField f C Y η good K) ∧
        originalMaximumMajorant Y (LambertDigits.Additive.Model.TameParameters.I C Y η)
          (LambertDigits.Additive.Model.TameModel.modelField f C Y η good K) ≤ ε := by
  obtain ⟨B, _hB, hbound⟩ := tamePlusAntipinningBounds hf C hC hη hηhalf
  have hlim : Tendsto (fun Y : ℝ => B * arithmeticAntipinningRate Y) atTop (𝓝 0) := by
    simpa only [mul_zero] using arithmeticAntipinningRateTendsto.const_mul B
  apply eventually_atTop.mp
  filter_upwards [hbound, hlim.eventually (ge_mem_nhds hε)] with Y hY hsmall
  intro good K
  exact ⟨(hY good K).1, (hY good K).2.trans hsmall⟩

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.plusOmegaAntipinningBounds
#print axioms LambertDigits.Foundations.Analytic.minusOmegaAntipinningBounds
#print axioms LambertDigits.Foundations.Analytic.tamePlusAntipinningBounds
#print axioms LambertDigits.Foundations.Analytic.plusOmegaAntipinningUniformZero
#print axioms LambertDigits.Foundations.Analytic.minusOmegaAntipinningUniformZero
#print axioms LambertDigits.Foundations.Analytic.tamePlusAntipinningUniformZero
