import LambertDigits.Pairs.FixedGap.LowComparison
import LambertDigits.Pairs.FixedGap.LowModel
import LambertDigits.Pairs.FixedGap.LowParameters
import LambertDigits.Pairs.FixedGap.GoodEventRate

/-! # The complete low-frequency progression estimate with its literal errors -/

noncomputable section
open Filter Finset
open scoped BigOperators Classical Topology

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:sg-progressions (Lemma C.2), the true low-frequency
progression sum with all five actual errors. Every source, class weight,
Poisson mass and dependent recorded correction is the literal one. -/
theorem lowFrequencyProgressionBudget :
    ∃ K R H : ℝ, 0 < K ∧ 0 < R ∧ 0 < H ∧
      ∀ {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
        (b : ℕ), 1 ≤ b → ∀ m : ℤ, ∀ᶠ u : ℝ in atTop,
        ∀ W : ℕ, 1 ≤ W → W ∣ modelPeriod u →
          (W : ℝ) ≤ LambertDigits.Correlation.Interface.lam u ^ 25 → ∀ s : ℤ,
      ‖(((W : ℝ) / u : ℝ) : ℂ) *
          (∑ n ∈ initialClass u W (naturalResidue W s), trueLowPart d b m (L₀ u) n) -
        (centralMass u * classFactor d b m s W u : ℝ)‖ ≤
        (2 * K / L₀ u) * (14 / LambertDigits.Correlation.Interface.lam u ^ 5) +
        (R * recordedShiftConstant d m * tailBudget u / (L₀ u) ^ 2) *
          (1 + (W : ℝ) / u) *
            (centralMass u * (1 + 2 * L₀ u) + 8 / LambertDigits.Correlation.Interface.lam u ^ 4) +
        (1 + (W : ℝ) / u) * (8 * (K / L₀ u) / LambertDigits.Correlation.Interface.lam u ^ 4) +
        (modelPeriod u : ℝ) / u * (K / L₀ u) +
        H * (L₀ u) ^ 2 / (modelMean u * Real.sqrt (modelMean u)) := by
  obtain ⟨K, hK, hkernel⟩ := kernel_uniform_bound
  obtain ⟨R, hR, hshift⟩ := recordedKernelShiftBound
  obtain ⟨H, hH, hmain⟩ := poissonKernelMainTerm
  refine ⟨K, R, H, hK, hR, hH, ?_⟩
  intro c t d b hb m
  filter_upwards [eventually_gt_atTop (0 : ℝ), L₀_tendsto.eventually_ge_atTop 2,
    tailBudgetBoundsEventually, recordedShiftScaleEventually d m,
    exceptionalPrimesEventuallySmall d, modelUpperAboveCutoffEventually,
    modelPairCoupling b hb, badSourceMassEventually b, modelMeanDeviationEventually,
    lambdaTendstoAtTop.eventually_ge_atTop 1]
      with u hu hL hw hscale hS horder hcoupling hbad hmean hlam
  intro W hW hWQ hWbound s
  have hW0 : 0 < W := by omega
  have hLp : 0 < L₀ u := by linarith
  have hμ : 0 < modelMean u := by linarith [hmean.2.2]
  let C : ∀ a : Fin (modelPeriod u),
      TwoShiftsPairCoupling u (LambertDigits.Correlation.Interface.lam u) (modelPeriod u)
        (modelPrimes u) (b : ℤ) a := fun a => Classical.choice (hcoupling a)
  let A := initialClass u W (naturalResidue W s)
  let α : ℂ := (((W : ℝ) / u : ℝ) : ℂ)
  let T : ℂ := α * ∑ n ∈ A, trueLowPart d b m (L₀ u) n
  let V : ℂ := α * ∑ n ∈ A, recordedLowPart d u b m (L₀ u) n
  let Z : ℂ := α * ∑ n ∈ A, recordedIndicator d u b m n *
    kernel (L₀ u) (pairDifference (modelPrimes u) (b : ℤ) n)
  let pD : ℂ := (centralMass u * classFactor d b m s W u : ℝ)
  have hbadStep : ‖T-V‖ ≤ (2 * K / L₀ u) * (14 / LambertDigits.Correlation.Interface.lam u ^ 5) := by
    have he := normalizedLowExchange d hu b m W (naturalResidue W s) hS horder
      (by positivity : 0 ≤ K / L₀ u) (hkernel (L₀ u) hLp)
    apply he.trans
    have h := mul_le_mul_of_nonneg_left (hbad W (naturalResidue W s) hW0 hWQ hWbound)
      (show 0 ≤ 2 * (K / L₀ u) by positivity)
    convert h using 1 <;> ring
  have hshiftStep : ‖V-Z‖ ≤
      (R * recordedShiftConstant d m * tailBudget u / (L₀ u) ^ 2) *
        (1 + (W : ℝ) / u) *
          (centralMass u * (1 + 2 * L₀ u) + 8 / LambertDigits.Correlation.Interface.lam u ^ 4) := by
    have h := hshift d hu hLp
      (show 0 ≤ recordedShiftConstant d m * tailBudget u by
        exact mul_nonneg (recordedShiftConstantPositive d m).le (Nat.cast_nonneg _))
      hscale b m hW0 hWQ (naturalResidue W s) C
      (fun n => recordedShiftBound d u b m hw.1 n)
    convert h using 1 <;> ring
  have hmodelStep : ‖Z-pD‖ ≤
      (1 + (W : ℝ) / u) * (8 * (K / L₀ u) / LambertDigits.Correlation.Interface.lam u ^ 4) +
        (modelPeriod u : ℝ) / u * (K / L₀ u) +
        H * (L₀ u) ^ 2 / (modelMean u * Real.sqrt (modelMean u)) :=
    recordedKernelMainTerm d hu b m s hW0 hWQ C (hkernel (L₀ u) hLp)
      (hmain (modelMean u) (L₀ u) hμ hL)
  have htriangle : ‖T-pD‖ ≤ ‖T-V‖ + ‖V-Z‖ + ‖Z-pD‖ := by
    calc
      _ = ‖(T-V) + (V-Z) + (Z-pD)‖ := by congr 1; ring
      _ ≤ ‖(T-V) + (V-Z)‖ + ‖Z-pD‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
  apply htriangle.trans
  convert add_le_add (add_le_add hbadStep hshiftStep) hmodelStep using 1 <;> ring

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.lowFrequencyProgressionBudget
