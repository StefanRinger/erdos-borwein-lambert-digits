import LambertDigits.Foundations.Analytic.PoissonMaximumLogarithm
import LambertDigits.NumberFields.Galois.ResonanceMean

/-! the logarithm of the actual active maximum Poisson atom.
The existing actual active-mean ratio tends to kappa>0. The bounded
logarithmic remainder therefore converts half log(mu) to nu/2.
This gives the surrounding text of the corresponding statement with a=1 and the corresponding statement with
a=ceil(r/t), using the actual attained maximum throughout.
-/

noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.NumberFields.Galois.ActiveSourceModel

/-- Paper: eq:arith-antipin (Equation B.40) and eq:arith-merged-antipin
(Equation B.48), the actual active mean has logarithm nu+O(1). -/
theorem activePoissonMeanLogarithmBound {P₀ : Set ℕ} {κ : ℝ}
    (hκ : 0 < κ) (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P₀ κ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ Y : ℝ in atTop,
      |Real.log (mean P₀ Y) - nu Y| ≤ B := by
  refine ⟨|Real.log (κ / 2)| + |Real.log (2 * κ)|, by positivity, ?_⟩
  have hupper := (mean_div_lambda_tendsto hM).eventually
    (ge_mem_nhds (by linarith : κ < 2 * κ))
  filter_upwards [mean_eventually_lower hκ hM, hupper,
    lambda_tendsto.eventually_gt_atTop 0] with Y hlo hhi hlam
  have hhalf : 0 < κ / 2 := by positivity
  have hdouble : 0 < 2 * κ := by positivity
  have hμ : 0 < mean P₀ Y := (mul_pos hhalf hlam).trans_le hlo
  have hmul : mean P₀ Y ≤ (2 * κ) * lambda Y := (div_le_iff₀ hlam).mp hhi
  have hl := Real.log_le_log (mul_pos hhalf hlam) hlo
  have hu := Real.log_le_log hμ hmul
  rw [Real.log_mul hhalf.ne' hlam.ne'] at hl
  rw [Real.log_mul hdouble.ne' hlam.ne'] at hu
  change Real.log (κ / 2) + nu Y ≤ Real.log (mean P₀ Y) at hl
  change Real.log (mean P₀ Y) ≤ Real.log (2 * κ) + nu Y at hu
  apply abs_le.mpr
  constructor <;> linarith [neg_abs_le (Real.log (κ / 2)),
    le_abs_self (Real.log (2 * κ)), abs_nonneg (Real.log (κ / 2)),
    abs_nonneg (Real.log (2 * κ))]

/-- Paper: eq:arith-antipin (Equation B.40) and eq:arith-merged-antipin
(Equation B.48), the text's exact two-sided logarithmic remainder for
the actual maximum and any fixed positive event-multiplicity factor. -/
theorem activePoissonMaximumLogarithmBound {P₀ : Set ℕ} {κ : ℝ}
    (hκ : 0 < κ) (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P₀ κ)
    (a : ℝ) (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ Y : ℝ in atTop,
      |Real.log (1 / (a * poissonMaximumAtom (mean P₀ Y))) - nu Y / 2| ≤ B := by
  obtain ⟨B₁, hB₁, hb₁⟩ := poissonMaximumLogarithmEventuallyBounded a ha
  obtain ⟨B₂, hB₂, hb₂⟩ := activePoissonMeanLogarithmBound hκ hM
  refine ⟨B₁ + B₂ / 2, by positivity, ?_⟩
  filter_upwards [(mean_tendsto hκ hM).eventually hb₁, hb₂] with Y h₁ h₂
  calc
    _ = |(Real.log (1 / (a * poissonMaximumAtom (mean P₀ Y))) -
          Real.log (mean P₀ Y) / 2) + (Real.log (mean P₀ Y) - nu Y) / 2| := by
      congr 1
      ring
    _ ≤ |Real.log (1 / (a * poissonMaximumAtom (mean P₀ Y))) -
          Real.log (mean P₀ Y) / 2| + |(Real.log (mean P₀ Y) - nu Y) / 2| :=
      abs_add_le _ _
    _ = |Real.log (1 / (a * poissonMaximumAtom (mean P₀ Y))) -
          Real.log (mean P₀ Y) / 2| + |Real.log (mean P₀ Y) - nu Y| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ B₁ + B₂ / 2 := add_le_add h₁
      (div_le_div_of_nonneg_right h₂ (by norm_num))

/-- Paper: eq:arith-antipin (Equation B.40) and eq:arith-merged-antipin
(Equation B.48), log(1/(a*eta_0))=nu/2+O(1), on the real source. -/
theorem activePoissonMaximumLogarithmIsBigO {P₀ : Set ℕ} {κ : ℝ}
    (hκ : 0 < κ) (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P₀ κ)
    (a : ℝ) (ha : 0 < a) :
    (fun Y : ℝ => Real.log (1 / (a * poissonMaximumAtom (mean P₀ Y))) - nu Y / 2)
      =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  obtain ⟨B, _, hB⟩ := activePoissonMaximumLogarithmBound hκ hM a ha
  apply Asymptotics.IsBigO.of_bound B
  filter_upwards [hB] with Y hY
  simpa only [Real.norm_eq_abs, norm_one, abs_one, mul_one] using hY

/-- Paper: eq:arith-antipin (Equation B.40), the exact surrounding text
log(1/eta_0)=nu/2+O(1) for the actual unscaled maximum atom. -/
theorem arithmeticPoissonMaximumLogarithmIsBigO {P₀ : Set ℕ} {κ : ℝ}
    (hκ : 0 < κ) (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P₀ κ) :
    (fun Y : ℝ => Real.log (1 / poissonMaximumAtom (mean P₀ Y)) - nu Y / 2)
      =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  simpa only [one_mul] using activePoissonMaximumLogarithmIsBigO hκ hM 1 (by norm_num)

#print axioms activePoissonMeanLogarithmBound
#print axioms activePoissonMaximumLogarithmBound
#print axioms activePoissonMaximumLogarithmIsBigO
#print axioms arithmeticPoissonMaximumLogarithmIsBigO
end LambertDigits.Foundations.Analytic
