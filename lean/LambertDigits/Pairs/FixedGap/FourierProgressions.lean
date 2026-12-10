import LambertDigits.Pairs.FixedGap.FourierResonances
import LambertDigits.Pairs.FixedGap.CharacterProgressions

/-! # Exact Fourier decomposition of the literal dyadic progression count -/
noncomputable section
open Filter Finset MeasureTheory
open scoped Classical BigOperators Topology
namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport

/-- Paper: lem:sg-progressions (Lemma C.2), the finite count split before any model approximation. -/
theorem finiteCountResonanceSplit {t : ℕ} (ht : 0 < t)
    (S : Finset ℕ) (v : ℕ → ℤ) {L : ℝ} (hL : 4 ≤ L) :
    ((S.filter (fun n => v n = 0)).card : ℂ) -
      (∑ n ∈ S, if (t : ℤ) ∣ v n then LambertDigits.Collision.kernel L ((v n : ℝ) / t) else 0) =
      (1 / (t : ℂ)) * ∑ j ∈ range t,
        (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ((1 - LambertDigits.Collision.eta (L * x) : ℝ) : ℂ) *
            ∑ n ∈ S, LambertDigits.Correlation.Interface.ePhase (((j : ℝ) + x) / t * (v n : ℝ))) := by
  have hc : ((S.filter (fun n => v n = 0)).card : ℂ) =
      ∑ n ∈ S, if v n = 0 then (1 : ℂ) else 0 := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hc]
  simp_rw [resonanceLowHighSplit ht _ hL]
  rw [sum_add_distrib, add_sub_cancel_left, ← mul_sum, sum_comm]
  congr 1
  apply sum_congr rfl
  intro j _
  simp_rw [mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  intro n _
  have hw : Continuous (fun x : ℝ => ((1 - LambertDigits.Collision.eta (L * x) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.sub
      (LambertDigits.Collision.eta_continuous.comp (continuous_const.mul continuous_id)))
  have hp : Continuous (fun x : ℝ => LambertDigits.Correlation.Interface.ePhase (((j : ℝ) + x) / t * (v n : ℝ))) :=
    LambertDigits.Collision.continuous_ePhase.comp
      (((continuous_const.add continuous_id).div_const _).mul_const _)
  exact (hw.mul hp).intervalIntegrable _ _

/-- Paper: lem:sg-progressions (Lemma C.2), the signed progression predicate agrees with the actual source. -/
theorem progressionCountAsFilteredSource {c t W : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (b : ℕ) (m s : ℤ)
    (u : ℝ) (hW : 0 < W) :
    progressionCount d b m s W u =
      ((initialClass u W (naturalResidue W s)).filter
        (fun n => exponentDifference d b n - m = 0)).card := by
  unfold progressionCount
  congr 1
  ext n
  simp only [initialClass, sample, mem_filter, integerResidueIff hW,
    sub_eq_zero, and_assoc]

/-- Paper: lem:sg-progressions (Lemma C.2), exact high-frequency remainder of the true low term. -/
theorem progressionFourierSplit {c t W : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (b : ℕ) (m s : ℤ)
    (u : ℝ) (hW : 0 < W) {L : ℝ} (hL : 4 ≤ L) :
    (progressionCount d b m s W u : ℂ) -
      (∑ n ∈ initialClass u W (naturalResidue W s), trueLowPart d b m L n) =
      (1 / (t : ℂ)) * ∑ j ∈ range t,
        (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ((1 - LambertDigits.Collision.eta (L * x) : ℝ) : ℂ) *
            phaseProgressionSum d b m s W u (((j : ℝ) + x) / t)) := by
  rw [progressionCountAsFilteredSource d b m s u hW]
  simpa only [trueLowPart, phaseProgressionSum, Int.cast_sub] using
    finiteCountResonanceSplit (show 0 < t by have := d.one_le_t; omega)
      (initialClass u W (naturalResidue W s)) (fun n => exponentDifference d b n - m) hL

end LambertDigits.Pairs.FixedGap
#print axioms LambertDigits.Pairs.FixedGap.finiteCountResonanceSplit
#print axioms LambertDigits.Pairs.FixedGap.progressionFourierSplit
