import LambertDigits.Normality.Divergence.Pisot.TorusGain
import LambertDigits.Normality.Divergence.Pisot.RemainderSource

/-! # The actual finite pivot record and its binary entropy gain -/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Normality.Divergence.Exponential
open scoped Classical Topology

namespace LambertDigits.Normality.Divergence.Pisot

set_option backward.isDefEq.respectTransparency false

variable {a : ℕ}

def multiplicativeAngle (a : ℕ) (β : ℝ) : ℝ := Real.log β / Real.log a

def multiplicativeTheta (d : MStarDataDiv a) (β κ : ℝ) (Y : ℕ) : ℝ :=
  ActiveParameters.atomTheta d κ
    (paperAtomConstant (multiplicativeAngle a β) κ
      (paperReserveConstant (multiplicativeAngle a β))) Y

def multiplicativePivotData (d : MStarDataDiv a) (β κ : ℝ) : ModelData d :=
  multiplicativeArithmeticData d (multiplicativeTheta d β κ)
    (fun _ _ _ _ _ => 0)

def multiplicativeForwardEmbedding (d : MStarDataDiv a) (Y : ℕ) :
    multiplicativeForwardOffset d Y ↪ ↥(multiplicativeShifts d Y) :=
  ⟨multiplicativeForwardIndex d Y, multiplicative_forward_index_injective d Y⟩

def multiplicativePivotRecordCode (d : MStarDataDiv a) (Y : ℕ) :
    SourcesCode (multiplicativePivotRecord d Y) := natSourcesCode _

def multiplicativeSelectionRecord (d : MStarDataDiv a) (β κ : ℝ) (Y s : ℕ)
    (w : multiplicativeRemainderCode d Y s) (z : multiplicativeField d Y) :
    multiplicativePivotRecord d Y :=
  (multiplicativePivotData d β κ).actualPivotCounts Y s w
    (multiplicativeAngle a β) (ActiveParameters.vbar d Y)
    (ActiveParameters.L0 d Y) (ActiveParameters.atomK d κ Y)
    (ActiveParameters.reserveThreshold d (multiplicativeAngle a β) Y)
    (multiplicativeForwardProjection d Y z)

def multiplicativeEtaNat (d : MStarDataDiv a) (β κ : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d Y))) (w z : ℕ) : ℕ :=
  (multiplicativePivotRecordCode d Y).code
    (multiplicativeSelectionRecord d β κ Y s.val
      (multiplicativeRemainderNatDecoder d Y s.val w)
      ((multiplicativeFieldCode d Y).decode z))

def multiplicativeGainNat (d : MStarDataDiv a) (β κ : ℝ) (Y : ℕ)
    (_s : Fin (frameworkModulus (multiplicativeD d Y))) (_w e : ℕ) : ℝ :=
  (multiplicativePivotData d β κ).score Y
    ((multiplicativePivotRecordCode d Y).decode e) / Real.log 2

/-- Paper: thm:J (Theorem 7.1), Appendix: exact natural coding of the retained pivot record and binary gain.
-/
theorem multiplicative_angle_pos (d : MStarDataDiv a) {β : ℝ} (hβ : 1 < β) :
    0 < multiplicativeAngle a β := by
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  exact div_pos (Real.log_pos hβ) (Real.log_pos ha)

/-- Paper: thm:J (Theorem 7.1), Appendix: exact natural coding of the retained pivot record and binary gain.
-/
theorem multiplicative_angle_log (d : MStarDataDiv a) (β : ℝ) :
    Real.log a * multiplicativeAngle a β = Real.log β := by
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  unfold multiplicativeAngle
  field_simp [(Real.log_pos ha).ne']

/-- Paper: thm:J (Theorem 7.1), Appendix: exact natural coding of the retained pivot record and binary gain.
-/
theorem multiplicative_pivot_data_parameter (d : MStarDataDiv a) (β κ : ℝ) :
    (multiplicativePivotData d β κ).PaperParameters 2 :=
  multiplicative_arithmetic_data_parameter d _ _

/-- Paper: thm:J (Theorem 7.1), Appendix: exact natural coding of the retained pivot record and binary gain.
-/
theorem multiplicative_pivot_data_mean (d : MStarDataDiv a) (β κ : ℝ) (Y : ℕ) :
    (multiplicativePivotData d β κ).mean Y = multiplicativeModelMass d Y :=
  multiplicative_arithmetic_data_mean d _ _ Y

/-- Paper: thm:J (Theorem 7.1), Appendix: exact natural coding of the retained pivot record and binary gain.
-/
theorem eventually_multiplicative_theta (d : MStarDataDiv a) {β κ : ℝ}
    (hβ : 1 < β) (hκ : 0 < κ) :
    ∀ᶠ Y in atTop, 0 < multiplicativeTheta d β κ Y ∧ multiplicativeTheta d β κ Y < 1 :=
  ActiveParameters.atomTheta_between_zero_one_eventually d hκ
    (paperAtomConstant_pos (multiplicative_angle_pos d hβ)
      (paperReserveConstant_pos (multiplicative_angle_pos d hβ)))

/-- Paper: thm:J (Theorem 7.1), Appendix: exact natural coding of the retained pivot record and binary gain.
-/
theorem eventually_multiplicative_gain_nat_nonneg (d : MStarDataDiv a)
    {β κ : ℝ} (hβ : 1 < β) (hκ : 0 < κ) :
    ∀ᶠ Y in atTop, ∀ s w e, 0 ≤ multiplicativeGainNat d β κ Y s w e := by
  filter_upwards [eventually_multiplicative_theta d hβ hκ] with Y hθ s w e
  have hlogθ : 0 ≤ Real.log (1 / multiplicativeTheta d β κ Y) :=
    Real.log_nonneg ((le_div_iff₀ hθ.1).mpr (by linarith [hθ.2]))
  unfold multiplicativeGainNat ModelData.score
  apply div_nonneg _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  exact mul_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) hlogθ

/-- Paper: thm:J (Theorem 7.1), Appendix: exact natural coding of the retained pivot record and binary gain.
-/
theorem multiplicative_gain_nat_at_source (d : MStarDataDiv a) (β κ : ℝ)
    (Y : ℕ) (s : Fin (frameworkModulus (multiplicativeD d Y))) (ω : ℕ) :
    multiplicativeGainNat d β κ Y s (multiplicativeWNat d Y s ω)
      (multiplicativeEtaNat d β κ Y s (multiplicativeWNat d Y s ω)
        (multiplicativeZStarNat d Y s ω)) =
      (multiplicativePivotData d β κ).score Y
        (multiplicativeSelectionRecord d β κ Y s.val
          ((multiplicativeProtocol d Y s.val).encode
            (multiplicativeSourceNat d Y s ω))
          ((multiplicativeSourcesCode d Y).decode ω).2) / Real.log 2 := by
  simp only [multiplicativeGainNat, multiplicativeEtaNat, multiplicativeZStarNat,
    LambertDigits.Examples.Poisson.sources_code_decode_code, multiplicative_w_nat_decode]

/-- Paper: thm:J (Theorem 7.1), Appendix: exact natural coding of the retained pivot record and binary gain.
-/
theorem multiplicative_gain_nat_atom_factor (d : MStarDataDiv a) (β κ : ℝ)
    (Y : ℕ) (s : Fin (frameworkModulus (multiplicativeD d Y))) (w e : ℕ) :
    Real.exp (-(multiplicativePivotData d β κ).score Y
      ((multiplicativePivotRecordCode d Y).decode e)) =
      (2 : ℝ) ^ (-multiplicativeGainNat d β κ Y s w e) :=
  exp_neg_score_eq_two_rpow _

end LambertDigits.Normality.Divergence.Pisot

#check LambertDigits.Normality.Divergence.Pisot.multiplicative_angle_pos
#print axioms LambertDigits.Normality.Divergence.Pisot.multiplicative_angle_pos

#check LambertDigits.Normality.Divergence.Pisot.multiplicative_angle_log
#print axioms LambertDigits.Normality.Divergence.Pisot.multiplicative_angle_log

#check LambertDigits.Normality.Divergence.Pisot.multiplicative_pivot_data_parameter
#print axioms LambertDigits.Normality.Divergence.Pisot.multiplicative_pivot_data_parameter

#check LambertDigits.Normality.Divergence.Pisot.multiplicative_pivot_data_mean
#print axioms LambertDigits.Normality.Divergence.Pisot.multiplicative_pivot_data_mean

#check LambertDigits.Normality.Divergence.Pisot.eventually_multiplicative_theta
#print axioms LambertDigits.Normality.Divergence.Pisot.eventually_multiplicative_theta

#check LambertDigits.Normality.Divergence.Pisot.eventually_multiplicative_gain_nat_nonneg
#print axioms LambertDigits.Normality.Divergence.Pisot.eventually_multiplicative_gain_nat_nonneg

#check LambertDigits.Normality.Divergence.Pisot.multiplicative_gain_nat_at_source
#print axioms LambertDigits.Normality.Divergence.Pisot.multiplicative_gain_nat_at_source

#check LambertDigits.Normality.Divergence.Pisot.multiplicative_gain_nat_atom_factor
#print axioms LambertDigits.Normality.Divergence.Pisot.multiplicative_gain_nat_atom_factor
