import LambertDigits.Pisot.Transfer.ExchangeTorusGain
import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticRemainderSource

/-! # The actual finite pivot record and its binary entropy gain -/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology

namespace LambertDigits.Pisot.Transfer

set_option backward.isDefEq.respectTransparency false

variable {a : ℕ}

def multiplicativeAngle (a : ℕ) (β : ℝ) : ℝ := Real.log β / Real.log a

def multiplicativeTheta (d : MStarData a) (β κ : ℝ) (Y : ℕ) : ℝ :=
  ExponentialParameters.atomTheta d κ
    (paperAtomConstant (multiplicativeAngle a β) κ
      (paperReserveConstant (multiplicativeAngle a β))) Y

def multiplicativePivotData (d : MStarData a) (eta c β κ : ℝ) : ExponentialData d :=
  multiplicativeArithmeticData d eta c (multiplicativeTheta d β κ)
    (fun _ _ _ _ _ => 0)

def multiplicativeForwardEmbedding (eta c : ℝ) (Y : ℕ) :
    multiplicativeForwardOffset eta c Y ↪ ↥(multiplicativeShifts eta c Y) :=
  ⟨multiplicativeForwardIndex eta c Y, multiplicative_forward_index_injective eta c Y⟩

def multiplicativePivotRecordCode (eta c : ℝ) (Y : ℕ) :
    SourcesCode (multiplicativePivotRecord eta c Y) := natSourcesCode _

def multiplicativeSelectionRecord (d : MStarData a) (eta c β κ : ℝ) (Y s : ℕ)
    (w : multiplicativeRemainderCode d eta c Y s) (z : multiplicativeField eta c Y) :
    multiplicativePivotRecord eta c Y :=
  (multiplicativePivotData d eta c β κ).actualPivotCounts Y s w
    (multiplicativeAngle a β) (ExponentialParameters.vbar d Y)
    (ExponentialParameters.L0 Y) (ExponentialParameters.atomK d κ Y)
    (ExponentialParameters.reserveThreshold d (multiplicativeAngle a β) Y)
    (multiplicativeForwardProjection eta c Y z)

def multiplicativeEtaNat (d : MStarData a) (eta c β κ : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD Y))) (w z : ℕ) : ℕ :=
  (multiplicativePivotRecordCode eta c Y).code
    (multiplicativeSelectionRecord d eta c β κ Y s.val
      (multiplicativeRemainderNatDecoder d eta c Y s.val w)
      ((multiplicativeFieldCode eta c Y).decode z))

def multiplicativeGainNat (d : MStarData a) (eta c β κ : ℝ) (Y : ℕ)
    (_s : Fin (frameworkModulus (multiplicativeD Y))) (_w e : ℕ) : ℝ :=
  (multiplicativePivotData d eta c β κ).score Y
    ((multiplicativePivotRecordCode eta c Y).decode e) / Real.log 2

theorem multiplicative_angle_pos (d : MStarData a) {β : ℝ} (hβ : 1 < β) :
    0 < multiplicativeAngle a β := by
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  exact div_pos (Real.log_pos hβ) (Real.log_pos ha)

theorem multiplicative_angle_log (d : MStarData a) (β : ℝ) :
    Real.log a * multiplicativeAngle a β = Real.log β := by
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  unfold multiplicativeAngle
  field_simp [(Real.log_pos ha).ne']

theorem multiplicative_pivot_data_parameter (d : MStarData a) (eta c β κ : ℝ) :
    (multiplicativePivotData d eta c β κ).PaperParameter (multiplicativeReferenceExponent eta c) 2 :=
  multiplicative_arithmetic_data_parameter d eta c _ _

theorem multiplicative_pivot_data_mean (d : MStarData a) (eta c β κ : ℝ) (Y : ℕ) :
    (multiplicativePivotData d eta c β κ).mean Y = multiplicativeModelMass d Y :=
  multiplicative_arithmetic_data_mean d eta c _ _ Y

theorem eventually_multiplicative_theta (d : MStarData a) {β κ : ℝ}
    (hβ : 1 < β) (hκ : 0 < κ) :
    ∀ᶠ Y in atTop, 0 < multiplicativeTheta d β κ Y ∧ multiplicativeTheta d β κ Y < 1 :=
  ExponentialParameters.atomTheta_between_zero_one_eventually d hκ
    (paperAtomConstant_pos (multiplicative_angle_pos d hβ)
      (paperReserveConstant_pos (multiplicative_angle_pos d hβ)))

theorem eventually_multiplicative_gain_nat_nonneg (d : MStarData a)
    (eta c : ℝ) {β κ : ℝ} (hβ : 1 < β) (hκ : 0 < κ) :
    ∀ᶠ Y in atTop, ∀ s w e, 0 ≤ multiplicativeGainNat d eta c β κ Y s w e := by
  filter_upwards [eventually_multiplicative_theta d hβ hκ] with Y hθ s w e
  have hlogθ : 0 ≤ Real.log (1 / multiplicativeTheta d β κ Y) :=
    Real.log_nonneg ((le_div_iff₀ hθ.1).mpr (by linarith [hθ.2]))
  unfold multiplicativeGainNat ExponentialData.score
  apply div_nonneg _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  exact mul_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) hlogθ

theorem multiplicative_gain_nat_at_source (d : MStarData a) (eta c β κ : ℝ)
    (Y : ℕ) (s : Fin (frameworkModulus (multiplicativeD Y))) (ω : ℕ) :
    multiplicativeGainNat d eta c β κ Y s (multiplicativeWNat d eta c Y s ω)
      (multiplicativeEtaNat d eta c β κ Y s (multiplicativeWNat d eta c Y s ω)
        (multiplicativeZStarNat eta c Y s ω)) =
      (multiplicativePivotData d eta c β κ).score Y
        (multiplicativeSelectionRecord d eta c β κ Y s.val
          ((multiplicativeProtocol d eta c Y s.val).encode
            (multiplicativeSourceNat eta c Y s ω))
          ((multiplicativeSourcesCode eta c Y).decode ω).2) / Real.log 2 := by
  simp only [multiplicativeGainNat, multiplicativeEtaNat, multiplicativeZStarNat,
    LambertDigits.Examples.Poisson.sources_code_decode_code, multiplicative_w_nat_decode]

/-- The numerical atom cap is exactly in the units used by the entropy frame. -/
theorem multiplicative_gain_nat_atom_factor (d : MStarData a) (eta c β κ : ℝ)
    (Y : ℕ) (s : Fin (frameworkModulus (multiplicativeD Y))) (w e : ℕ) :
    Real.exp (-(multiplicativePivotData d eta c β κ).score Y
      ((multiplicativePivotRecordCode eta c Y).decode e)) =
      (2 : ℝ) ^ (-multiplicativeGainNat d eta c β κ Y s w e) :=
  exp_neg_score_eq_two_rpow _

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.multiplicative_gain_nat_at_source
#print axioms LambertDigits.Pisot.Transfer.multiplicative_gain_nat_atom_factor
