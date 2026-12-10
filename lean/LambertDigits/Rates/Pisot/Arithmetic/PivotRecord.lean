import LambertDigits.Normality.Divergence.Pisot.PivotRecord
import LambertDigits.Rates.Pisot.Arithmetic.RemainderSource
import LambertDigits.Rates.GainQuantitative

/-! # The actual finite pivot record and its binary entropy gain -/

noncomputable section
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Pisot LambertDigits.Rates.Arithmetic
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Normality.Divergence.Exponential
open scoped Classical Topology

namespace LambertDigits.Rates.Pisot.Arithmetic

set_option backward.isDefEq.respectTransparency false

variable {a : ℕ}

def multiplicativeTheta (d : MStarDataDiv a) (padding bottom : ℝ) (β κ : ℝ) (Y : ℕ) : ℝ :=
  LambertDigits.Rates.Arithmetic.atomTheta d κ
    (paperAtomConstant (multiplicativeAngle a β) κ
      (paperReserveConstant (multiplicativeAngle a β))) Y

def multiplicativePivotData (d : MStarDataDiv a) (padding bottom : ℝ) (β κ : ℝ) : ModelData d :=
  multiplicativeArithmeticData d padding (multiplicativeTheta d padding bottom β κ)
    (fun _ _ _ _ _ => 0)

def multiplicativeForwardEmbedding (d : MStarDataDiv a) (padding bottom : ℝ) (Y : ℕ) :
    multiplicativeForwardOffset d padding Y ↪ ↥(multiplicativeShifts d padding Y) :=
  ⟨multiplicativeForwardIndex d padding Y, multiplicative_forward_index_injective d padding Y⟩

def multiplicativePivotRecordCode (d : MStarDataDiv a) (padding bottom : ℝ) (Y : ℕ) :
    SourcesCode (multiplicativePivotRecord d padding Y) := natSourcesCode _

def multiplicativeSelectionRecord (d : MStarDataDiv a) (padding bottom : ℝ) (β κ : ℝ) (Y s : ℕ)
    (w : multiplicativeRemainderCode d padding Y s) (z : multiplicativeField d padding Y) :
    multiplicativePivotRecord d padding Y :=
  (multiplicativePivotData d padding bottom β κ).actualPivotCounts Y s w
    (multiplicativeAngle a β) (LambertDigits.Rates.Arithmetic.vbar d Y)
    (LambertDigits.Rates.Arithmetic.L0 d bottom Y) (LambertDigits.Rates.Arithmetic.atomK d bottom κ Y)
    (LambertDigits.Rates.Arithmetic.reserveThreshold d (multiplicativeAngle a β) Y)
    (multiplicativeForwardProjection d padding Y z)

def multiplicativeEtaNat (d : MStarDataDiv a) (padding bottom : ℝ) (β κ : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d padding Y))) (w z : ℕ) : ℕ :=
  (multiplicativePivotRecordCode d padding bottom Y).code
    (multiplicativeSelectionRecord d padding bottom β κ Y s.val
      (multiplicativeRemainderNatDecoder d padding Y s.val w)
      ((multiplicativeFieldCode d padding Y).decode z))

def multiplicativeGainNat (d : MStarDataDiv a) (padding bottom : ℝ) (β κ : ℝ) (Y : ℕ)
    (_s : Fin (frameworkModulus (multiplicativeD d padding Y))) (_w e : ℕ) : ℝ :=
  (multiplicativePivotData d padding bottom β κ).score Y
    ((multiplicativePivotRecordCode d padding bottom Y).decode e) / Real.log 2

/-- Exact natural coding of the retained pivot record and binary gain. -/
theorem multiplicative_pivot_data_parameter (d : MStarDataDiv a) (padding bottom : ℝ) (β κ : ℝ) :
    HasOptimizedSignedParameters (multiplicativePivotData d padding bottom β κ) padding :=
  multiplicative_arithmetic_data_parameter d padding _ _

/-- Exact natural coding of the retained pivot record and binary gain. -/
theorem multiplicative_pivot_data_mean (d : MStarDataDiv a) (padding bottom : ℝ) (β κ : ℝ) (Y : ℕ) :
    (multiplicativePivotData d padding bottom β κ).mean Y = multiplicativeModelMass d padding Y :=
  multiplicative_arithmetic_data_mean d padding _ _ Y

/-- Exact natural coding of the retained pivot record and binary gain. -/
theorem eventually_multiplicative_theta (d : MStarDataDiv a) (padding bottom : ℝ) {β κ : ℝ}
    (hβ : 1 < β) (hκ : 0 < κ) :
    ∀ᶠ Y in atTop, 0 < multiplicativeTheta d padding bottom β κ Y ∧ multiplicativeTheta d padding bottom β κ Y < 1 :=
  LambertDigits.Rates.Arithmetic.atomTheta_between_zero_one_eventually d (K := 0) (by norm_num) hκ
    (paperAtomConstant_pos (multiplicative_angle_pos d hβ)
      (paperReserveConstant_pos (multiplicative_angle_pos d hβ)))

/-- Exact natural coding of the retained pivot record and binary gain. -/
theorem eventually_multiplicative_gain_nat_nonneg (d : MStarDataDiv a) (padding bottom : ℝ)
    {β κ : ℝ} (hβ : 1 < β) (hκ : 0 < κ) :
    ∀ᶠ Y in atTop, ∀ s w e, 0 ≤ multiplicativeGainNat d padding bottom β κ Y s w e := by
  filter_upwards [eventually_multiplicative_theta d padding bottom hβ hκ] with Y hθ s w e
  have hlogθ : 0 ≤ Real.log (1 / multiplicativeTheta d padding bottom β κ Y) :=
    Real.log_nonneg ((le_div_iff₀ hθ.1).mpr (by linarith [hθ.2]))
  unfold multiplicativeGainNat ModelData.score
  apply div_nonneg _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  exact mul_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) hlogθ

/-- Exact natural coding of the retained pivot record and binary gain. -/
theorem multiplicative_gain_nat_at_source (d : MStarDataDiv a) (padding bottom : ℝ) (β κ : ℝ)
    (Y : ℕ) (s : Fin (frameworkModulus (multiplicativeD d padding Y))) (ω : ℕ) :
    multiplicativeGainNat d padding bottom β κ Y s (multiplicativeWNat d padding Y s ω)
      (multiplicativeEtaNat d padding bottom β κ Y s (multiplicativeWNat d padding Y s ω)
        (multiplicativeZStarNat d padding Y s ω)) =
      (multiplicativePivotData d padding bottom β κ).score Y
        (multiplicativeSelectionRecord d padding bottom β κ Y s.val
          ((multiplicativeProtocol d padding Y s.val).encode
            (multiplicativeSourceNat d padding Y s ω))
          ((multiplicativeSourcesCode d padding Y).decode ω).2) / Real.log 2 := by
  simp only [multiplicativeGainNat, multiplicativeEtaNat, multiplicativeZStarNat,
    LambertDigits.Examples.Poisson.sources_code_decode_code, multiplicative_w_nat_decode]

/-- Exact natural coding of the retained pivot record and binary gain. -/
theorem multiplicative_gain_nat_atom_factor (d : MStarDataDiv a) (padding bottom : ℝ) (β κ : ℝ)
    (Y : ℕ) (s : Fin (frameworkModulus (multiplicativeD d padding Y))) (w e : ℕ) :
    Real.exp (-(multiplicativePivotData d padding bottom β κ).score Y
      ((multiplicativePivotRecordCode d padding bottom Y).decode e)) =
      (2 : ℝ) ^ (-multiplicativeGainNat d padding bottom β κ Y s w e) :=
  exp_neg_score_eq_two_rpow _

end LambertDigits.Rates.Pisot.Arithmetic
