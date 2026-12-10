import LambertDigits.MultiValue.Model.Pisot.RemainderSource
import LambertDigits.MultiValue.Model.Exponential.OverallMean
import LambertDigits.Pisot.Transfer.ExchangeTorusGain

/-! # The exact finite pivot record and binary gain of the full signed source

theta and the actual selection family are explicit,
so the finite framework is independent of the later adaptive parameters.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Resonance.Geometry.Converse LambertDigits.Pisot.Transfer
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.MultiValue.Model.Exponential
open scoped Classical Topology
namespace LambertDigits.MultiValue.Model.Pisot
set_option backward.isDefEq.respectTransparency false
variable {rank : ℕ} {a : Fin rank → ℕ}

def multiplicativePivotData (d : MultiValueData a) (theta : ℕ → ℝ) : ModelData d :=
  multiplicativeArithmeticData d theta (fun _ _ _ _ _ => 0)

def multiplicativeForwardEmbedding (d : MultiValueData a) (Y : ℕ) :
    multiplicativeForwardOffset d Y ↪ ↥(multiplicativeShifts d Y) :=
  ⟨multiplicativeForwardIndex d Y, multiplicative_forward_index_injective d Y⟩

def multiplicativePivotRecordCode (d : MultiValueData a) (Y : ℕ) :
    SourcesCode (multiplicativePivotRecord d Y) := natSourcesCode _

def multiplicativeSelectionRecord (d : MultiValueData a) (theta : ℕ → ℝ) (P : ℕ → SelectionParameters rank) (Y s : ℕ)
    (w : multiplicativeRemainderCode d Y s) (z : multiplicativeField d Y) :
    multiplicativePivotRecord d Y :=
  (multiplicativePivotData d theta).actualPivotCounts Y s w
    (P Y)
    (multiplicativeForwardProjection d Y z)

def multiplicativeEtaNat (d : MultiValueData a) (theta : ℕ → ℝ) (P : ℕ → SelectionParameters rank) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d Y))) (w z : ℕ) : ℕ :=
  (multiplicativePivotRecordCode d Y).code
    (multiplicativeSelectionRecord d theta P Y s.val
      (multiplicativeRemainderNatDecoder d Y s.val w)
      ((multiplicativeFieldCode d Y).decode z))

def multiplicativeGainNat (d : MultiValueData a) (theta : ℕ → ℝ) (Y : ℕ)
    (_s : Fin (frameworkModulus (multiplicativeD d Y))) (_w e : ℕ) : ℝ :=
  (multiplicativePivotData d theta).score Y
    ((multiplicativePivotRecordCode d Y).decode e) / Real.log 2

/-- the forward carrier uses the actual common scales.
-/
theorem multiplicative_pivot_data_parameter (d : MultiValueData a) (theta : ℕ → ℝ) :
    (multiplicativePivotData d theta).PaperParameters 2 :=
  multiplicative_arithmetic_data_parameter d _ _

/-- every class has its actual signed-source mean.
-/
theorem multiplicative_pivot_data_mean (d : MultiValueData a) (theta : ℕ → ℝ)
    (Y : ℕ) (b : Fin rank) :
    (multiplicativePivotData d theta).mean Y b = multiplicativeModelMass d Y b :=
  multiplicative_arithmetic_data_mean d _ _ Y b

/-- positive atom factors below one give nonnegative binary gains.
-/
theorem eventually_multiplicative_gain_nat_nonneg (d : MultiValueData a) (theta : ℕ → ℝ)
    (htheta : ∀ᶠ Y in atTop, 0 < theta Y ∧ theta Y < 1) :
    ∀ᶠ Y in atTop, ∀ s w e, 0 ≤ multiplicativeGainNat d theta Y s w e := by
  filter_upwards [htheta] with Y hθ s w e
  have hlogθ : 0 ≤ Real.log (1 / theta Y) :=
    Real.log_nonneg ((le_div_iff₀ hθ.1).mpr (by linarith [hθ.2]))
  unfold multiplicativeGainNat ModelData.score
  apply div_nonneg _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  exact mul_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) hlogθ

/-- the coded gain reads the exact selected full-vector record.
-/
theorem multiplicative_gain_nat_at_source (d : MultiValueData a) (theta : ℕ → ℝ)
    (P : ℕ → SelectionParameters rank) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d Y))) (omega : ℕ) :
    multiplicativeGainNat d theta Y s (multiplicativeWNat d Y s omega)
      (multiplicativeEtaNat d theta P Y s (multiplicativeWNat d Y s omega)
        (multiplicativeZStarNat d Y s omega)) =
      (multiplicativePivotData d theta).score Y
        (multiplicativeSelectionRecord d theta P Y s.val
          ((multiplicativeProtocol d Y s.val).encode (multiplicativeSourceNat d Y s omega))
          ((multiplicativeSourcesCode d Y).decode omega).2) / Real.log 2 := by
  simp only [multiplicativeGainNat, multiplicativeEtaNat, multiplicativeZStarNat,
    LambertDigits.Examples.Poisson.sources_code_decode_code, multiplicative_w_nat_decode]

/-- the local atom factor is in the exact binary framework units.
-/
theorem multiplicative_gain_nat_atom_factor (d : MultiValueData a) (theta : ℕ → ℝ)
    (Y : ℕ) (s : Fin (frameworkModulus (multiplicativeD d Y))) (w e : ℕ) :
    Real.exp (-(multiplicativePivotData d theta).score Y
      ((multiplicativePivotRecordCode d Y).decode e)) =
      (2 : ℝ) ^ (-multiplicativeGainNat d theta Y s w e) :=
  LambertDigits.Pisot.Transfer.exp_neg_score_eq_two_rpow _

#print axioms multiplicative_gain_nat_at_source
#print axioms multiplicative_gain_nat_atom_factor
end LambertDigits.MultiValue.Model.Pisot
