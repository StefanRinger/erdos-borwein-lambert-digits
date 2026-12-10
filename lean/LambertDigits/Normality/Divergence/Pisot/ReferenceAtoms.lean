import LambertDigits.Normality.Divergence.Pisot.PivotRecord
import LambertDigits.Normality.Divergence.Pisot.TorusAtoms

/-! # Complete reference atoms for the actual multiplicative torus rows -/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence.Exponential
open scoped Classical Topology

namespace LambertDigits.Normality.Divergence.Pisot

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {a : ℕ} (d : MStarDataDiv a)
variable {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
variable {v : Fin q → ℝ} {J : ℕ} {hJ : 0 < J}

/-- Paper: thm:J (Theorem 7.1), Appendix: genuine full signed reference atoms for the retained arithmetic cards.
-/
theorem eventually_multiplicative_reference_cube_atom
    (G : CubeExchangeGeometry A β v J hJ) {κ c₀ : ℝ}
    (hβ : 1 < β) (hk : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |multiplicativeAngle a β - (p : ℝ) / q|) :
    let C := multiplicativePivotData d β κ
    let angle := multiplicativeAngle a β
    ∀ᶠ Y in atTop, ∀ s : ℕ, ∀ w : C.Remainder Y s,
      ∀ hH : 0 < poissonCellHeight (C.mean Y), ∀ θpart : Fin q → ℝ,
      ∀ outerPoint : ExcludedExponents
        (cellSiteMask (C.ActualCellSites Y s w angle (ActiveParameters.vbar d Y)
          (ActiveParameters.L0 d Y))
          (fun t => multiplicativeForwardEmbedding d Y
            (C.actualCellLocation Y s w angle (ActiveParameters.vbar d Y)
              (ActiveParameters.L0 d Y) t))) → C.Dilation Y → Fin q → ℝ,
      ∀ word : C.Dilation Y → Fin (C.L Y) → Fin q → Fin J,
      ∀ record : C.PivotRecord Y,
      weightedEventMass (multiplicativeReference d Y).mass
        {x | actualFullCubeWords (A := A) (β := β) (v := v) (hJ := hJ) C
            Y s w angle (ActiveParameters.vbar d Y) (ActiveParameters.L0 d Y) hH
            (multiplicativeForwardEmbedding d Y) θpart outerPoint x = word ∧
          multiplicativeSelectionRecord d β κ Y s w x = record} ≤
        weightedEventMass (multiplicativeReference d Y).mass
          {x | multiplicativeSelectionRecord d β κ Y s w x = record} *
            (2 : ℝ) ^ (-(C.score Y record / Real.log 2)) := by
  dsimp only
  let C := multiplicativePivotData d β κ
  let angle := multiplicativeAngle a β
  have hangle : 0 < angle := multiplicative_angle_pos d hβ
  have hlog : Real.log a * angle = Real.log β := multiplicative_angle_log d β
  have ha : 1 < (a : ℝ) := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have hparam := multiplicative_pivot_data_parameter d β κ
  have hchain := actualCubeAtomChain_of_paperParameters C G hparam
    (by linarith : 0 < β) hangle hlog
    κ c₀ (paperReserveConstant angle) hk hc₀ (paperReserveConstant_pos hangle) htype
    (fun _ => rfl)
  filter_upwards [hchain, (multiplicative_model_mass_tendsto d).eventually_ge_atTop 36,
    (ActiveParameters.ell_tendsto d).eventually_ge_atTop 1,
    eventually_multiplicative_theta d hβ (by linarith : 0 < κ)]
    with Y hK hμ hL hθ s w hH θpart outerPoint word record
  have hμ' : 36 ≤ C.mean Y := by rw [multiplicative_pivot_data_mean]; exact hμ
  have hL' : 1 ≤ C.L Y := hL
  have h := actual_full_cube_atom_of_chains C G Y s w angle hangle
    (ActiveParameters.vbar d Y) (ActiveParameters.L0 d Y) (ActiveParameters.atomK d κ Y)
    (ActiveParameters.reserveThreshold d angle Y) (multiplicativeForwardEmbedding d Y)
    κ c₀ ha (by linarith : 0 < β) hk hc₀ htype hlog hμ' hH hL' hθ.1
    (hK s w (ActiveParameters.vbar d Y)) θpart outerPoint word record
  rw [exp_neg_score_eq_two_rpow] at h
  have hmass : poissonProductWeight
      (fun _ : ↥(multiplicativeShifts d Y) => C.mean Y) =
      (multiplicativeReference d Y).mass := by
    change poissonProductWeight (fun _ : ↥(multiplicativeShifts d Y) => C.mean Y) =
      poissonProductWeight (fun _ : ↥(multiplicativeShifts d Y) => multiplicativeModelMass d Y)
    simp only [C, multiplicative_pivot_data_mean]
  let joint : Set (multiplicativeField d Y) :=
    {x | actualFullCubeWords (A := A) (β := β) (v := v) (hJ := hJ) C
        Y s w angle (ActiveParameters.vbar d Y) (ActiveParameters.L0 d Y) hH
        (multiplicativeForwardEmbedding d Y) θpart outerPoint x = word ∧
      multiplicativeSelectionRecord d β κ Y s w x = record}
  let fiber : Set (multiplicativeField d Y) :=
    {x | multiplicativeSelectionRecord d β κ Y s w x = record}
  change weightedEventMass (multiplicativeReference d Y).mass joint ≤
    weightedEventMass (multiplicativeReference d Y).mass fiber *
      (2 : ℝ) ^ (-(C.score Y record / Real.log 2))
  calc
    _ = weightedEventMass (poissonProductWeight
        (fun _ : ↥(multiplicativeShifts d Y) => C.mean Y)) joint :=
      congrArg (fun p => weightedEventMass p joint) hmass.symm
    _ ≤ weightedEventMass (poissonProductWeight
        (fun _ : ↥(multiplicativeShifts d Y) => C.mean Y)) fiber *
          (2 : ℝ) ^ (-(C.score Y record / Real.log 2)) := h
    _ = _ := congrArg (fun p => weightedEventMass p fiber *
      (2 : ℝ) ^ (-(C.score Y record / Real.log 2))) hmass

end LambertDigits.Normality.Divergence.Pisot

#check LambertDigits.Normality.Divergence.Pisot.eventually_multiplicative_reference_cube_atom
#print axioms LambertDigits.Normality.Divergence.Pisot.eventually_multiplicative_reference_cube_atom
