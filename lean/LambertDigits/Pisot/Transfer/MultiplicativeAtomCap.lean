import LambertDigits.Pisot.Transfer.MultiplicativeReferenceAtoms
import LambertDigits.Pisot.Transfer.MultiplicativeNames
import LambertDigits.Pisot.Transfer.ActiveAtomCap

/-!
# The actual multiplicative atom cap of the entropy frame

The stable external point is read from the proved signed exclusion.
The current joint Poisson source, the actual model name, and the finite
pivot record are encoded losslessly in the natural frame.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology BigOperators

namespace LambertDigits.Pisot.Transfer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {a q : ℕ} (d : MStarData a)
variable {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} {v : Fin q → ℝ}
variable {J : ℕ} {hJ : 0 < J}

/-- The full-fiber observable is the actual bilaterally truncated model
name, including the contracting coordinates of every row. -/
theorem multiplicative_cube_name_eq_actual_full
    (eta c κ : ℝ) (kernel : ℕ → Fin q → ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD Y))) (w : ℕ)
    (hH : 0 < poissonCellHeight ((multiplicativePivotData d eta c β κ).mean Y))
    (θ : CubeTheta q J) (x : multiplicativeField eta c Y) :
    let C := multiplicativePivotData d eta c β κ
    let wr := multiplicativeRemainderNatDecoder d eta c Y s.val w
    let outer := multiplicativeExteriorPoint d eta c (multiplicativeTheta d β κ)
      (fun _ _ _ _ _ => 0) Y s.val wr (multiplicativeAngle a β)
      (ExponentialParameters.vbar d Y) (ExponentialParameters.L0 Y) kernel
    multiplicativeModelName d eta c A β v kernel J hJ Y θ s w
      ((multiplicativeFieldCode eta c Y).code x) =
      (fun r => cubeWordCode (actualFullCubeWords (A := A) (β := β) (v := v) (hJ := hJ) C
        Y s.val wr (multiplicativeAngle a β) (ExponentialParameters.vbar d Y)
        (ExponentialParameters.L0 Y) hH (multiplicativeForwardEmbedding eta c Y)
        θ.val outer x r)) := by
  dsimp only
  funext r k
  simp only [multiplicativeModelName, multiplicativeModelPoint,
    LambertDigits.Examples.Poisson.sources_code_decode_code] <;> rfl

theorem eventually_multiplicative_reference_nat_atom
    (G : CubeExchangeGeometry A β v J hJ) {eta c κ c₀ : ℝ}
    (heta : 0 < eta) (hc : 0 < c) (hβ : 1 < β) (hk : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |multiplicativeAngle a β - (p : ℝ) / q|)
    (kernel : ℕ → Fin q → ℝ) :
    ∀ᶠ Y in atTop, ∀ θ : CubeTheta q J,
      ∀ s : Fin (frameworkModulus (multiplicativeD Y)), ∀ w : ℕ,
      ∀ x : multiplicativeDilation Y → Fin (multiplicativeEll Y) → ℕ, ∀ e : ℕ,
      (∑' z : multiplicativeField eta c Y,
        if multiplicativeModelName d eta c A β v kernel J hJ Y θ s w
            ((multiplicativeFieldCode eta c Y).code z) = x ∧
          multiplicativeEtaNat d eta c β κ Y s w ((multiplicativeFieldCode eta c Y).code z) = e
        then (multiplicativeReference d eta c Y).mass z else 0) ≤
      (∑' z : multiplicativeField eta c Y,
        if multiplicativeEtaNat d eta c β κ Y s w ((multiplicativeFieldCode eta c Y).code z) = e
        then (multiplicativeReference d eta c Y).mass z else 0) *
          (2 : ℝ) ^ (-multiplicativeGainNat d eta c β κ Y s w e) := by
  filter_upwards [eventually_multiplicative_reference_cube_atom d G heta hc hβ hk hc₀ htype,
    (ExponentialParameters.cellH_tendsto d).eventually_ge_atTop 1]
    with Y hY hcell θ s w x e
  let C := multiplicativePivotData d eta c β κ
  let wr := multiplicativeRemainderNatDecoder d eta c Y s.val w
  let angle := multiplicativeAngle a β
  have hH : 0 < poissonCellHeight (C.mean Y) := by
    rw [C.mean_eq_paper (multiplicative_pivot_data_parameter d eta c β κ)]
    exact lt_of_lt_of_le (by decide : 0 < 1) hcell
  let outer := multiplicativeExteriorPoint d eta c (multiplicativeTheta d β κ)
    (fun _ _ _ _ _ => 0) Y s.val wr angle (ExponentialParameters.vbar d Y)
    (ExponentialParameters.L0 Y) kernel
  let X := actualFullCubeWords (A := A) (β := β) (v := v) (hJ := hJ) C
    Y s.val wr angle (ExponentialParameters.vbar d Y) (ExponentialParameters.L0 Y) hH
    (multiplicativeForwardEmbedding eta c Y) θ.val outer
  let code : (C.Dilation Y → Fin (C.L Y) → Fin q → Fin J) →
      (C.Dilation Y → Fin (C.L Y) → ℕ) := fun word => fun r => cubeWordCode (word r)
  have hcode : Function.Injective code := by
    intro b b' he
    funext r
    apply cubeWordCode_injective
    exact congrFun he r
  have hword := atom_bound_observation_code (multiplicativeReference d eta c Y).mass
    (multiplicativeReference d eta c Y).nonneg X
    (multiplicativeSelectionRecord d eta c β κ Y s.val wr)
    (fun e => C.score Y e / Real.log 2) code hcode (by
      intro word record
      have hh := hY s.val wr hH θ.val outer word record
      change weightedEventMass (multiplicativeReference d eta c Y).mass
          {z | X z = word ∧ multiplicativeSelectionRecord d eta c β κ Y s.val wr z = record} ≤
        weightedEventMass (multiplicativeReference d eta c Y).mass
          {z | multiplicativeSelectionRecord d eta c β κ Y s.val wr z = record} *
            (2 : ℝ) ^ (-(C.score Y record / Real.log 2)) at hh
      dsimp only [weightedEventMass, Set.indicator, Set.mem_setOf_eq] at hh
      convert hh using 1 <;> congr <;> funext z <;> split_ifs <;>
        first | rfl | (exfalso; apply_assumption; assumption))
  have hrecord := LambertDigits.Examples.Poisson.Poisson.atom_bound_recordcode
    (multiplicativeReference d eta c Y).mass (fun z => code (X z))
    (multiplicativeSelectionRecord d eta c β κ Y s.val wr)
    (multiplicativePivotRecordCode eta c Y).code (multiplicativePivotRecordCode eta c Y).decode
    (LambertDigits.Examples.Poisson.sources_code_decode_code (multiplicativePivotRecordCode eta c Y))
    (fun e => C.score Y e / Real.log 2) hword
  have hname (z : multiplicativeField eta c Y) :
      multiplicativeModelName d eta c A β v kernel J hJ Y θ s w
        ((multiplicativeFieldCode eta c Y).code z) = code (X z) :=
    multiplicative_cube_name_eq_actual_full d eta c κ kernel Y s w hH θ z
  have hetaCode (z : multiplicativeField eta c Y) :
      multiplicativeEtaNat d eta c β κ Y s w ((multiplicativeFieldCode eta c Y).code z) =
        (multiplicativePivotRecordCode eta c Y).code
          (multiplicativeSelectionRecord d eta c β κ Y s.val wr z) := by
    simp only [wr, multiplicativeEtaNat, LambertDigits.Examples.Poisson.sources_code_decode_code]
  specialize hrecord x e
  simp_rw [hname, hetaCode]
  dsimp only [multiplicativeGainNat]
  convert hrecord using 1 <;> congr <;> funext z <;> split_ifs <;> rfl

/-- The exact unconditioned natural source atom required by the entropy frame. -/
theorem eventually_multiplicative_atom_bound
    (G : CubeExchangeGeometry A β v J hJ) {eta c κ c₀ : ℝ}
    (heta : 0 < eta) (hc : 0 < c) (hβ : 1 < β) (hk : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |multiplicativeAngle a β - (p : ℝ) / q|)
    (kernel : ℕ → Fin q → ℝ) :
    ∀ᶠ Y in atTop, ∀ θ : CubeTheta q J,
      ∀ s : Fin (frameworkModulus (multiplicativeD Y)), ∀ w : ℕ,
      ∀ x : multiplicativeDilation Y → Fin (multiplicativeEll Y) → ℕ, ∀ e : ℕ,
      (∑' ω, if multiplicativeModelName d eta c A β v kernel J hJ Y θ s w
          (multiplicativeZStarNat eta c Y s ω) = x ∧
        multiplicativeEtaNat d eta c β κ Y s w (multiplicativeZStarNat eta c Y s ω) = e
        then multiplicativeMassNat d eta c Y s ω else 0) ≤
      (∑' ω, if multiplicativeEtaNat d eta c β κ Y s w
          (multiplicativeZStarNat eta c Y s ω) = e
        then multiplicativeMassNat d eta c Y s ω else 0) *
          (2 : ℝ) ^ (-multiplicativeGainNat d eta c β κ Y s w e) := by
  filter_upwards [eventually_multiplicative_reference_nat_atom d G heta hc hβ hk hc₀ htype kernel,
    eventually_multiplicative_model d heta hc] with Y hY hK θ s w
  have hZ : weightedPushforward (multiplicativeMassNat d eta c Y s)
      (fun ω => ((multiplicativeSourcesCode eta c Y).decode ω).2) =
      (multiplicativeReference d eta c Y).mass := by
    rw [← image_mass_eq_weighted_pushforward]
    exact multiplicative_source_nat_model_marginal d eta c Y s (hK s)
  have hcap := LambertDigits.Examples.Poisson.Poisson.atom_bound_source_law
    (multiplicativeMassNat d eta c Y s) (multiplicative_mass_nat_has_sum d eta c Y s).summable
    (fun ω => ((multiplicativeSourcesCode eta c Y).decode ω).2)
    (multiplicativeReference d eta c Y).mass hZ
    (fun z => multiplicativeModelName d eta c A β v kernel J hJ Y θ s w
      ((multiplicativeFieldCode eta c Y).code z))
    (fun z => multiplicativeEtaNat d eta c β κ Y s w ((multiplicativeFieldCode eta c Y).code z))
    (multiplicativeGainNat d eta c β κ Y s w) (by
      intro word record
      convert hY θ s w word record using 1 <;> congr <;> funext z <;> split_ifs <;> rfl)
  intro x e
  specialize hcap x e
  dsimp only [multiplicativeZStarNat, multiplicativeGainNat]
  dsimp only [multiplicativeGainNat] at hcap
  convert hcap using 1 <;> congr <;> funext ω <;> split_ifs <;> rfl

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.multiplicative_cube_name_eq_actual_full
#print axioms LambertDigits.Pisot.Transfer.eventually_multiplicative_reference_nat_atom

#print axioms LambertDigits.Pisot.Transfer.eventually_multiplicative_atom_bound
