import LambertDigits.Rates.Pisot.Arithmetic.ModelBounds
import LambertDigits.Rates.Pisot.Arithmetic.ReferenceAtoms
import LambertDigits.Rates.Pisot.Arithmetic.Names
import LambertDigits.Normality.Divergence.Pisot.AtomCap

/-!
# The actual multiplicative atom cap of the entropy frame

The stable external point is read from the proved signed exclusion.
The current joint Poisson source, the actual model name, and the finite
pivot record are encoded losslessly in the natural frame.
-/

noncomputable section
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Pisot LambertDigits.Rates.Arithmetic
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence.Exponential
open scoped Classical Topology BigOperators

namespace LambertDigits.Rates.Pisot.Arithmetic

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {a q : ℕ} (d : MStarDataDiv a) (padding bottom : ℝ)
variable {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} {v : Fin q → ℝ}
variable {J : ℕ} {hJ : 0 < J}

/-- Lossless natural coding of the true torus reference atom. -/
theorem multiplicative_cube_name_eq_actual_full
    (κ : ℝ) (kernel : ℕ → Fin q → ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d padding Y))) (w : ℕ)
    (hH : 0 < poissonCellHeight ((multiplicativePivotData d padding bottom β κ).mean Y))
    (θ : CubeTheta q J) (x : multiplicativeField d padding Y) :
    let C := multiplicativePivotData d padding bottom β κ
    let wr := multiplicativeRemainderNatDecoder d padding Y s.val w
    let outer := multiplicativeExteriorPoint d padding (multiplicativeTheta d padding bottom β κ)
      (fun _ _ _ _ _ => 0) Y s.val wr (multiplicativeAngle a β)
      (LambertDigits.Rates.Arithmetic.vbar d Y) (LambertDigits.Rates.Arithmetic.L0 d bottom Y) kernel
    multiplicativeModelName d padding A β v kernel J hJ Y θ s w
      ((multiplicativeFieldCode d padding Y).code x) =
      (fun r => cubeWordCode (actualFullCubeWords (A := A) (β := β) (v := v) (hJ := hJ) C
        Y s.val wr (multiplicativeAngle a β) (LambertDigits.Rates.Arithmetic.vbar d Y)
        (LambertDigits.Rates.Arithmetic.L0 d bottom Y) hH (multiplicativeForwardEmbedding d padding bottom Y)
        θ.val outer x r)) := by
  dsimp only
  funext r k
  simp only [multiplicativeModelName, multiplicativeModelPoint,
    LambertDigits.Examples.Poisson.sources_code_decode_code] <;> rfl

/-- Lossless natural coding of the true torus reference atom. -/
theorem eventually_multiplicative_reference_nat_atom
    (hpadding : 0 ≤ padding) (hbottom : 0 < bottom)
    (G : CubeExchangeGeometry A β v J hJ) {κ c₀ : ℝ}
    (hβ : 1 < β) (hk : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |multiplicativeAngle a β - (p : ℝ) / q|)
    (kernel : ℕ → Fin q → ℝ) :
    ∀ᶠ Y in atTop, ∀ θ : CubeTheta q J,
      ∀ s : Fin (frameworkModulus (multiplicativeD d padding Y)), ∀ w : ℕ,
      ∀ x : multiplicativeDilation d padding Y → Fin (multiplicativeEll d padding Y) → ℕ, ∀ e : ℕ,
      (∑' z : multiplicativeField d padding Y,
        if multiplicativeModelName d padding A β v kernel J hJ Y θ s w
            ((multiplicativeFieldCode d padding Y).code z) = x ∧
          multiplicativeEtaNat d padding bottom β κ Y s w ((multiplicativeFieldCode d padding Y).code z) = e
        then (multiplicativeReference d padding Y).mass z else 0) ≤
      (∑' z : multiplicativeField d padding Y,
        if multiplicativeEtaNat d padding bottom β κ Y s w ((multiplicativeFieldCode d padding Y).code z) = e
        then (multiplicativeReference d padding Y).mass z else 0) *
          (2 : ℝ) ^ (-multiplicativeGainNat d padding bottom β κ Y s w e) := by
  filter_upwards [eventually_multiplicative_reference_cube_atom d padding bottom hpadding hbottom G hβ hk hc₀ htype,
    (LambertDigits.Rates.Arithmetic.cellH_tendsto d).eventually_ge_atTop 1]
    with Y hY hcell θ s w x e
  let C := multiplicativePivotData d padding bottom β κ
  let wr := multiplicativeRemainderNatDecoder d padding Y s.val w
  let angle := multiplicativeAngle a β
  have hH : 0 < poissonCellHeight (C.mean Y) := by
    rw [mean_eq_optimizedSigned C (multiplicative_pivot_data_parameter d padding bottom β κ)]
    exact lt_of_lt_of_le (by decide : 0 < 1) hcell
  let outer := multiplicativeExteriorPoint d padding (multiplicativeTheta d padding bottom β κ)
    (fun _ _ _ _ _ => 0) Y s.val wr angle (LambertDigits.Rates.Arithmetic.vbar d Y)
    (LambertDigits.Rates.Arithmetic.L0 d bottom Y) kernel
  let X := actualFullCubeWords (A := A) (β := β) (v := v) (hJ := hJ) C
    Y s.val wr angle (LambertDigits.Rates.Arithmetic.vbar d Y) (LambertDigits.Rates.Arithmetic.L0 d bottom Y) hH
    (multiplicativeForwardEmbedding d padding bottom Y) θ.val outer
  let code : (C.Dilation Y → Fin (C.L Y) → Fin q → Fin J) →
      (C.Dilation Y → Fin (C.L Y) → ℕ) := fun word => fun r => cubeWordCode (word r)
  have hcode : Function.Injective code := by
    intro b b' he
    funext r
    apply cubeWordCode_injective
    exact congrFun he r
  have hword := atom_bound_observation_code (multiplicativeReference d padding Y).mass
    (multiplicativeReference d padding Y).nonneg X
    (multiplicativeSelectionRecord d padding bottom β κ Y s.val wr)
    (fun e => C.score Y e / Real.log 2) code hcode (by
      intro word record
      have hh := hY s.val wr hH θ.val outer word record
      change weightedEventMass (multiplicativeReference d padding Y).mass
          {z | X z = word ∧ multiplicativeSelectionRecord d padding bottom β κ Y s.val wr z = record} ≤
        weightedEventMass (multiplicativeReference d padding Y).mass
          {z | multiplicativeSelectionRecord d padding bottom β κ Y s.val wr z = record} *
            (2 : ℝ) ^ (-(C.score Y record / Real.log 2)) at hh
      dsimp only [weightedEventMass, Set.indicator, Set.mem_setOf_eq] at hh
      convert hh using 1 <;> congr <;> funext z <;> split_ifs <;>
        first | rfl | (exfalso; apply_assumption; assumption))
  have hrecord := LambertDigits.Examples.Poisson.Poisson.atom_bound_recordcode
    (multiplicativeReference d padding Y).mass (fun z => code (X z))
    (multiplicativeSelectionRecord d padding bottom β κ Y s.val wr)
    (multiplicativePivotRecordCode d padding bottom Y).code (multiplicativePivotRecordCode d padding bottom Y).decode
    (LambertDigits.Examples.Poisson.sources_code_decode_code (multiplicativePivotRecordCode d padding bottom Y))
    (fun e => C.score Y e / Real.log 2) hword
  have hname (z : multiplicativeField d padding Y) :
      multiplicativeModelName d padding A β v kernel J hJ Y θ s w
        ((multiplicativeFieldCode d padding Y).code z) = code (X z) :=
    multiplicative_cube_name_eq_actual_full d padding bottom κ kernel Y s w hH θ z
  have hetaCode (z : multiplicativeField d padding Y) :
      multiplicativeEtaNat d padding bottom β κ Y s w ((multiplicativeFieldCode d padding Y).code z) =
        (multiplicativePivotRecordCode d padding bottom Y).code
          (multiplicativeSelectionRecord d padding bottom β κ Y s.val wr z) := by
    simp only [wr, multiplicativeEtaNat, LambertDigits.Examples.Poisson.sources_code_decode_code]
  specialize hrecord x e
  simp_rw [hname, hetaCode]
  dsimp only [multiplicativeGainNat]
  convert hrecord using 1 <;> congr <;> funext z <;> split_ifs <;> rfl

/-- The exact atom of the actual coupled natural source. -/
theorem eventually_multiplicative_atom_bound
    (hpadding : 0 ≤ padding) (hbottom : 0 < bottom)
    (G : CubeExchangeGeometry A β v J hJ) {κ c₀ : ℝ}
    (hβ : 1 < β) (hk : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |multiplicativeAngle a β - (p : ℝ) / q|)
    (kernel : ℕ → Fin q → ℝ) :
    ∀ᶠ Y in atTop, ∀ θ : CubeTheta q J,
      ∀ s : Fin (frameworkModulus (multiplicativeD d padding Y)), ∀ w : ℕ,
      ∀ x : multiplicativeDilation d padding Y → Fin (multiplicativeEll d padding Y) → ℕ, ∀ e : ℕ,
      (∑' ω, if multiplicativeModelName d padding A β v kernel J hJ Y θ s w
          (multiplicativeZStarNat d padding Y s ω) = x ∧
        multiplicativeEtaNat d padding bottom β κ Y s w (multiplicativeZStarNat d padding Y s ω) = e
        then multiplicativeMassNat d padding Y s ω else 0) ≤
      (∑' ω, if multiplicativeEtaNat d padding bottom β κ Y s w
          (multiplicativeZStarNat d padding Y s ω) = e
        then multiplicativeMassNat d padding Y s ω else 0) *
          (2 : ℝ) ^ (-multiplicativeGainNat d padding bottom β κ Y s w e) := by
  filter_upwards [eventually_multiplicative_reference_nat_atom d padding bottom hpadding hbottom G hβ hk hc₀ htype kernel,
    eventually_multiplicative_model d padding hpadding] with Y hY hK θ s w
  have hZ : weightedPushforward (multiplicativeMassNat d padding Y s)
      (fun ω => ((multiplicativeSourcesCode d padding Y).decode ω).2) =
      (multiplicativeReference d padding Y).mass := by
    rw [← image_mass_eq_weighted_pushforward]
    exact multiplicative_source_nat_model_marginal d padding Y s (hK s)
  have hcap := LambertDigits.Examples.Poisson.Poisson.atom_bound_source_law
    (multiplicativeMassNat d padding Y s) (multiplicative_mass_nat_has_sum d padding Y s).summable
    (fun ω => ((multiplicativeSourcesCode d padding Y).decode ω).2)
    (multiplicativeReference d padding Y).mass hZ
    (fun z => multiplicativeModelName d padding A β v kernel J hJ Y θ s w
      ((multiplicativeFieldCode d padding Y).code z))
    (fun z => multiplicativeEtaNat d padding bottom β κ Y s w ((multiplicativeFieldCode d padding Y).code z))
    (multiplicativeGainNat d padding bottom β κ Y s w) (by
      intro word record
      convert hY θ s w word record using 1 <;> congr <;> funext z <;> split_ifs <;> rfl)
  intro x e
  specialize hcap x e
  dsimp only [multiplicativeZStarNat, multiplicativeGainNat]
  dsimp only [multiplicativeGainNat] at hcap
  convert hcap using 1 <;> congr <;> funext ω <;> split_ifs <;> rfl

end LambertDigits.Rates.Pisot.Arithmetic
