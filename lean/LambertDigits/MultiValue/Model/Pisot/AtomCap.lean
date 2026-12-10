import LambertDigits.MultiValue.Model.Pisot.ModelBounds
import LambertDigits.MultiValue.Model.Pisot.ReferenceAtoms
import LambertDigits.MultiValue.Model.Pisot.Names
import LambertDigits.Normality.Divergence.Pisot.AtomCap

/-!
# The actual multiplicative atom cap of the entropy frame

The stable external point is read from the proved signed exclusion.
The current joint Poisson source, the actual model name, and the finite
pivot record are encoded losslessly in the natural frame.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Pisot.Transfer LambertDigits.MultiValue.Model.Exponential
open scoped Classical Topology BigOperators

namespace LambertDigits.MultiValue.Model.Pisot
open LambertDigits.Normality.Divergence.Pisot (atom_bound_observation_code)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {rank q : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
variable {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} {v : Fin q → ℝ}
variable {J : ℕ} {hJ : 0 < J}

/-- lossless natural coding of the true torus reference atom.
-/
theorem multiplicative_cube_name_eq_actual_full
    (theta : ℕ → ℝ) (P : ℕ → SelectionParameters rank) (kernel : ℕ → Fin q → ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d Y))) (w : ℕ)
    (hH : 0 < (P Y).H)
    (θ : CubeTheta q J) (x : multiplicativeField d Y) :
    let C := multiplicativePivotData d theta
    let wr := multiplicativeRemainderNatDecoder d Y s.val w
    let outer := multiplicativeExteriorPoint d theta
      (fun _ _ _ _ _ => 0) Y s.val wr (P Y) kernel
    multiplicativeModelName d A β v kernel J hJ Y θ s w
      ((multiplicativeFieldCode d Y).code x) =
      (fun r => cubeWordCode (actualFullCubeWords (Φ := A) (β := β) (v := v) (hgrid := hJ) C
        Y s.val wr (P Y) hH (multiplicativeForwardEmbedding d Y)
        θ.val outer x r)) := by
  dsimp only
  funext r k
  simp only [multiplicativeModelName, multiplicativeModelPoint,
    LambertDigits.Examples.Poisson.sources_code_decode_code] <;> rfl

/-- lossless natural coding of the true torus reference atom.
-/
theorem eventually_multiplicative_reference_nat_atom
    (G : CubeExchangeGeometry A β v J hJ)
    (theta : ℕ → ℝ) (P : ℕ → SelectionParameters rank) {κ c₀ : ℝ}
    (hscales : ∀ᶠ Y in atTop,
      ActualCubeAtomScales (multiplicativePivotData d theta) G Y (P Y) κ c₀)
    (kernel : ℕ → Fin q → ℝ) :
    ∀ᶠ Y in atTop, ∀ θ : CubeTheta q J,
      ∀ s : Fin (frameworkModulus (multiplicativeD d Y)), ∀ w : ℕ,
      ∀ x : multiplicativeDilation d Y → Fin (multiplicativeEll d Y) → ℕ, ∀ e : ℕ,
      (∑' z : multiplicativeField d Y,
        if multiplicativeModelName d A β v kernel J hJ Y θ s w
            ((multiplicativeFieldCode d Y).code z) = x ∧
          multiplicativeEtaNat d theta P Y s w ((multiplicativeFieldCode d Y).code z) = e
        then (multiplicativeReference d Y).mass z else 0) ≤
      (∑' z : multiplicativeField d Y,
        if multiplicativeEtaNat d theta P Y s w ((multiplicativeFieldCode d Y).code z) = e
        then (multiplicativeReference d Y).mass z else 0) *
          (2 : ℝ) ^ (-multiplicativeGainNat d theta Y s w e) := by
  filter_upwards [hscales] with Y hY θ s w x e
  let C := multiplicativePivotData d theta
  let wr := multiplicativeRemainderNatDecoder d Y s.val w
  have hH : 0 < (P Y).H := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16) hY.height_large)
  let outer := multiplicativeExteriorPoint d theta
    (fun _ _ _ _ _ => 0) Y s.val wr (P Y) kernel
  let X := actualFullCubeWords (Φ := A) (β := β) (v := v) (hgrid := hJ) C
    Y s.val wr (P Y) hH
    (multiplicativeForwardEmbedding d Y) θ.val outer
  let code : (C.Dilation Y → Fin (C.L Y) → Fin q → Fin J) →
      (C.Dilation Y → Fin (C.L Y) → ℕ) := fun word => fun r => cubeWordCode (word r)
  have hcode : Function.Injective code := by
    intro b b' he
    funext r
    apply cubeWordCode_injective
    exact congrFun he r
  have hword := atom_bound_observation_code (multiplicativeReference d Y).mass
    (multiplicativeReference d Y).nonneg X
    (multiplicativeSelectionRecord d theta P Y s.val wr)
    (fun e => C.score Y e / Real.log 2) code hcode (by
      intro word record
      have hh := multiplicative_reference_cube_atom_of_scales d G theta P Y hY
        s.val wr hH θ.val outer word record
      change weightedEventMass (multiplicativeReference d Y).mass
          {z | X z = word ∧ multiplicativeSelectionRecord d theta P Y s.val wr z = record} ≤
        weightedEventMass (multiplicativeReference d Y).mass
          {z | multiplicativeSelectionRecord d theta P Y s.val wr z = record} *
            (2 : ℝ) ^ (-(C.score Y record / Real.log 2)) at hh
      dsimp only [weightedEventMass, Set.indicator, Set.mem_setOf_eq] at hh
      convert hh using 1 <;> congr <;> funext z <;> split_ifs <;>
        first | rfl | (exfalso; apply_assumption; assumption))
  have hrecord := LambertDigits.Examples.Poisson.Poisson.atom_bound_recordcode
    (multiplicativeReference d Y).mass (fun z => code (X z))
    (multiplicativeSelectionRecord d theta P Y s.val wr)
    (multiplicativePivotRecordCode d Y).code (multiplicativePivotRecordCode d Y).decode
    (LambertDigits.Examples.Poisson.sources_code_decode_code (multiplicativePivotRecordCode d Y))
    (fun e => C.score Y e / Real.log 2) hword
  have hname (z : multiplicativeField d Y) :
      multiplicativeModelName d A β v kernel J hJ Y θ s w
        ((multiplicativeFieldCode d Y).code z) = code (X z) :=
    multiplicative_cube_name_eq_actual_full d theta P kernel Y s w hH θ z
  have hetaCode (z : multiplicativeField d Y) :
      multiplicativeEtaNat d theta P Y s w ((multiplicativeFieldCode d Y).code z) =
        (multiplicativePivotRecordCode d Y).code
          (multiplicativeSelectionRecord d theta P Y s.val wr z) := by
    simp only [wr, multiplicativeEtaNat, LambertDigits.Examples.Poisson.sources_code_decode_code]
  specialize hrecord x e
  simp_rw [hname, hetaCode]
  dsimp only [multiplicativeGainNat]
  convert hrecord using 1 <;> congr <;> funext z <;> split_ifs <;> rfl

/-- the exact atom of the actual coupled natural source.
-/
theorem eventually_multiplicative_atom_bound
    (G : CubeExchangeGeometry A β v J hJ)
    (theta : ℕ → ℝ) (P : ℕ → SelectionParameters rank) {κ c₀ : ℝ}
    (hscales : ∀ᶠ Y in atTop,
      ActualCubeAtomScales (multiplicativePivotData d theta) G Y (P Y) κ c₀)
    (kernel : ℕ → Fin q → ℝ) :
    ∀ᶠ Y in atTop, ∀ θ : CubeTheta q J,
      ∀ s : Fin (frameworkModulus (multiplicativeD d Y)), ∀ w : ℕ,
      ∀ x : multiplicativeDilation d Y → Fin (multiplicativeEll d Y) → ℕ, ∀ e : ℕ,
      (∑' ω, if multiplicativeModelName d A β v kernel J hJ Y θ s w
          (multiplicativeZStarNat d Y s ω) = x ∧
        multiplicativeEtaNat d theta P Y s w (multiplicativeZStarNat d Y s ω) = e
        then multiplicativeMassNat d Y s ω else 0) ≤
      (∑' ω, if multiplicativeEtaNat d theta P Y s w
          (multiplicativeZStarNat d Y s ω) = e
        then multiplicativeMassNat d Y s ω else 0) *
          (2 : ℝ) ^ (-multiplicativeGainNat d theta Y s w e) := by
  filter_upwards [eventually_multiplicative_reference_nat_atom d G theta P hscales kernel,
    eventually_multiplicative_model d] with Y hY hK θ s w
  have hZ : weightedPushforward (multiplicativeMassNat d Y s)
      (fun ω => ((multiplicativeSourcesCode d Y).decode ω).2) =
      (multiplicativeReference d Y).mass := by
    rw [← image_mass_eq_weighted_pushforward]
    exact multiplicative_source_nat_model_marginal d Y s (hK s)
  have hcap := LambertDigits.Examples.Poisson.Poisson.atom_bound_source_law
    (multiplicativeMassNat d Y s) (multiplicative_mass_nat_has_sum d Y s).summable
    (fun ω => ((multiplicativeSourcesCode d Y).decode ω).2)
    (multiplicativeReference d Y).mass hZ
    (fun z => multiplicativeModelName d A β v kernel J hJ Y θ s w
      ((multiplicativeFieldCode d Y).code z))
    (fun z => multiplicativeEtaNat d theta P Y s w ((multiplicativeFieldCode d Y).code z))
    (multiplicativeGainNat d theta Y s w) (by
      intro word record
      convert hY θ s w word record using 1 <;> congr <;> funext z <;> split_ifs <;> rfl)
  intro x e
  specialize hcap x e
  dsimp only [multiplicativeZStarNat, multiplicativeGainNat]
  dsimp only [multiplicativeGainNat] at hcap
  convert hcap using 1 <;> congr <;> funext ω <;> split_ifs <;> rfl

end LambertDigits.MultiValue.Model.Pisot

#check LambertDigits.MultiValue.Model.Pisot.multiplicative_cube_name_eq_actual_full
#print axioms LambertDigits.MultiValue.Model.Pisot.multiplicative_cube_name_eq_actual_full

#check LambertDigits.MultiValue.Model.Pisot.eventually_multiplicative_reference_nat_atom
#print axioms LambertDigits.MultiValue.Model.Pisot.eventually_multiplicative_reference_nat_atom

#check LambertDigits.MultiValue.Model.Pisot.eventually_multiplicative_atom_bound
#print axioms LambertDigits.MultiValue.Model.Pisot.eventually_multiplicative_atom_bound
