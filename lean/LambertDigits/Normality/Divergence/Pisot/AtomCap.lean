import LambertDigits.Normality.Divergence.Pisot.ModelBounds
import LambertDigits.Normality.Divergence.Pisot.ReferenceAtoms
import LambertDigits.Normality.Divergence.Pisot.Names

/-!
# The actual multiplicative atom cap of the entropy frame

The stable external point is read from the proved signed exclusion.
The current joint Poisson source, the actual model name, and the finite
pivot record are encoded losslessly in the natural frame.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence.Exponential
open scoped Classical Topology BigOperators

namespace LambertDigits.Normality.Divergence.Pisot

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Paper: thm:J (Theorem 7.1), Appendix, and prop:frame (Proposition F.11): lossless natural coding of the true torus reference atom.
-/
theorem atom_bound_observation_code {Ω A B E : Type*}
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → A) (η : Ω → E) (G : E → ℝ)
    (code : A → B) (hcode : Function.Injective code)
    (hatom : ∀ a e,
      (∑' ω, if X ω = a ∧ η ω = e then p ω else 0) ≤
        (∑' ω, if η ω = e then p ω else 0) * (2 : ℝ) ^ (-G e)) :
    ∀ b e,
      (∑' ω, if code (X ω) = b ∧ η ω = e then p ω else 0) ≤
        (∑' ω, if η ω = e then p ω else 0) * (2 : ℝ) ^ (-G e) := by
  intro b e
  by_cases hb : ∃ a, code a = b
  · obtain ⟨a, rfl⟩ := hb
    simpa only [hcode.eq_iff] using hatom a e
  · have hn (ω : Ω) : code (X ω) ≠ b := fun h => hb ⟨X ω, h⟩
    simp only [hn, false_and, if_false, tsum_zero]
    exact mul_nonneg (tsum_nonneg (fun ω => by split_ifs; exact hp ω; exact le_rfl))
      (Real.rpow_nonneg (by norm_num) _)

variable {a q : ℕ} (d : MStarDataDiv a)
variable {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} {v : Fin q → ℝ}
variable {J : ℕ} {hJ : 0 < J}

/-- Paper: thm:J (Theorem 7.1), Appendix, and prop:frame (Proposition F.11): lossless natural coding of the true torus reference atom.
-/
theorem multiplicative_cube_name_eq_actual_full
    (κ : ℝ) (kernel : ℕ → Fin q → ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d Y))) (w : ℕ)
    (hH : 0 < poissonCellHeight ((multiplicativePivotData d β κ).mean Y))
    (θ : CubeTheta q J) (x : multiplicativeField d Y) :
    let C := multiplicativePivotData d β κ
    let wr := multiplicativeRemainderNatDecoder d Y s.val w
    let outer := multiplicativeExteriorPoint d (multiplicativeTheta d β κ)
      (fun _ _ _ _ _ => 0) Y s.val wr (multiplicativeAngle a β)
      (ActiveParameters.vbar d Y) (ActiveParameters.L0 d Y) kernel
    multiplicativeModelName d A β v kernel J hJ Y θ s w
      ((multiplicativeFieldCode d Y).code x) =
      (fun r => cubeWordCode (actualFullCubeWords (A := A) (β := β) (v := v) (hJ := hJ) C
        Y s.val wr (multiplicativeAngle a β) (ActiveParameters.vbar d Y)
        (ActiveParameters.L0 d Y) hH (multiplicativeForwardEmbedding d Y)
        θ.val outer x r)) := by
  dsimp only
  funext r k
  simp only [multiplicativeModelName, multiplicativeModelPoint,
    LambertDigits.Examples.Poisson.sources_code_decode_code] <;> rfl

/-- Paper: thm:J (Theorem 7.1), Appendix, and prop:frame (Proposition F.11): lossless natural coding of the true torus reference atom.
-/
theorem eventually_multiplicative_reference_nat_atom
    (G : CubeExchangeGeometry A β v J hJ) {κ c₀ : ℝ}
    (hβ : 1 < β) (hk : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |multiplicativeAngle a β - (p : ℝ) / q|)
    (kernel : ℕ → Fin q → ℝ) :
    ∀ᶠ Y in atTop, ∀ θ : CubeTheta q J,
      ∀ s : Fin (frameworkModulus (multiplicativeD d Y)), ∀ w : ℕ,
      ∀ x : multiplicativeDilation d Y → Fin (multiplicativeEll d Y) → ℕ, ∀ e : ℕ,
      (∑' z : multiplicativeField d Y,
        if multiplicativeModelName d A β v kernel J hJ Y θ s w
            ((multiplicativeFieldCode d Y).code z) = x ∧
          multiplicativeEtaNat d β κ Y s w ((multiplicativeFieldCode d Y).code z) = e
        then (multiplicativeReference d Y).mass z else 0) ≤
      (∑' z : multiplicativeField d Y,
        if multiplicativeEtaNat d β κ Y s w ((multiplicativeFieldCode d Y).code z) = e
        then (multiplicativeReference d Y).mass z else 0) *
          (2 : ℝ) ^ (-multiplicativeGainNat d β κ Y s w e) := by
  filter_upwards [eventually_multiplicative_reference_cube_atom d G hβ hk hc₀ htype,
    (ActiveParameters.cellH_tendsto d).eventually_ge_atTop 1]
    with Y hY hcell θ s w x e
  let C := multiplicativePivotData d β κ
  let wr := multiplicativeRemainderNatDecoder d Y s.val w
  let angle := multiplicativeAngle a β
  have hH : 0 < poissonCellHeight (C.mean Y) := by
    rw [C.mean_eq_paper (multiplicative_pivot_data_parameter d β κ)]
    exact lt_of_lt_of_le (by decide : 0 < 1) hcell
  let outer := multiplicativeExteriorPoint d (multiplicativeTheta d β κ)
    (fun _ _ _ _ _ => 0) Y s.val wr angle (ActiveParameters.vbar d Y)
    (ActiveParameters.L0 d Y) kernel
  let X := actualFullCubeWords (A := A) (β := β) (v := v) (hJ := hJ) C
    Y s.val wr angle (ActiveParameters.vbar d Y) (ActiveParameters.L0 d Y) hH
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
    (multiplicativeSelectionRecord d β κ Y s.val wr)
    (fun e => C.score Y e / Real.log 2) code hcode (by
      intro word record
      have hh := hY s.val wr hH θ.val outer word record
      change weightedEventMass (multiplicativeReference d Y).mass
          {z | X z = word ∧ multiplicativeSelectionRecord d β κ Y s.val wr z = record} ≤
        weightedEventMass (multiplicativeReference d Y).mass
          {z | multiplicativeSelectionRecord d β κ Y s.val wr z = record} *
            (2 : ℝ) ^ (-(C.score Y record / Real.log 2)) at hh
      dsimp only [weightedEventMass, Set.indicator, Set.mem_setOf_eq] at hh
      convert hh using 1 <;> congr <;> funext z <;> split_ifs <;>
        first | rfl | (exfalso; apply_assumption; assumption))
  have hrecord := LambertDigits.Examples.Poisson.Poisson.atom_bound_recordcode
    (multiplicativeReference d Y).mass (fun z => code (X z))
    (multiplicativeSelectionRecord d β κ Y s.val wr)
    (multiplicativePivotRecordCode d Y).code (multiplicativePivotRecordCode d Y).decode
    (LambertDigits.Examples.Poisson.sources_code_decode_code (multiplicativePivotRecordCode d Y))
    (fun e => C.score Y e / Real.log 2) hword
  have hname (z : multiplicativeField d Y) :
      multiplicativeModelName d A β v kernel J hJ Y θ s w
        ((multiplicativeFieldCode d Y).code z) = code (X z) :=
    multiplicative_cube_name_eq_actual_full d κ kernel Y s w hH θ z
  have hetaCode (z : multiplicativeField d Y) :
      multiplicativeEtaNat d β κ Y s w ((multiplicativeFieldCode d Y).code z) =
        (multiplicativePivotRecordCode d Y).code
          (multiplicativeSelectionRecord d β κ Y s.val wr z) := by
    simp only [wr, multiplicativeEtaNat, LambertDigits.Examples.Poisson.sources_code_decode_code]
  specialize hrecord x e
  simp_rw [hname, hetaCode]
  dsimp only [multiplicativeGainNat]
  convert hrecord using 1 <;> congr <;> funext z <;> split_ifs <;> rfl

/-- Paper: thm:J (Theorem 7.1), Appendix, and prop:frame (Proposition F.11): the exact atom of the actual coupled natural source.
-/
theorem eventually_multiplicative_atom_bound
    (G : CubeExchangeGeometry A β v J hJ) {κ c₀ : ℝ}
    (hβ : 1 < β) (hk : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |multiplicativeAngle a β - (p : ℝ) / q|)
    (kernel : ℕ → Fin q → ℝ) :
    ∀ᶠ Y in atTop, ∀ θ : CubeTheta q J,
      ∀ s : Fin (frameworkModulus (multiplicativeD d Y)), ∀ w : ℕ,
      ∀ x : multiplicativeDilation d Y → Fin (multiplicativeEll d Y) → ℕ, ∀ e : ℕ,
      (∑' ω, if multiplicativeModelName d A β v kernel J hJ Y θ s w
          (multiplicativeZStarNat d Y s ω) = x ∧
        multiplicativeEtaNat d β κ Y s w (multiplicativeZStarNat d Y s ω) = e
        then multiplicativeMassNat d Y s ω else 0) ≤
      (∑' ω, if multiplicativeEtaNat d β κ Y s w
          (multiplicativeZStarNat d Y s ω) = e
        then multiplicativeMassNat d Y s ω else 0) *
          (2 : ℝ) ^ (-multiplicativeGainNat d β κ Y s w e) := by
  filter_upwards [eventually_multiplicative_reference_nat_atom d G hβ hk hc₀ htype kernel,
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
    (fun z => multiplicativeEtaNat d β κ Y s w ((multiplicativeFieldCode d Y).code z))
    (multiplicativeGainNat d β κ Y s w) (by
      intro word record
      convert hY θ s w word record using 1 <;> congr <;> funext z <;> split_ifs <;> rfl)
  intro x e
  specialize hcap x e
  dsimp only [multiplicativeZStarNat, multiplicativeGainNat]
  dsimp only [multiplicativeGainNat] at hcap
  convert hcap using 1 <;> congr <;> funext ω <;> split_ifs <;> rfl

end LambertDigits.Normality.Divergence.Pisot

#check LambertDigits.Normality.Divergence.Pisot.atom_bound_observation_code
#print axioms LambertDigits.Normality.Divergence.Pisot.atom_bound_observation_code

#check LambertDigits.Normality.Divergence.Pisot.multiplicative_cube_name_eq_actual_full
#print axioms LambertDigits.Normality.Divergence.Pisot.multiplicative_cube_name_eq_actual_full

#check LambertDigits.Normality.Divergence.Pisot.eventually_multiplicative_reference_nat_atom
#print axioms LambertDigits.Normality.Divergence.Pisot.eventually_multiplicative_reference_nat_atom

#check LambertDigits.Normality.Divergence.Pisot.eventually_multiplicative_atom_bound
#print axioms LambertDigits.Normality.Divergence.Pisot.eventually_multiplicative_atom_bound
