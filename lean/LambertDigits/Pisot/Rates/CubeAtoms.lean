import LambertDigits.Pisot.Rates.CubeAtomSelection
import LambertDigits.Pisot.Rates.EffectiveModelAtMass
import LambertDigits.Rates.Pisot.Arithmetic.AtomCap

/-! Actual signed cube and naturally encoded atoms at a displayed active-mass threshold. -/
noncomputable section
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Pisot LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot.Arithmetic
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence.Exponential
open scoped Classical Topology BigOperators
namespace LambertDigits.Pisot.Rates
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {a q : ℕ} (d : MStarDataDiv a) (padding bottom : ℝ)
variable {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} {v : Fin q → ℝ}
variable {J : ℕ} {hJ : 0 < J}
/-- `thm:rate-pisot`: the actual signed reference cube atom at the explicit mass.
-/
theorem multiplicative_reference_cube_atom_of_mass
    (hpadding : 0 ≤ padding) (hbottom : 0 < bottom)
    (G : CubeExchangeGeometry A β v J hJ) {κ c₀ : ℝ}
    (hβ : 1 < β) (hk : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |multiplicativeAngle a β - (p : ℝ) / q|)
    (Y : ℕ) (hmass : cubeAtomMassThreshold d padding bottom (multiplicativeAngle a β) κ c₀
      (G.width/|(d.coeff 1:ℝ)|) (G.gap/|(d.coeff 1:ℝ)|) ≤ lambda d Y) :
    let C := multiplicativePivotData d padding bottom β κ
    let angle := multiplicativeAngle a β
    ∀ s : ℕ, ∀ w : C.Remainder Y s,
      ∀ hH : 0 < poissonCellHeight (C.mean Y), ∀ θpart : Fin q → ℝ,
      ∀ outerPoint : ExcludedExponents
        (cellSiteMask (C.ActualCellSites Y s w angle (LambertDigits.Rates.Arithmetic.vbar d Y)
          (LambertDigits.Rates.Arithmetic.L0 d bottom Y))
          (fun t => multiplicativeForwardEmbedding d padding bottom Y
            (C.actualCellLocation Y s w angle (LambertDigits.Rates.Arithmetic.vbar d Y)
              (LambertDigits.Rates.Arithmetic.L0 d bottom Y) t))) → C.Dilation Y → Fin q → ℝ,
      ∀ word : C.Dilation Y → Fin (C.L Y) → Fin q → Fin J,
      ∀ record : C.PivotRecord Y,
      weightedEventMass (multiplicativeReference d padding Y).mass
        {x | actualFullCubeWords (A := A) (β := β) (v := v) (hJ := hJ) C
            Y s w angle (LambertDigits.Rates.Arithmetic.vbar d Y) (LambertDigits.Rates.Arithmetic.L0 d bottom Y) hH
            (multiplicativeForwardEmbedding d padding bottom Y) θpart outerPoint x = word ∧
          multiplicativeSelectionRecord d padding bottom β κ Y s w x = record} ≤
        weightedEventMass (multiplicativeReference d padding Y).mass
          {x | multiplicativeSelectionRecord d padding bottom β κ Y s w x = record} *
            (2 : ℝ) ^ (-(C.score Y record / Real.log 2)) := by
  dsimp only
  let C := multiplicativePivotData d padding bottom β κ
  let angle := multiplicativeAngle a β
  have hangle : 0 < angle := multiplicative_angle_pos d hβ
  have hlog : Real.log a * angle = Real.log β := multiplicative_angle_log d β
  have ha : 1 < (a : ℝ) := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have hparam := multiplicative_pivot_data_parameter d padding bottom β κ
  have hK := cubeAtomChain_of_mass C G hpadding hbottom hparam
    (by linarith : 0 < β) hangle hlog
    κ c₀ (paperReserveConstant angle) hk hc₀ (paperReserveConstant_pos hangle) htype
    (fun _ => rfl) Y hmass
  have har := signed_arithmetic_old_tests d padding Y
    (cube_mass_signed d padding bottom angle κ c₀ _ _ Y hmass)
  have hμ := (LambertDigits.Rates.Effective.intensity_center_bounds d 2 Y har).2.2.1
  have hμ' : 36 ≤ C.mean Y := by rw [mean_eq_optimizedSigned C hparam]; linarith
  have hL' : 1 ≤ C.L Y := le_trans (by decide : 1 ≤ 2) (LambertDigits.Rates.Effective.word_length_ge_two d Y)
  intro s w hH θpart outerPoint word record
  have hH' : 0 < cellH d Y := by
    change 0 < poissonCellHeight (mu d Y)
    rwa [mean_eq_optimizedSigned C hparam] at hH
  have hθ : 0 < C.theta Y := atomTheta_positive d κ
    (paperAtomConstant_pos hangle (paperReserveConstant_pos hangle)) hH'
  have h := ExplicitAtoms.actual_full_cube_atom_of_chains C G Y s w angle hangle
    (LambertDigits.Rates.Arithmetic.vbar d Y) (LambertDigits.Rates.Arithmetic.L0 d bottom Y) (LambertDigits.Rates.Arithmetic.atomK d bottom κ Y)
    (LambertDigits.Rates.Arithmetic.reserveThreshold d angle Y) (multiplicativeForwardEmbedding d padding bottom Y)
    κ c₀ ha (by linarith : 0 < β) hk hc₀ htype hlog hμ' hH hL' hθ
    (hK s w (LambertDigits.Rates.Arithmetic.vbar d Y)) θpart outerPoint word record
  rw [exp_neg_score_eq_two_rpow] at h
  have hmass : poissonProductWeight
      (fun _ : ↥(multiplicativeShifts d padding Y) => C.mean Y) =
      (multiplicativeReference d padding Y).mass := by
    change poissonProductWeight (fun _ : ↥(multiplicativeShifts d padding Y) => C.mean Y) =
      poissonProductWeight (fun _ : ↥(multiplicativeShifts d padding Y) => multiplicativeModelMass d padding Y)
    simp only [C, LambertDigits.Rates.Pisot.Arithmetic.multiplicative_pivot_data_mean]
  let joint : Set (multiplicativeField d padding Y) :=
    {x | actualFullCubeWords (A := A) (β := β) (v := v) (hJ := hJ) C
        Y s w angle (LambertDigits.Rates.Arithmetic.vbar d Y) (LambertDigits.Rates.Arithmetic.L0 d bottom Y) hH
        (multiplicativeForwardEmbedding d padding bottom Y) θpart outerPoint x = word ∧
      multiplicativeSelectionRecord d padding bottom β κ Y s w x = record}
  let fiber : Set (multiplicativeField d padding Y) :=
    {x | multiplicativeSelectionRecord d padding bottom β κ Y s w x = record}
  change weightedEventMass (multiplicativeReference d padding Y).mass joint ≤
    weightedEventMass (multiplicativeReference d padding Y).mass fiber *
      (2 : ℝ) ^ (-(C.score Y record / Real.log 2))
  calc
    _ = weightedEventMass (poissonProductWeight
        (fun _ : ↥(multiplicativeShifts d padding Y) => C.mean Y)) joint :=
      congrArg (fun p => weightedEventMass p joint) hmass.symm
    _ ≤ weightedEventMass (poissonProductWeight
        (fun _ : ↥(multiplicativeShifts d padding Y) => C.mean Y)) fiber *
          (2 : ℝ) ^ (-(C.score Y record / Real.log 2)) := h
    _ = _ := congrArg (fun p => weightedEventMass p fiber *
      (2 : ℝ) ^ (-(C.score Y record / Real.log 2))) hmass

/-- `thm:rate-pisot`: lossless natural reference atoms at the explicit mass.
-/
theorem multiplicative_reference_nat_atom_of_mass
    (hpadding : 0 ≤ padding) (hbottom : 0 < bottom)
    (G : CubeExchangeGeometry A β v J hJ) {κ c₀ : ℝ}
    (hβ : 1 < β) (hk : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |multiplicativeAngle a β - (p : ℝ) / q|)
    (kernel : ℕ → Fin q → ℝ) (Y : ℕ)
    (hmass : cubeAtomMassThreshold d padding bottom (multiplicativeAngle a β) κ c₀
      (G.width/|(d.coeff 1:ℝ)|) (G.gap/|(d.coeff 1:ℝ)|) ≤ lambda d Y) :
    ∀ θ : CubeTheta q J,
      ∀ s : Fin (frameworkModulus (multiplicativeD d padding Y)), ∀ w : ℕ,
      ∀ x : multiplicativeDilation d padding Y → Fin (multiplicativeEll d padding Y) → ℕ, ∀ e : ℕ,
      (∑' z : multiplicativeField d padding Y,
        if multiplicativeModelName d padding A β v kernel J hJ Y θ s w
            ((multiplicativeFieldCode d padding Y).code z) = x ∧
          LambertDigits.Rates.Pisot.Arithmetic.multiplicativeEtaNat d padding bottom β κ Y s w ((multiplicativeFieldCode d padding Y).code z) = e
        then (multiplicativeReference d padding Y).mass z else 0) ≤
      (∑' z : multiplicativeField d padding Y,
        if LambertDigits.Rates.Pisot.Arithmetic.multiplicativeEtaNat d padding bottom β κ Y s w ((multiplicativeFieldCode d padding Y).code z) = e
        then (multiplicativeReference d padding Y).mass z else 0) *
          (2 : ℝ) ^ (-LambertDigits.Rates.Pisot.Arithmetic.multiplicativeGainNat d padding bottom β κ Y s w e) := by
  have hY := multiplicative_reference_cube_atom_of_mass d padding bottom hpadding hbottom G
    hβ hk hc₀ htype Y hmass
  have hh := cube_height_requirement d padding bottom (multiplicativeAngle a β) κ c₀ _ _ Y hmass
  have hh8 : (8:ℝ) ≤ cellH d Y := (le_max_left _ _).trans hh
  have hcell : 1 ≤ cellH d Y := by exact_mod_cast (show (1:ℝ) ≤ cellH d Y by linarith)
  intro θ s w x e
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
      LambertDigits.Rates.Pisot.Arithmetic.multiplicativeEtaNat d padding bottom β κ Y s w ((multiplicativeFieldCode d padding Y).code z) =
        (multiplicativePivotRecordCode d padding bottom Y).code
          (multiplicativeSelectionRecord d padding bottom β κ Y s.val wr z) := by
    simp only [wr, LambertDigits.Rates.Pisot.Arithmetic.multiplicativeEtaNat, LambertDigits.Examples.Poisson.sources_code_decode_code]
  specialize hrecord x e
  simp_rw [hname, hetaCode]
  dsimp only [LambertDigits.Rates.Pisot.Arithmetic.multiplicativeGainNat]
  convert hrecord using 1 <;> congr <;> funext z <;> split_ifs <;> rfl

/-- `thm:rate-pisot`: the exact coupled natural atom at the explicit mass.
-/
theorem multiplicative_atom_bound_of_mass
    (hpadding : 0 ≤ padding) (hbottom : 0 < bottom)
    (G : CubeExchangeGeometry A β v J hJ) {κ c₀ : ℝ}
    (hβ : 1 < β) (hk : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |multiplicativeAngle a β - (p : ℝ) / q|)
    (kernel : ℕ → Fin q → ℝ) (Y : ℕ)
    (hmass : cubeAtomMassThreshold d padding bottom (multiplicativeAngle a β) κ c₀
      (G.width/|(d.coeff 1:ℝ)|) (G.gap/|(d.coeff 1:ℝ)|) ≤ lambda d Y) :
    ∀ θ : CubeTheta q J,
      ∀ s : Fin (frameworkModulus (multiplicativeD d padding Y)), ∀ w : ℕ,
      ∀ x : multiplicativeDilation d padding Y → Fin (multiplicativeEll d padding Y) → ℕ, ∀ e : ℕ,
      (∑' ω, if multiplicativeModelName d padding A β v kernel J hJ Y θ s w
          (LambertDigits.Rates.Pisot.Arithmetic.multiplicativeZStarNat d padding Y s ω) = x ∧
        LambertDigits.Rates.Pisot.Arithmetic.multiplicativeEtaNat d padding bottom β κ Y s w (LambertDigits.Rates.Pisot.Arithmetic.multiplicativeZStarNat d padding Y s ω) = e
        then multiplicativeMassNat d padding Y s ω else 0) ≤
      (∑' ω, if LambertDigits.Rates.Pisot.Arithmetic.multiplicativeEtaNat d padding bottom β κ Y s w
          (LambertDigits.Rates.Pisot.Arithmetic.multiplicativeZStarNat d padding Y s ω) = e
        then multiplicativeMassNat d padding Y s ω else 0) *
          (2 : ℝ) ^ (-LambertDigits.Rates.Pisot.Arithmetic.multiplicativeGainNat d padding bottom β κ Y s w e) := by
  have hY := multiplicative_reference_nat_atom_of_mass d padding bottom hpadding hbottom G
    hβ hk hc₀ htype kernel Y hmass
  have hK := signed_model_of_mass d hpadding Y
    (cube_mass_signed d padding bottom (multiplicativeAngle a β) κ c₀ _ _ Y hmass)
  intro θ s w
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
    (fun z => LambertDigits.Rates.Pisot.Arithmetic.multiplicativeEtaNat d padding bottom β κ Y s w ((multiplicativeFieldCode d padding Y).code z))
    (LambertDigits.Rates.Pisot.Arithmetic.multiplicativeGainNat d padding bottom β κ Y s w) (by
      intro word record
      convert hY θ s w word record using 1 <;> congr <;> funext z <;> split_ifs <;> rfl)
  intro x e
  specialize hcap x e
  dsimp only [LambertDigits.Rates.Pisot.Arithmetic.multiplicativeZStarNat, LambertDigits.Rates.Pisot.Arithmetic.multiplicativeGainNat]
  dsimp only [LambertDigits.Rates.Pisot.Arithmetic.multiplicativeGainNat] at hcap
  convert hcap using 1 <;> congr <;> funext ω <;> split_ifs <;> rfl

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.multiplicative_reference_cube_atom_of_mass

#print axioms LambertDigits.Pisot.Rates.multiplicative_reference_nat_atom_of_mass

#print axioms LambertDigits.Pisot.Rates.multiplicative_atom_bound_of_mass
