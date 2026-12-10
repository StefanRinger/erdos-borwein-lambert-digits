import LambertDigits.Profiles.Adaptive.PositiveRecoveryFinite
import LambertDigits.Profiles.Adaptive.PositiveTailExceptions
import LambertDigits.Profiles.Adaptive.AdaptiveReadRates

/-! # The complete actual recovery cost, with no tail hypothesis -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Averages LambertDigits.Foundations.Entropy PositiveRecovery
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), the actual conditional entropy between the truncated and true words on the full arithmetic mixture.
-/
def recoverySampleCost (f : ℕ → ℕ) (ψ : ℕ → ℤ) (B : ℕ) (s : ℕ → ℝ) (Y : ℝ)
    (hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y) : ℝ :=
  conditionalEntropyBit (samplesMass (readSample s Y hN))
    (fun an (d : RecoveryRow s Y) => modelDigitsName B (ell Y)
      (profileTruncation B f ψ (readNumber d.val 0 an.2) (extendedLength B Y)))
    (fun an (d : RecoveryRow s Y) => name
      (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (profileSeries B f ψ)) (ell Y) (readNumber d.val 0 an.2))

/-- Paper: prop:positive (Proposition F.32), conditional entropy on the genuine finite arithmetic source is nonnegative.
-/
theorem recoverySampleCostNonneg (f : ℕ → ℕ) (ψ : ℕ → ℤ) (B : ℕ)
    (s : ℕ → ℝ) (Y : ℝ)
    (hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y) :
    0 ≤ recoverySampleCost f ψ B s Y hN := by
  unfold recoverySampleCost
  simp only [conditionalEntropyBit,discrete_entropy_bit_sample]
  apply sub_nonneg.mpr
  apply Sample.H_le_of_determined
  intro a ha b hb he
  exact congrArg Prod.snd he

/-- Paper: prop:positive (Proposition F.32), the actual complete recovery estimate, with the full tail event proved rather than assumed.
-/
theorem recoverySampleCostEventually {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y,
        recoverySampleCost f ψ B s Y hN ≤
          1+2*(dilations (dilation s Y)).card+
            (1/nu Y)*(dilations (dilation s Y)).card*(ell Y : ℝ)*logb 2 B := by
  filter_upwards [tailFailureLeInvNuEventually hf hK hs hB] with Y htail hN
  have hbad : (∑ an ∈ (readSample s Y hN).s.filter (tailFailure B s Y f ψ),
      (readSample s Y hN).w an) ≤ 1/nu Y := by
    simpa only [sampleEvent,Sample.mean,sum_filter,mul_ite,mul_one,mul_zero]
      using htail hN
  have h := finiteRecoveryRows (readSample s Y hN) hf hK hB
    (r := ell Y) (L := extendedLength B Y)
    (fun an (d : RecoveryRow s Y) => readNumber d.val 0 an.2)
    (tailFailure B s Y f ψ)
    (by
      intro an han hgood d
      exact lt_of_not_ge (fun he => hgood ⟨d,he⟩)) hbad
  simpa only [recoverySampleCost,RecoveryRow,Fintype.card_coe] using h

/-- Paper: prop:positive (Proposition F.32), the actual normalized cost, extended by zero before the arithmetic sample is defined.
-/
def normalizedRecoveryCost (f : ℕ → ℕ) (ψ : ℕ → ℤ) (B : ℕ) (s : ℕ → ℝ) (Y : ℝ) : ℝ :=
  if hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y then
    recoverySampleCost f ψ B s Y hN/((dilations (dilation s Y)).card*(ell Y : ℝ))
  else 0

/-- Paper: prop:positive (Proposition F.32), the actual full recovery cost is o(M ell), with all series, source and exceptional-event inputs discharged.
-/
theorem normalizedRecoveryCostTendsto {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (normalizedRecoveryCost f ψ B s) atTop (𝓝 0) := by
  have hell : Tendsto (fun Y => (ell Y : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp LambertDigits.Arithmetic.Model.PaperParameter.ell_tendsto
  have hr : Tendsto (fun Y => 3/(ell Y : ℝ)+(1/nu Y)*logb 2 B) atTop (𝓝 0) := by
    have h₁ := (tendsto_inv_atTop_zero.comp hell).const_mul (3 : ℝ)
    have h₂ := (tendsto_inv_atTop_zero.comp LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto).mul_const (logb 2 B)
    simpa only [Function.comp_def,one_div,div_eq_mul_inv,one_mul,mul_zero,zero_mul,add_zero]
      using h₁.add h₂
  apply squeeze_zero' _ _ hr
  · exact Eventually.of_forall (fun Y => by
      unfold normalizedRecoveryCost
      split_ifs with hN
      · exact div_nonneg (recoverySampleCostNonneg f ψ B s Y hN) (by positivity)
      · exact le_rfl)
  · filter_upwards [recoverySampleCostEventually hf hK hs hB,readScaleEventually hK hs,
      LambertDigits.Arithmetic.Model.PaperParameter.ell_tendsto.eventually_gt_atTop 0] with Y hbound hN he
    rw [normalizedRecoveryCost,dif_pos hN]
    let M : ℝ := (dilations (dilation s Y)).card
    let L : ℝ := ell Y
    have hM1 : 1 ≤ M := by
      dsimp only [M]
      exact_mod_cast (show 1 ≤ (dilations (dilation s Y)).card from
        dilations_card_pos (dilationPos s Y))
    have hM : 0 < M := by linarith
    have hL : 0 < L := by
      dsimp only [L,ell]
      exact_mod_cast he
    have hsmall : 1/(M*L) ≤ 1/L := one_div_le_one_div_of_le hL (by nlinarith)
    calc
      _ ≤ (1+2*M+(1/nu Y)*M*L*logb 2 B)/(M*L) :=
        div_le_div_of_nonneg_right (hbound hN) (by positivity)
      _ = 1/(M*L)+2/L+(1/nu Y)*logb 2 B := by
        field_simp [hM.ne',hL.ne']
      _ ≤ 1/L+2/L+(1/nu Y)*logb 2 B := add_le_add (add_le_add hsmall le_rfl) le_rfl
      _ = _ := by dsimp [L]; ring

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.recoverySampleCostNonneg
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.recoverySampleCostEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.normalizedRecoveryCostTendsto
