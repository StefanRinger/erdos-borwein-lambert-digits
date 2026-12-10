import LambertDigits.Profiles.Adaptive.PositiveTailRates
import LambertDigits.Profiles.Adaptive.SampleEvents

/-! # The common tail exception on all actual adaptive reading rows -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Averages LambertDigits.Foundations.Entropy PositiveSource PositiveTail
open LambertDigits.Arithmetic.Model.PaperParameter (lambda_tendsto nu_tendsto)
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), the actual finite row type.
-/
abbrev RecoveryRow (s : ℕ → ℝ) (Y : ℝ) := ↥(dilations (dilation s Y))

/-- Paper: prop:positive (Proposition F.32), the actual joint exception for the entire retained word.
-/
def tailFailure (B : ℕ) (s : ℕ → ℝ) (Y : ℝ) (f : ℕ → ℕ) (ψ : ℕ → ℤ)
    (an : ReadPoint s Y) : Prop :=
  ∃ d : RecoveryRow s Y, 1 ≤ (B : ℝ)^ell Y *
    |Window.profileTail B f ψ (readNumber d.val 0 an.2) (extendedLength B Y)|

/-- Paper: prop:positive (Proposition F.32), the finite union is paid by genuine first moments on the same dependent source.
-/
theorem sampleTailUnionBound {ι I : Type*} [Fintype I]
    (S : Sample ι) (U : I → ι → ℝ) (hU : ∀ i x, x ∈ S.s → 0 ≤ U i x) :
    sampleEvent S (fun x => ∃ i, 1 ≤ U i x) ≤ ∑ i, S.mean (U i) := by
  calc
    _ ≤ S.mean (fun x => ∑ i, U i x) := by
      apply S.mean_mono
      intro x hx
      by_cases he : ∃ i, 1 ≤ U i x
      · rw [if_pos he]
        obtain ⟨i,hi⟩ := he
        exact hi.trans (single_le_sum (fun j _ => hU j x hx) (mem_univ i))
      · rw [if_neg he]
        exact sum_nonneg (fun i _ => hU i x hx)
    _ = _ := by simpa using S.mean_sum (univ : Finset I) U

/-- Paper: prop:positive (Proposition F.32), the literal B^ell-scaled infinite tail is uniformly small on every actual row of the residue mixture.
-/
theorem scaledReadTailMeanEventually {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : ∀ h : ℕ, |(ψ h : ℝ)| ≤ C*(2 : ℝ)^h)
    {B : ℕ} (hB : 2 ≤ B) (s : ℕ → ℝ) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y,
      ∀ d : RecoveryRow s Y, (B : ℝ)^ell Y *
        (readSample s Y hN).mean (fun an =>
          |Window.profileTail B f ψ (readNumber d.val 0 an.2) (extendedLength B Y)|) ≤
            scaledTailEnvelope C Y := by
  filter_upwards [recoveryTailScalesEventually hB] with Y hscale hN d
  have hd0 := dilatation_pos d.property
  have hdD := dilatation_le d.property
  have hhalf : (dilation s Y : ℝ)/2 < (d.val : ℝ) := by
    have h := (mem_Ioc.mp d.property).1
    have hn : dilation s Y < 2*d.val := by omega
    have hr : (dilation s Y : ℝ) < 2*(d.val : ℝ) := by exact_mod_cast hn
    linarith
  have hm := readProfileTailMeanBound hf hC hψ hB hscale.2.2.1
    (by linarith [hscale.1] : 1 ≤ Y) hscale.2.2.2.1 hN hd0 hdD hhalf
  exact (mul_le_mul_of_nonneg_left hm (pow_nonneg (Nat.cast_nonneg B) _)).trans
    (scaledTailTwoRangeBound hB hC hscale.1 hscale.2.2.2.2)

/-- Paper: prop:positive (Proposition F.32), the common actual tail exception has an explicit vanishing majorant, with all rows included.
-/
theorem tailFailureEnvelopeEventually {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {C : ℝ} (hC : 0 ≤ C) (hψ : ∀ h : ℕ, |(ψ h : ℝ)| ≤ C*(2 : ℝ)^h)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℝ in atTop, ∀ hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y,
      sampleEvent (readSample s Y hN) (tailFailure B s Y f ψ) ≤ tailFailureEnvelope C Y := by
  have hact := factorCountMeanConstantPos
  filter_upwards [scaledReadTailMeanEventually hf hC hψ hB s,
    dilationLeFrameBound hK hs,lambda_tendsto.eventually_ge_atTop 1,
    nu_tendsto.eventually_ge_atTop 16,eventually_gt_atTop (1 : ℝ)]
      with Y hmean hD hlam hnu hY hN
  have hlam0 : 0 ≤ lambda Y := by linarith
  have hold := LambertDigits.Arithmetic.Model.PaperParameter.D_le_quarter_lambda (by linarith) hnu
  have hDr : (dilation s Y : ℝ) ≤ lambda Y := by
    have hh : (dilation s Y : ℝ) ≤ LambertDigits.Arithmetic.Model.PaperParameter.D Y := by exact_mod_cast hD
    linarith
  have hlamY : lambda Y ≤ Y :=
    (log_le_self (log_pos hY).le).trans (log_le_self (by linarith))
  have hcard : (Fintype.card (RecoveryRow s Y) : ℝ) ≤ lambda Y := by
    have hn : Fintype.card (RecoveryRow s Y) ≤ dilation s Y := by
      simpa only [RecoveryRow,Fintype.card_coe,dilations_card] using
        Nat.sub_le (dilation s Y) (dilation s Y/2)
    exact (show (Fintype.card (RecoveryRow s Y) : ℝ) ≤ dilation s Y by exact_mod_cast hn).trans hDr
  have hmaj0 : 0 ≤ scaledTailEnvelope C Y := by unfold scaledTailEnvelope; positivity
  have hfinite := sampleTailUnionBound (readSample s Y hN)
    (fun d : RecoveryRow s Y => fun an => (B : ℝ)^ell Y *
      |Window.profileTail B f ψ (readNumber d.val 0 an.2) (extendedLength B Y)|)
    (by intro d an han; positivity)
  change sampleEvent (readSample s Y hN) (tailFailure B s Y f ψ) ≤ _ at hfinite
  calc
    _ ≤ ∑ d : RecoveryRow s Y, (readSample s Y hN).mean (fun an =>
        (B : ℝ)^ell Y*|Window.profileTail B f ψ (readNumber d.val 0 an.2) (extendedLength B Y)|) := hfinite
    _ ≤ ∑ _d : RecoveryRow s Y, scaledTailEnvelope C Y := by
      apply sum_le_sum
      intro d _
      rw [Sample.mean_const_mul]
      exact hmean hN d
    _ = (Fintype.card (RecoveryRow s Y) : ℝ)*scaledTailEnvelope C Y := by
      simp only [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ lambda Y*scaledTailEnvelope C Y := mul_le_mul_of_nonneg_right hcard hmaj0
    _ ≤ tailFailureEnvelope C Y := by
      have hfar := mul_le_mul_of_nonneg_right hlamY
        (show 0 ≤ 6*C*Y*exp (-(log 2/8)*Y) by positivity)
      unfold scaledTailEnvelope tailFailureEnvelope
      nlinarith

/-- Paper: prop:positive (Proposition F.32), the actual joint tail event is at most 1/nu; no tail premise remains.
-/
theorem tailFailureLeInvNuEventually {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℝ in atTop, ∀ hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y,
      sampleEvent (readSample s Y hN) (tailFailure B s Y f ψ) ≤ 1/nu Y := by
  obtain ⟨C,hC,hψ⟩ := hK.exponentialGrowth
  filter_upwards [tailFailureEnvelopeEventually hf hK hs hC.le hψ hB,
    tailFailureEnvelopeLeInvNuEventually hC.le] with Y he hr hN
  exact (he hN).trans hr

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.sampleTailUnionBound
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.scaledReadTailMeanEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.tailFailureEnvelopeEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.tailFailureLeInvNuEventually
