import LambertDigits.Profiles.Adaptive.PositiveActualGain

/-! # The complete real AP gain budget at the literal adaptive scale -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Foundations.Entropy PositiveCoverage PositiveTower LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport

/-- Paper: prop:positive (Proposition F.32), the actual guaranteed bit gain per input position, with every boundary, roughness and retention loss.
-/
def candidateGainRate (B : ℕ) (c Γ : ℝ) (s : ℕ→ℝ) (Y : ℝ) : ℝ :=
  ((pivotBlockCount B c Γ s Y : ℝ)*(pivotBlockWidth B c Γ s Y : ℝ)/(ell Y : ℝ))*
    (1-1/((blockMargin s Y : ℝ)*roughDensity s Y))*(1-candidateTotalLoss s Y)*
      (logb 2 (1/intervalCap c Γ s Y)/(pivotBlockWidth B c Γ s Y : ℝ))

/-- Paper: prop:positive (Proposition F.32), the complete gain rate tends to the full input entropy log₂B.
-/
theorem candidateGainRateTendsto
    {ψ : ℕ→ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ→ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) {B : ℕ} (hB : 2≤B) :
    Tendsto (candidateGainRate B c Γ s) atTop (𝓝 (logb 2 B)) := by
  have h := (((pivotBlockCapacityTendsto hK hs hB).mul
    ((emptyCandidateBoundTendsto hK hs).const_sub 1)).mul
      ((candidateTotalLossTendsto hK hs).const_sub 1)).mul
        (pivotBitGainPerBlockTendsto hK hs hB)
  change Tendsto (fun Y => candidateGainRate B c Γ s Y) atTop (𝓝 (logb 2 B))
  simpa only [candidateGainRate,sub_zero,one_mul] using h

/-- Paper: prop:positive (Proposition F.32), the explicit final gain deficit.
-/
def candidateGainDeficit (B : ℕ) (c Γ : ℝ) (s : ℕ→ℝ) (Y : ℝ) : ℝ :=
  1-candidateGainRate B c Γ s Y/logb 2 B

/-- Paper: prop:positive (Proposition F.32), the actual all-scale gain deficit vanishes.
-/
theorem candidateGainDeficitTendsto
    {ψ : ℕ→ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ→ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) {B : ℕ} (hB : 2≤B) :
    Tendsto (candidateGainDeficit B c Γ s) atTop (𝓝 0) := by
  have hlog : 0<logb 2 (B : ℝ) := logb_pos one_lt_two (by exact_mod_cast (show 1<B by omega))
  have h := ((candidateGainRateTendsto hK hs hB).div_const (logb 2 B)).const_sub 1
  change Tendsto (fun Y => 1-candidateGainRate B c Γ s Y/logb 2 B) atTop (𝓝 0)
  simpa only [div_self hlog.ne',sub_self] using h

/-- Paper: prop:positive (Proposition F.32), the true expected gain averaged over the actual APs is asymptotically full, for every available family of genuine couplings.
-/
theorem candidateGainAPLowerEventually
    {ψ : ℕ→ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ→ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2≤B) {f : ℕ→ℕ} (hf : IsFactorCount f) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ C : ∀ a : Fin (frameworkModulus (dilation s Y)),
        ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
          (offsets B s Y) (primeWindow s Y) a,
      ((LambertDigits.Foundations.Entropy.dilations (dilation s Y)).card : ℝ)*(ell Y : ℝ)*logb 2 B*
        (1-candidateGainDeficit B c Γ s Y) ≤ candidateGainAPMean ψ f B c Γ s Y C := by
  filter_upwards [candidateGainMeanLowerEventually hK hs hB hf,
    (blockMarginTendsto hK hs).eventually_gt_atTop 0,pivotBoundariesFitEventually hK hs hB,
    intervalCapBoundsEventually hK hs,(candidateTotalLossTendsto hK hs).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ)<1)),
    LambertDigits.Arithmetic.Model.PaperParameter.ell_tendsto.eventually_gt_atTop 0]
    with Y hclass hL hfit hθ hloss hell
  intro C
  let g : ℝ := (1-candidateTotalLoss s Y)*logb 2 (1/intervalCap c Γ s Y)
  have hlogcap : 0≤logb 2 (1/intervalCap c Γ s Y) := by
    simpa only [pivotGainBits,Nat.cast_one,one_mul] using pivotGainBitsNonneg hθ.1 hθ.2.le 1
  have hg : 0≤g := mul_nonneg (sub_nonneg.mpr hloss) hlogcap
  have hsource := mul_le_mul_of_nonneg_right (originalCandidateMean (c := c) (Γ := Γ) hL hfit) hg
  have hsum :
      (∑ a : Fin (frameworkModulus (dilation s Y)),((originalCandidateSet B c Γ s Y a.val).card : ℝ))*g ≤
        ∑ a, candidateGainMean ψ f B c Γ s Y a (C a) := by
    rw [sum_mul]
    apply sum_le_sum
    intro a _
    simpa only [g,candidateTotalLoss,sub_add_eq_sub_sub,mul_assoc] using hclass a (C a)
  have hQ : (0 : ℝ)<frameworkModulus (dilation s Y) := by exact_mod_cast framework_modulus_pos _
  have hlower : ((LambertDigits.Foundations.Entropy.dilations (dilation s Y)).card : ℝ)*
      (pivotBlockCount B c Γ s Y : ℝ)*(1-1/((blockMargin s Y : ℝ)*roughDensity s Y))*g ≤
        candidateGainAPMean ψ f B c Γ s Y C := by
    calc
      _ ≤ ((∑ a : Fin (frameworkModulus (dilation s Y)),
          ((originalCandidateSet B c Γ s Y a.val).card : ℝ))/(frameworkModulus (dilation s Y) : ℝ))*g := hsource
      _ = ((∑ a : Fin (frameworkModulus (dilation s Y)),
          ((originalCandidateSet B c Γ s Y a.val).card : ℝ))*g)/(frameworkModulus (dilation s Y) : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hsum hQ.le
  have hwidth : (pivotBlockWidth B c Γ s Y : ℝ)≠0 := by
    exact_mod_cast (show pivotBlockWidth B c Γ s Y≠0 from by unfold pivotBlockWidth; omega)
  have hell' : (ell Y : ℝ)≠0 := by exact_mod_cast hell.ne'
  have hlog : logb 2 (B : ℝ)≠0 := ne_of_gt (logb_pos one_lt_two (by exact_mod_cast (show 1<B by omega)))
  have heq : ((LambertDigits.Foundations.Entropy.dilations (dilation s Y)).card : ℝ)*(ell Y : ℝ)*logb 2 B*
      (1-candidateGainDeficit B c Γ s Y) =
        ((LambertDigits.Foundations.Entropy.dilations (dilation s Y)).card : ℝ)*
          (pivotBlockCount B c Γ s Y : ℝ)*(1-1/((blockMargin s Y : ℝ)*roughDensity s Y))*g := by
    unfold candidateGainDeficit candidateGainRate g
    field_simp [hell',hwidth,hlog] <;> ring
  rw [heq]
  exact hlower

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.candidateGainDeficitTendsto
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.candidateGainAPLowerEventually
