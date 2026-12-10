import LambertDigits.Profiles.Adaptive.PositiveSteepCost
import LambertDigits.Profiles.Adaptive.PositiveFlatCost

/-! # The single actual remainder record across both adaptive branches -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Averages LambertDigits.Foundations.Entropy PositiveEntropy PositiveSource

/-- Paper: prop:positive (Proposition F.32), the common finite
record type for the two literal remainder codings.
-/
abbrev FullRecordValue (B : ℕ) (s : ℕ → ℝ) (Y : ℝ) :=
  ((Fin (offsets B s Y).card → Option ℤ) × (Fin (offsets B s Y).card → Option ℤ)) ⊕
    (ReadIndex B s Y → ℤ)

/-- Paper: prop:positive (Proposition F.32), the actual single
remainder record W, choosing its coding from the initial slope only.
-/
def fullRestRecord (ψ : ℕ → ℤ) (f : ℕ → ℕ) (B : ℕ)
    (s : ℕ → ℝ) (Y : ℝ) (an : ReadPoint s Y) : FullRecordValue B s Y :=
  if (lambda Y)^(-1/4 : ℝ) ≤ initialSlope s Y then
    Sum.inl (steepRestRecord B s Y an)
  else Sum.inr (readCorrectionVector ψ f B s Y an)

/-- Paper: prop:positive (Proposition F.32), tagging the coding
branch adds no entropy on a fixed scale and source progression.
-/
theorem fullRestComponentEntropyLe (ψ : ℕ → ℤ) (f : ℕ → ℕ) (B : ℕ)
    (s : ℕ → ℝ) (Y : ℝ) (S : Sample ℤ) (a : Fin (frameworkModulus (dilation s Y))) :
    S.H (fun n => fullRestRecord ψ f B s Y ⟨a,n⟩) ≤
      if (lambda Y)^(-1/4 : ℝ) ≤ initialSlope s Y then
        S.H (fun n => steepRestRecord B s Y ⟨a,n⟩)
      else S.H (fun n => readCorrectionVector ψ f B s Y ⟨a,n⟩) := by
  by_cases hsteep : (lambda Y)^(-1/4 : ℝ) ≤ initialSlope s Y
  · rw [if_pos hsteep]
    apply S.H_le_of_determined
    intro n _ m _ h
    simp only [fullRestRecord,if_pos hsteep,h]
  · rw [if_neg hsteep]
    apply S.H_le_of_determined
    intro n _ m _ h
    simp only [fullRestRecord,if_neg hsteep,h]

/-- Paper: prop:positive (Proposition F.32), the actual normalized
AP-average entropy of the complete remainder record W.
-/
def fullRestAPCost (ψ : ℕ → ℤ) (f : ℕ → ℕ) (B : ℕ)
    (s : ℕ → ℝ) (Y : ℝ) : ℝ :=
  if hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y then
    ((1/(frameworkModulus (dilation s Y) : ℝ))*
      ∑ a : Fin (frameworkModulus (dilation s Y)),
        (progressionSample (sampleScale s Y) (frameworkModulus (dilation s Y)) a.val
          (framework_modulus_pos _) hN).H (fun n => fullRestRecord ψ f B s Y ⟨a,n⟩)) /
      ((LambertDigits.Foundations.Entropy.dilations (dilation s Y)).card*(ell Y : ℝ))
  else 0

/-- Paper: prop:positive (Proposition F.32), the literal total
record cost is nonnegative and bounded by its two proved branch costs.
-/
theorem fullRestAPCostBounds (ψ : ℕ → ℤ) (f : ℕ → ℕ) (B : ℕ)
    (s : ℕ → ℝ) (Y : ℝ) :
    0 ≤ fullRestAPCost ψ f B s Y ∧
      fullRestAPCost ψ f B s Y ≤ steepRestAPCost B s Y+flatReadAPCost ψ f B s Y := by
  constructor
  · unfold fullRestAPCost
    split_ifs
    · apply div_nonneg _ (by positivity)
      apply mul_nonneg (by positivity)
      exact sum_nonneg fun a _ => Sample.H_nonneg _ _
    · exact le_rfl
  · unfold fullRestAPCost
    split_ifs with hN
    · by_cases hsteep : (lambda Y)^(-1/4 : ℝ) ≤ initialSlope s Y
      · apply le_trans _ (le_add_of_nonneg_right (flatReadAPCostBounds ψ f B s Y).1)
        simp only [steepRestAPCost,dif_pos hN,if_pos hsteep,steepRestAPMean]
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum
        intro a _
        simpa only [if_pos hsteep] using fullRestComponentEntropyLe ψ f B s Y
          (progressionSample (sampleScale s Y) (frameworkModulus (dilation s Y)) a.val
            (framework_modulus_pos _) hN) a
      · apply le_trans _ (le_add_of_nonneg_left (steepRestAPCostNonneg B s Y))
        have hflat : initialSlope s Y ≤ (lambda Y)^(-1/4 : ℝ) := (lt_of_not_ge hsteep).le
        simp only [flatReadAPCost,dif_pos hN,if_pos hflat]
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum
        intro a _
        simpa only [if_neg hsteep] using fullRestComponentEntropyLe ψ f B s Y
          (progressionSample (sampleScale s Y) (frameworkModulus (dilation s Y)) a.val
            (framework_modulus_pos _) hN) a
    · exact add_nonneg (steepRestAPCostNonneg B s Y) (flatReadAPCostBounds ψ f B s Y).1

/-- Paper: prop:positive (Proposition F.32), the full remainder
condition on the true arithmetic source: average H(W)=o(M ell), for both
factor counters and every alternation of the two coding branches.
-/
theorem fullRestAPCostTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) {f : ℕ → ℕ} (hf : IsFactorCount f) :
    Tendsto (fullRestAPCost ψ f B s) atTop (𝓝 0) := by
  have h := (steepRestAPCostTendsto hK hs hB).add (flatReadAPCostTendsto hK hs hB hf)
  simp only [add_zero] at h
  exact squeeze_zero (fun Y => (fullRestAPCostBounds ψ f B s Y).1)
    (fun Y => (fullRestAPCostBounds ψ f B s Y).2) h

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.fullRestAPCostTendsto
