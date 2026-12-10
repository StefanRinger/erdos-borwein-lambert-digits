import LambertDigits.Profiles.Adaptive.PositiveFlatVectorEntropy

/-! # Actual all-scale entropy rates for the flat correction record -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Averages PositiveSource LambertDigits.Foundations.Entropy

/-- Paper: prop:positive (Proposition F.32), the actual normalized
mixture entropy, zero off the flat branch and before the source exists.
-/
def flatReadMixtureCost (ψ : ℕ → ℤ) (f : ℕ → ℕ) (B : ℕ)
    (s : ℕ → ℝ) (Y : ℝ) : ℝ :=
  if hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y then
    if initialSlope s Y ≤ (lambda Y)^(-1/4 : ℝ) then
      (readSample s Y hN).H (readCorrectionVector ψ f B s Y) /
        ((LambertDigits.Foundations.Entropy.dilations (dilation s Y)).card*(ell Y : ℝ))
    else 0
  else 0

/-- Paper: prop:positive (Proposition F.32), nonnegativity of the
actual normalized flat correction entropy on every real scale.
-/
theorem flatReadMixtureCostNonneg (ψ : ℕ → ℤ) (f : ℕ → ℕ) (B : ℕ)
    (s : ℕ → ℝ) (Y : ℝ) : 0 ≤ flatReadMixtureCost ψ f B s Y := by
  unfold flatReadMixtureCost
  split_ifs
  · exact div_nonneg (Sample.H_nonneg _ _) (by positivity)
  · exact le_rfl
  · exact le_rfl

/-- Paper: prop:positive (Proposition F.32), the full normalized
flat correction entropy tends to zero through every real scale, allowing
arbitrary alternation of the flat and steep branches.
-/
theorem flatReadMixtureCostTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) {f : ℕ → ℕ} (hf : LambertDigits.Profiles.Adaptive.IsFactorCount f) :
    Tendsto (flatReadMixtureCost ψ f B s) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall (fun Y => ha.trans_le (flatReadMixtureCostNonneg ψ f B s Y))
  · intro ε hε
    filter_upwards [flatReadVectorEntropySmall hK hs hB hf (half_pos hε),
      LambertDigits.Arithmetic.Model.PaperParameter.ell_tendsto.eventually_ge_atTop 1,
      (dilationTendsto hK hs).eventually_ge_atTop 1] with Y hsmall hell hD
    change 1 ≤ ell Y at hell
    unfold flatReadMixtureCost
    split_ifs with hN hflat
    · obtain ⟨hN',hbound⟩ := hsmall hflat
      have hm : (0 : ℝ) < (LambertDigits.Foundations.Entropy.dilations (dilation s Y)).card := by
        exact_mod_cast dilations_card_pos (show 0 < dilation s Y by omega)
      have he : (0 : ℝ) < ell Y := by exact_mod_cast (show 0 < ell Y by omega)
      have hden := mul_pos hm he
      have hratio : (readSample s Y hN).H (readCorrectionVector ψ f B s Y) /
          ((LambertDigits.Foundations.Entropy.dilations (dilation s Y)).card*(ell Y : ℝ)) ≤ ε/2 := by
        apply (div_le_iff₀ hden).mpr
        simpa only [mul_assoc] using hbound
      exact hratio.trans_lt (half_lt_self hε)
    · exact hε
    · exact hε

/-- Paper: prop:positive (Proposition F.32), the actual normalized
AP-average entropy of the same flat record, with its source retained.
-/
def flatReadAPCost (ψ : ℕ → ℤ) (f : ℕ → ℕ) (B : ℕ)
    (s : ℕ → ℝ) (Y : ℝ) : ℝ :=
  if hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y then
    if initialSlope s Y ≤ (lambda Y)^(-1/4 : ℝ) then
      ((1/(frameworkModulus (dilation s Y) : ℝ))*
        ∑ a : Fin (frameworkModulus (dilation s Y)),
          (progressionSample (sampleScale s Y) (frameworkModulus (dilation s Y)) a.val
            (framework_modulus_pos _) hN).H
              (fun n => readCorrectionVector ψ f B s Y ⟨a,n⟩)) /
        ((LambertDigits.Foundations.Entropy.dilations (dilation s Y)).card*(ell Y : ℝ))
    else 0
  else 0

/-- Paper: prop:positive (Proposition F.32), the actual AP-average
flat correction cost is trapped between zero and the mixture cost.
-/
theorem flatReadAPCostBounds (ψ : ℕ → ℤ) (f : ℕ → ℕ) (B : ℕ)
    (s : ℕ → ℝ) (Y : ℝ) :
    0 ≤ flatReadAPCost ψ f B s Y ∧
      flatReadAPCost ψ f B s Y ≤ flatReadMixtureCost ψ f B s Y := by
  unfold flatReadAPCost flatReadMixtureCost
  split_ifs with hN hflat
  · constructor
    · apply div_nonneg _ (by positivity)
      apply mul_nonneg (by positivity)
      exact sum_nonneg (fun _ _ => Sample.H_nonneg _ _)
    · exact div_le_div_of_nonneg_right (readAverageEntropyLeMixture ψ f B s Y hN)
        (by positivity)
  · exact ⟨le_rfl,le_rfl⟩
  · exact ⟨le_rfl,le_rfl⟩

/-- Paper: prop:positive (Proposition F.32), the complete literal
flat record has vanishing normalized AP-average entropy on all real scales.
-/
theorem flatReadAPCostTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) {f : ℕ → ℕ} (hf : LambertDigits.Profiles.Adaptive.IsFactorCount f) :
    Tendsto (flatReadAPCost ψ f B s) atTop (𝓝 0) :=
  squeeze_zero (fun Y => (flatReadAPCostBounds ψ f B s Y).1)
    (fun Y => (flatReadAPCostBounds ψ f B s Y).2) (flatReadMixtureCostTendsto hK hs hB hf)

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.flatReadMixtureCostTendsto
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.flatReadAPCostTendsto
