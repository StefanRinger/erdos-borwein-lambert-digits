import LambertDigits.Profiles.Adaptive.AdaptiveParameters
import LambertDigits.Arithmetic.Model.ModelAssumptions

/-! # The complete arithmetic offset field after adaptive dilation -/
noncomputable section
open Filter Real Finset
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Arithmetic.Model.PaperParameter (lambda_tendsto nu_tendsto)

/-- Paper: prop:positive (Proposition F.32), the actual extended offset field.
-/
theorem baseLogPositive {B : ℕ} (hB : 2 ≤ B) : 0 < log (B : ℝ) := by
  apply log_pos
  exact_mod_cast (show 1 < B by omega)

/-- Paper: prop:positive (Proposition F.32), the actual extended offset field.
-/
theorem initialCutoffDivLambdaTendsto {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun Y => (initialCutoff B Y : ℝ) / lambda Y) atTop (𝓝 (4 / log (B : ℝ))) := by
  have hlog := baseLogPositive hB
  have h := (tendsto_nat_ceil_mul_div_atTop
    (show 0 ≤ (4 : ℝ) / log (B : ℝ) by positivity)).comp lambda_tendsto
  convert h using 1
  funext Y
  congr 2
  unfold initialCutoff
  congr 2
  ring

/-- Paper: prop:positive (Proposition F.32), the actual extended offset field.
-/
theorem initialCutoffDivLengthTendsto {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun Y => (initialCutoff B Y : ℝ) / ell Y) atTop (𝓝 0) := by
  have h := ((initialCutoffDivLambdaTendsto hB).mul
    (tendsto_inv_atTop_zero.comp lambda_tendsto)).div
    LambertDigits.Arithmetic.Model.PaperParameter.ell_div_lambda_sq_tendsto (by norm_num : (1 : ℝ) ≠ 0)
  simp only [mul_zero, zero_div] at h
  apply h.congr'
  filter_upwards [lambda_tendsto.eventually_gt_atTop 0,
    LambertDigits.Arithmetic.Model.PaperParameter.ell_tendsto.eventually_ge_atTop 1] with Y hlam he
  have he0 : (ell Y : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt he)
  change ((initialCutoff B Y : ℝ) / lambda Y * (lambda Y)⁻¹) /
    ((ell Y : ℝ) / lambda Y ^ 2) = (initialCutoff B Y : ℝ) / ell Y
  field_simp

/-- Paper: prop:positive (Proposition F.32), the actual extended offset field.
-/
theorem extendedLengthRatioTendsto {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun Y => (extendedLength B Y : ℝ) / ell Y) atTop (𝓝 1) := by
  have h := (initialCutoffDivLengthTendsto hB).const_add 1
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [LambertDigits.Arithmetic.Model.PaperParameter.ell_tendsto.eventually_ge_atTop 1] with Y he
  have he0 : (ell Y : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt he)
  simp [extendedLength, Nat.cast_add, add_div, he0]

/-- Paper: prop:positive (Proposition F.32), the actual initial reserve
is bounded by the existing binary arithmetic reserve.
-/
theorem initialCutoffLeReserve {B : ℕ} (hB : 2 ≤ B) {Y : ℝ}
    (hlam : 0 ≤ lambda Y) : initialCutoff B Y ≤ LambertDigits.Arithmetic.Model.PaperParameter.x0 Y := by
  have hlog2 : (1 / 2 : ℝ) ≤ log 2 := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlogB : log 2 ≤ log (B : ℝ) :=
    log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hB)
  apply Nat.ceil_mono
  change 4*lambda Y/log (B : ℝ) ≤ 16*lambda Y
  apply (div_le_iff₀ (baseLogPositive hB)).mpr
  have hm := mul_le_mul_of_nonneg_left (hlog2.trans hlogB)
    (by positivity : 0 ≤ 16*lambda Y)
  nlinarith

/-- Paper: prop:positive (Proposition F.32), all adaptive source positions.
-/
def offsets (B : ℕ) (s : ℕ → ℝ) (Y : ℝ) : Finset ℕ :=
  range (dilation s Y*(extendedLength B Y+1)+1)

/-- Paper: prop:positive (Proposition F.32), the adaptive offset field is
contained in the already controlled full arithmetic field.
-/
theorem offsetsSubsetReserve {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℝ in atTop, offsets B s Y ⊆ LambertDigits.Arithmetic.Model.PaperParameter.candidates Y := by
  filter_upwards [dilationLeFrameBound hK hs,lambda_tendsto.eventually_ge_atTop 0]
    with Y hD hlam
  apply Finset.range_mono
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul hD
  exact Nat.add_le_add_right (Nat.add_le_add_left (initialCutoffLeReserve hB hlam) (ell Y)) 1

/-- Paper: prop:positive (Proposition F.32), the full literal field has
at most lambda cubed positions and diameter below lambda to the twelfth.
-/
theorem offsetsAdmissibleEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℝ in atTop,
      ((offsets B s Y).card : ℝ) ≤ lambda Y^3 ∧
      (∀ t ∈ offsets B s Y, ∀ u ∈ offsets B s Y,
        |(t : ℝ)-u| < lambda Y^12) := by
  filter_upwards [offsetsSubsetReserve hK hs hB,
    LambertDigits.Arithmetic.Model.PaperParameter.eventually_candidates_bounds,
    LambertDigits.Arithmetic.Model.PaperParameter.eventually_candidates_diameter] with Y hsub hb hdiam
  have hcard : ((offsets B s Y).card : ℝ) ≤
      ((LambertDigits.Arithmetic.Model.PaperParameter.candidates Y).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  refine ⟨hcard.trans hb.1,?_⟩
  intro t ht u hu
  exact (LambertDigits.Arithmetic.Model.PaperParameter.candidates_distance_le Y (hsub ht) (hsub hu)).trans_lt hdiam

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.extendedLengthRatioTendsto
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.offsetsAdmissibleEventually
