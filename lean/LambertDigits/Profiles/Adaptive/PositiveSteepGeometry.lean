import LambertDigits.Profiles.Adaptive.AdaptiveReadRates
import LambertDigits.Profiles.Adaptive.AdaptiveSteepBudget

/-! # Literal field size and offset bounds for the steep record -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Foundations.Entropy

/-- Paper: prop:positive (Proposition F.32), every stored offset is
within the original real source scale.
-/
theorem offsetsLeScaleEventually (s : ℕ → ℝ) {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℝ in atTop, ∀ t ∈ offsets B s Y, (t : ℝ) ≤ sampleScale s Y := by
  filter_upwards [extendedReadLengthEventually hB] with Y hL
  intro t ht
  have htN : t ≤ dilation s Y*(extendedLength B Y+1) := by
    have h := mem_range.mp ht
    omega
  have htR : (t : ℝ) ≤ (dilation s Y : ℝ)*((extendedLength B Y : ℝ)+1) := by
    exact_mod_cast htN
  apply htR.trans
  exact mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _)

/-- Paper: prop:positive (Proposition F.32), the complete offset
field has at most eight times the actual frame capacity.
-/
theorem offsetFieldCapacityEventually (s : ℕ → ℝ) {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℝ in atTop, ((offsets B s Y).card : ℝ) ≤
      8*((LambertDigits.Foundations.Entropy.dilations (dilation s Y)).card*(ell Y : ℝ)) := by
  filter_upwards [(extendedLengthRatioTendsto hB).eventually
      (ge_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    LambertDigits.Arithmetic.Model.PaperParameter.ell_tendsto.eventually_ge_atTop 1] with Y hratio he
  change 1 ≤ ell Y at he
  have heNat : 0 < ell Y := lt_of_lt_of_le Nat.zero_lt_one he
  have heR : (0 : ℝ) < ell Y := by exact_mod_cast heNat
  have hL : extendedLength B Y ≤ 2*ell Y := by
    have hh := (div_le_iff₀ heR).mp hratio
    exact_mod_cast hh
  have hD : 1 ≤ dilation s Y := dilationPos s Y
  have hDM : dilation s Y ≤ 2*(LambertDigits.Foundations.Entropy.dilations (dilation s Y)).card := by
    rw [dilations_card]
    omega
  have hfield : (offsets B s Y).card ≤ 4*(dilation s Y*ell Y) := by
    simp only [offsets, card_range]
    nlinarith [Nat.mul_le_mul_left (dilation s Y) hL,
      Nat.mul_le_mul_left (dilation s Y) he]
  have hfinal : (offsets B s Y).card ≤
      8*((LambertDigits.Foundations.Entropy.dilations (dilation s Y)).card*ell Y) := by
    nlinarith [Nat.mul_le_mul_right (ell Y) hDM]
  exact_mod_cast hfinal

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.offsetsLeScaleEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.offsetFieldCapacityEventually
