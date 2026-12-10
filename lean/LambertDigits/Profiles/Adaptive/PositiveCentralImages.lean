import LambertDigits.Profiles.Adaptive.PositiveFiniteImages

/-! # Exact central-image ranges and scaled interval caps -/
noncomputable section
open Finset Real Filter LambertDigits.Digits.Foundation.Pivot
open scoped Classical Topology BigOperators

namespace LambertDigits.Profiles.Adaptive.Adaptive

/-- Paper: prop:positive (Proposition F.32), the actual central image range.
-/
def centralRange (c Γ : ℝ) (s : ℕ → ℝ) (Y : ℝ) : ℝ :=
  4 * comparisonFactor c Γ s Y * radius s Y * initialSlope s Y *
    sqrt (poissonMean s Y) + comparisonError c s Y

/-- Paper: prop:positive (Proposition F.32), the true interval-cap scale.
-/
def centralStep (s : ℕ → ℝ) (Y : ℝ) : ℝ := max 1 (initialSlope s Y)

end LambertDigits.Profiles.Adaptive.Adaptive

namespace LambertDigits.Profiles.Adaptive.PositiveTower
open LambertDigits.Digits.Foundation.EntropyTransfer

/-- Paper: prop:positive (Proposition F.32), a finite probability sample
has at least one actual point, including when some of its weights vanish.
-/
theorem finiteSampleNonempty {ι : Type*} (S : Sample ι) : S.s.Nonempty := by
  by_contra hn
  have he : S.s = ∅ := not_nonempty_iff_eq_empty.mp hn
  have h := S.sum_w
  rw [he, sum_empty] at h
  norm_num at h

/-- Paper: prop:positive (Proposition F.32), centering at the minimum
of the genuine finite image works in either monotonicity direction.
-/
theorem finiteImageRange {ι : Type*} (S : Sample ι) (f : ι → ℤ)
    (R : ℝ) (hdiff : ∀ i ∈ S.s, ∀ j ∈ S.s, |(f i : ℝ) - (f j : ℝ)| ≤ R) :
    ∃ center : ℝ, ∀ i ∈ S.s, center ≤ (f i : ℝ) ∧ (f i : ℝ) ≤ center + R := by
  let T := S.s.image f
  have hT : T.Nonempty := (finiteSampleNonempty S).image f
  let z := T.min' hT
  obtain ⟨j, hj, hjz⟩ := mem_image.mp (min'_mem T hT)
  refine ⟨(z : ℝ), ?_⟩
  intro i hi
  have hlo : z ≤ f i := min'_le T (f i) (mem_image_of_mem f hi)
  have hloR : (z : ℝ) ≤ (f i : ℝ) := by exact_mod_cast hlo
  have hdist := (abs_le.mp (hdiff i hi j hj)).2
  rw [hjz] at hdist
  exact ⟨hloR, by linarith⟩

/-- Paper: prop:positive (Proposition F.32), positive dilation sends
an image interval to the exact original preimage interval.
-/
theorem scaledImageInterval {ι : Type*} (f : ι → ℤ) (center t q a : ℝ)
    (ht : 0 < t) (i : ι) :
    (a ≤ integerImageValue f center t i ∧ integerImageValue f center t i ≤ a+q*t) ↔
      (a/t+center ≤ (f i : ℝ) ∧ (f i : ℝ) ≤ a/t+center+q) := by
  dsimp only [integerImageValue]
  constructor
  · intro h
    have hlo := (div_le_iff₀ ht).mpr (show a ≤ ((f i : ℝ)-center)*t by nlinarith [h.1])
    have hhi := (le_div_iff₀ ht).mpr
      (show ((f i : ℝ)-center-q)*t ≤ a by nlinarith [h.2])
    constructor <;> linarith
  · intro h
    have hlo := (div_le_iff₀ ht).mp (show a/t ≤ (f i : ℝ)-center by linarith [h.1])
    have hhi := (le_div_iff₀ ht).mp (show (f i : ℝ)-center-q ≤ a/t by linarith [h.2])
    constructor <;> nlinarith

/-- Paper: prop:positive (Proposition F.32), every point mass is
bounded by the mass of its containing interval, including full plateaus.
-/
theorem finiteLawLeIntervalCap {ι : Type*} (S : Sample ι) (F : ι → ℝ)
    {q θ : ℝ} (hq : 0 ≤ q)
    (hcap : ∀ a : ℝ, (∑ i ∈ S.s.filter (fun i => a ≤ F i ∧ F i ≤ a+q), S.w i) ≤ θ)
    (x : ℝ) : S.law F x ≤ θ := by
  apply le_trans _ (hcap x)
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨hiS, hiF⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiS, by rw [hiF]; constructor <;> linarith⟩
  · intro i hi _
    exact S.w_nonneg i (mem_filter.mp hi).1

end LambertDigits.Profiles.Adaptive.PositiveTower
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.finiteSampleNonempty
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.finiteImageRange
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.scaledImageInterval
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.finiteLawLeIntervalCap
