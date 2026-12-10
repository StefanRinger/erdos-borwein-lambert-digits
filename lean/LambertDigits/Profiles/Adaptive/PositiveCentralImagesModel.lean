import LambertDigits.Profiles.Adaptive.PositiveCentralImages

/-! # The finite tower coordinate is the exact scaled profile image -/
noncomputable section
open Finset Real LambertDigits.Digits.Foundation.Pivot
open scoped Classical BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveTower
open LambertDigits.Digits.Foundation.EntropyTransfer

/-- Paper: prop:positive (Proposition F.32), one genuine finite
profile coordinate with its complete pushforward law and concentration.
-/
structure FiniteImageModel {ι : Type*} (S : Sample ι) (f : ι → ℤ)
    (R t q θ : ℝ) where
  center : ℝ
  summand : FiniteSummand
  supportEq : summand.support = S.s.image (integerImageValue f center t)
  massEq : summand.mass = S.law (integerImageValue f center t)
  lowerEq : summand.lower = 0
  upperEq : summand.upper = R*t
  capEq : summand.cap = θ
  concentration : IntervalConcentration summand (q*t) θ

/-- Paper: prop:positive (Proposition F.32), the actual finite
image, with all plateau masses combined, is a valid tower coordinate.
-/
theorem finiteImageModelExists {ι : Type*} (S : Sample ι) (f : ι → ℤ)
    {R t q θ : ℝ} (hR : 0 ≤ R) (ht : 0 < t) (hq : 0 ≤ q) (hθ : 0 ≤ θ)
    (hdiff : ∀ i ∈ S.s, ∀ j ∈ S.s, |(f i : ℝ)-(f j : ℝ)| ≤ R)
    (hinterval : ∀ a : ℝ,
      (∑ i ∈ S.s.filter (fun i => a ≤ (f i : ℝ) ∧ (f i : ℝ) ≤ a+q), S.w i) ≤ θ) :
    Nonempty (FiniteImageModel S f R t q θ) := by
  obtain ⟨center, hbound⟩ := finiteImageRange S f R hdiff
  have hscaled (a : ℝ) :
      (∑ i ∈ S.s.filter (fun i => a ≤ integerImageValue f center t i ∧
        integerImageValue f center t i ≤ a+q*t), S.w i) ≤ θ := by
    have he : S.s.filter (fun i => a ≤ integerImageValue f center t i ∧
        integerImageValue f center t i ≤ a+q*t) =
      S.s.filter (fun i => a/t+center ≤ (f i : ℝ) ∧ (f i : ℝ) ≤ a/t+center+q) := by
      ext i
      simp only [mem_filter, scaledImageInterval f center t q a ht i]
    rw [he]
    exact hinterval (a/t+center)
  have hcap := finiteLawLeIntervalCap S (integerImageValue f center t)
    (mul_nonneg hq ht.le) hscaled
  refine ⟨{
    center := center
    summand := integerImageSummand S f center R t θ hR ht hθ hbound hcap
    supportEq := rfl
    massEq := rfl
    lowerEq := rfl
    upperEq := rfl
    capEq := rfl
    concentration := ?_ }⟩
  exact integerImageConcentration S f center R t θ hR ht hθ hbound hcap (q*t) hscaled

end LambertDigits.Profiles.Adaptive.PositiveTower
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.finiteImageModelExists
