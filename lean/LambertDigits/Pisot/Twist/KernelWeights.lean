import LambertDigits.Foundations.Canonical.Foundations_Entropy.PoissonCentral

/-!
# Signed central Poisson summands

Reflection of an actual finite summand followed by application of the
existing tower. The laws remain the actual centrally conditioned
Poisson laws; in particular, no atom bounds for the whole sum are assumed.
-/

noncomputable section
open Finset Real LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.Pivot LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Twist

/-- Reflection preserves the atom cap and lattice separation. -/
def reflectedSummand (X : FiniteSummand) : FiniteSummand where
  support := X.support.image (fun x => -x)
  mass := fun x => X.mass (-x)
  mass_nonneg := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    simpa only [neg_neg] using X.mass_nonneg y hy
  mass_sum := by
    rw [Finset.sum_image (fun x _ y _ h => neg_injective h)]
    simpa only [neg_neg] using X.mass_sum
  lower := -X.upper
  upper := -X.lower
  lower_le_upper := neg_le_neg X.lower_le_upper
  support_bounds := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact ⟨neg_le_neg (X.support_bounds y hy).2,
      neg_le_neg (X.support_bounds y hy).1⟩
  cap := X.cap
  cap_nonneg := X.cap_nonneg
  mass_le_cap := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    simpa only [neg_neg] using X.mass_le_cap y hy
  separation := X.separation
  separation_pos := X.separation_pos
  interval_count := by
    intro a b hab
    rw [Finset.filter_image, Finset.card_image_of_injective _ neg_injective]
    have hf : X.support.filter (fun x => a ≤ -x ∧ -x ≤ b) =
        X.support.filter (fun x => -b ≤ x ∧ x ≤ -a) := by
      apply Finset.filter_congr
      intro x hx
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    rw [hf]
    have h := X.interval_count (-b) (-a) (neg_le_neg hab)
    convert h using 1 <;> ring

@[simp] theorem reflectedSummand_cap (X : FiniteSummand) :
    (reflectedSummand X).cap = X.cap := rfl

@[simp] theorem reflectedSummand_separation (X : FiniteSummand) :
    (reflectedSummand X).separation = X.separation := rfl

theorem reflectedSummand_width (X : FiniteSummand) :
    (reflectedSummand X).upper - (reflectedSummand X).lower = X.upper - X.lower := by
  dsimp only [reflectedSummand]
  ring

theorem reflectedSummand_expectation (X : FiniteSummand) (g : ℝ → ℝ) :
    (∑ x ∈ (reflectedSummand X).support, (reflectedSummand X).mass x * g x) =
      ∑ x ∈ X.support, X.mass x * g (-x) := by
  dsimp only [reflectedSummand]
  rw [Finset.sum_image (fun x _ y _ h => neg_injective h)]
  simp only [neg_neg]

theorem positivePoissonSummand_expectation {μ ν : ℝ}
    (hμ : 1 ≤ μ) (hν : 2 ≤ ν) (a : ℝ) (ha : 0 < a) (g : ℝ → ℝ) :
    (∑ x ∈ (poissonCentralSummand hμ hν a ha).support,
      (poissonCentralSummand hμ hν a ha).mass x * g x) =
      ∑ n ∈ poissonCentral μ ν, poissonCentralWeight μ ν n * g (a * (n : ℝ)) := by
  let f : ℕ → ℝ := fun n => a * (n : ℝ)
  have hinj : Function.Injective f := by
    intro n m h
    exact_mod_cast (mul_left_cancel₀ ha.ne' h)
  change (∑ x ∈ (poissonCentral μ ν).image f,
    (poissonCentralSample (by linarith : 0 < μ) hν).law f x * g x) = _
  rw [Finset.sum_image (fun n _ m _ h => hinj h)]
  apply Finset.sum_congr rfl
  intro n hn
  rw [sample_law_of_injective _ f hinj hn]
  rfl

/-- A nonzero signed scale applied to the actual central Poisson counter. -/
def signedPoissonSummand {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν)
    (a : ℝ) (ha : a ≠ 0) : FiniteSummand :=
  if h : 0 < a then poissonCentralSummand hμ hν a h
  else reflectedSummand (poissonCentralSummand hμ hν (-a)
    (by have hn := lt_of_le_of_ne (le_of_not_gt h) ha; linarith))

@[simp] theorem signedPoissonSummand_cap {μ ν : ℝ}
    (hμ : 1 ≤ μ) (hν : 2 ≤ ν) (a : ℝ) (ha : a ≠ 0) :
    (signedPoissonSummand hμ hν a ha).cap = 6 / sqrt μ := by
  unfold signedPoissonSummand
  split_ifs <;> rfl

@[simp] theorem signedPoissonSummand_separation {μ ν : ℝ}
    (hμ : 1 ≤ μ) (hν : 2 ≤ ν) (a : ℝ) (ha : a ≠ 0) :
    (signedPoissonSummand hμ hν a ha).separation = |a| := by
  unfold signedPoissonSummand
  split_ifs with h
  · exact (abs_of_pos h).symm
  · exact (abs_of_nonpos (le_of_not_gt h)).symm

theorem signedPoissonSummand_width {μ ν : ℝ}
    (hμ : 1 ≤ μ) (hν : 2 ≤ ν) (a : ℝ) (ha : a ≠ 0) :
    (signedPoissonSummand hμ hν a ha).upper -
      (signedPoissonSummand hμ hν a ha).lower = 2 * ν * sqrt μ * |a| := by
  unfold signedPoissonSummand
  split_ifs with h
  · rw [poisson_central_summand_width, abs_of_pos h]
  · rw [reflectedSummand_width, poisson_central_summand_width,
      abs_of_nonpos (le_of_not_gt h)]

theorem signedPoissonSummand_expectation {μ ν : ℝ}
    (hμ : 1 ≤ μ) (hν : 2 ≤ ν) (a : ℝ) (ha : a ≠ 0) (g : ℝ → ℝ) :
    (∑ x ∈ (signedPoissonSummand hμ hν a ha).support,
      (signedPoissonSummand hμ hν a ha).mass x * g x) =
      ∑ n ∈ poissonCentral μ ν, poissonCentralWeight μ ν n * g (a * (n : ℝ)) := by
  unfold signedPoissonSummand
  split_ifs with h
  · exact positivePoissonSummand_expectation hμ hν a h g
  · rw [reflectedSummand_expectation, positivePoissonSummand_expectation]
    simp only [neg_mul, neg_neg]

def signedPoissonList {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν)
    (scales : List {a : ℝ // a ≠ 0}) : List FiniteSummand :=
  scales.map (fun a => signedPoissonSummand hμ hν a.val a.property)

theorem signedPoissonList_cap {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν)
    (scales : List {a : ℝ // a ≠ 0}) :
    pivotCapProduct (signedPoissonList hμ hν scales) = (6 / sqrt μ) ^ scales.length := by
  induction scales with
  | nil => simp [pivotCapProduct, signedPoissonList]
  | cons a scales ih =>
      change (signedPoissonSummand hμ hν a.val a.property).cap *
        pivotCapProduct (signedPoissonList hμ hν scales) = _
      rw [signedPoissonSummand_cap, ih, List.length_cons, pow_succ, mul_comm]

/-- The existing finite tower applied to arbitrary nonzero signed scales.
Only local width and separation inequalities remain as hypotheses. -/
theorem signed_poisson_target_tower {ι : Type*} {μ ν δ gap : ℝ}
    (hμ : 1 ≤ μ) (hν : 2 ≤ ν) (scales : List {a : ℝ // a ≠ 0})
    (a b : ι → ℝ) (hδ : 0 ≤ δ) (hgap : 0 < gap)
    (hlen : ∀ i, b i - a i ≤ δ)
    (hsep : ∀ i j, i ≠ j → b i + gap ≤ a j ∨ b j + gap ≤ a i)
    (hshort : ShortAtEveryPivot (signedPoissonList hμ hν scales) δ)
    (hwidth : widthSum (signedPoissonList hμ hν scales) < gap) (σ : ℝ) :
    finiteSumEventMass (signedPoissonList hμ hν scales)
      (fun x => if σ + x ∈ ⋃ i, Set.Icc (a i) (b i) then 1 else 0) ≤
      (6 / sqrt μ) ^ scales.length := by
  have h := finite_tower_periodic (signedPoissonList hμ hν scales)
    a b hδ hgap hlen hsep hshort hwidth σ
  rwa [signedPoissonList_cap] at h

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.reflectedSummand
#print axioms LambertDigits.Pisot.Twist.signedPoissonSummand_expectation
#print axioms LambertDigits.Pisot.Twist.signed_poisson_target_tower
