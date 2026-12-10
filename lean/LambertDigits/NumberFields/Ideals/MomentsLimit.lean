import LambertDigits.NumberFields.Ideals.MomentsFinite
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Exact and asymptotic extraction of finite counting distributions

Lagrange extraction transports proved moment
asymptotics to every actual count class. The bounded-error statement
retains an explicit finite coefficient budget, so it applies directly
to the logarithmic pole asymptotics used for prime Abel sums.
-/
noncomputable section
open Filter Finset
open scoped Classical Topology BigOperators
namespace LambertDigits.NumberFields.Ideals

/-- The explicit error budget of the Lagrange extractor. -/
def countExtractorBudget {n : ℕ} (f : CountValue n) (bound : CountValue n → ℝ) : ℝ :=
  ∑ k : CountValue n, |countExtractorCoeff f k| * bound k

/-- A bound for the actual class error from bounds for every power moment. -/
theorem finiteMoment_extract_error_le {n : ℕ}
    (mass law : CountValue n → ℝ) (scale : ℝ) (bound : CountValue n → ℝ)
    (hbound : ∀ k : CountValue n,
      |finiteMoment mass k.val - finiteMoment law k.val * scale| ≤ bound k)
    (f : CountValue n) :
    |mass f - law f * scale| ≤ countExtractorBudget f bound := by
  rw [finiteMoment_extract_error]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k hk
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hbound k) (abs_nonneg _)

/-- bounded logarithmic moment errors imply
bounded errors for each literal finite count class, uniformly along the
same filter. No assertion about prime density is assumed here.
-/
theorem finiteMoment_bounded_error_extract {ι : Type*} {n : ℕ} {l : Filter ι}
    (mass : ι → CountValue n → ℝ) (law : CountValue n → ℝ) (scale : ι → ℝ)
    (hmoment : ∀ k : CountValue n, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ t in l, |finiteMoment (mass t) k.val - finiteMoment law k.val * scale t| ≤ C) :
    ∀ f : CountValue n, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ t in l, |mass t f - law f * scale t| ≤ C := by
  choose bound hnonneg hbound using hmoment
  intro f
  refine ⟨countExtractorBudget f bound, sum_nonneg (fun k _ =>
    mul_nonneg (abs_nonneg _) (hnonneg k)), ?_⟩
  filter_upwards [Filter.eventually_all.mpr hbound] with t ht
  exact finiteMoment_extract_error_le (mass t) law (scale t) bound ht f

/-- convergence of the first `n+1` power moments
implies convergence of every mass in the full finite distribution.
-/
theorem finiteMoment_tendsto_extract {ι : Type*} {n : ℕ} {l : Filter ι}
    (mass : ι → CountValue n → ℝ) (law : CountValue n → ℝ)
    (hmoment : ∀ k : CountValue n,
      Tendsto (fun t => finiteMoment (mass t) k.val) l (𝓝 (finiteMoment law k.val))) :
    ∀ f : CountValue n, Tendsto (fun t => mass t f) l (𝓝 (law f)) := by
  intro f
  have h := tendsto_finset_sum univ (fun k _ =>
    (hmoment k).const_mul (countExtractorCoeff f k))
  simpa only [← finiteMoment_extract] using h

/-- The actual weighted mass of one count value in an arbitrary summable source. -/
def countMass {ι : Type*} {n : ℕ} (weight : ι → ℝ)
    (value : ι → CountValue n) (f : CountValue n) : ℝ :=
  ∑' i : ι, if value i = f then weight i else 0

/-- Every class subseries of a summable source is summable. -/
theorem summable_countClass {ι : Type*} {n : ℕ} {weight : ι → ℝ}
    (hweight : Summable weight) (value : ι → CountValue n) (f : CountValue n) :
    Summable (fun i => if value i = f then weight i else 0) := by
  have h := hweight.indicator {i | value i = f}
  convert h using 1
  funext i
  simp [Set.indicator]

/-- The actual moment is the finite sum of its literal count-class subseries. -/
theorem countMass_moment {ι : Type*} {n : ℕ} {weight : ι → ℝ}
    (hweight : Summable weight) (value : ι → CountValue n) (k : ℕ) :
    finiteMoment (countMass weight value) k =
      ∑' i : ι, weight i * ((value i).val : ℝ) ^ k := by
  have hs (f : CountValue n) : Summable (fun i =>
      (if value i = f then weight i else 0) * (f.val : ℝ) ^ k) :=
    (summable_countClass hweight value f).mul_right _
  unfold finiteMoment countMass
  calc
    _ = ∑ f : CountValue n, ∑' i : ι,
        (if value i = f then weight i else 0) * (f.val : ℝ) ^ k := by
      apply sum_congr rfl
      intro f hf
      exact (summable_countClass hweight value f).tsum_mul_right _ |>.symm
    _ = ∑' i : ι, ∑ f : CountValue n,
        (if value i = f then weight i else 0) * (f.val : ℝ) ^ k :=
      (Summable.tsum_finsetSum (fun f _ => hs f)).symm
    _ = _ := by
      apply tsum_congr
      intro i
      simp [ite_mul]

/-- The original weighted power series is summable on every finite value set. -/
theorem summable_countMoment {ι : Type*} {n : ℕ} {weight : ι → ℝ}
    (hweight : Summable weight) (value : ι → CountValue n) (k : ℕ) :
    Summable (fun i => weight i * ((value i).val : ℝ) ^ k) := by
  have hs : Summable (fun i => ∑ f : CountValue n,
      (if value i = f then weight i else 0) * (f.val : ℝ) ^ k) :=
    summable_sum (fun f _ => (summable_countClass hweight value f).mul_right _)
  convert hs using 1
  funext i
  simp [ite_mul]

#print axioms finiteMoment_bounded_error_extract
#print axioms finiteMoment_tendsto_extract
#print axioms countMass_moment
#print axioms summable_countMoment
end LambertDigits.NumberFields.Ideals
