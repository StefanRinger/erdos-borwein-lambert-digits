import LambertDigits.MultiValue.Model.PoissonLocalMass
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.PoissonMoments

/-! # Shifted local Poisson masses and independent mixtures

The argument first conditions on the nonpivot
counts. The resulting translated interval is half open. The lemmas here
sum its actual Poisson weights and then average over the nonpivot law.
-/

noncomputable section
open Filter Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology BigOperators

namespace LambertDigits.MultiValue.Model

/-- The literal integer Poisson mass of a half-open interval. -/
def poissonWindowMass (μ x length : ℝ) : ℝ :=
  ∑ z ∈ halfOpenIntegerWindow x length, integerPoissonWeight μ z

theorem hasSum_integerPoissonWeight {μ : ℝ} (hμ : 0 ≤ μ) :
    HasSum (integerPoissonWeight μ) 1 := by
  have hinj : Function.Injective (fun n : ℕ => (n : ℤ)) := by
    intro m n h
    change (m : ℤ) = (n : ℤ) at h
    exact_mod_cast h
  have hzero : ∀ z : ℤ, z ∉ Set.range (fun n : ℕ => (n : ℤ)) →
      integerPoissonWeight μ z = 0 := by
    intro z hz
    have hneg : ¬0 ≤ z := by
      intro hz0
      exact hz ⟨z.toNat, Int.toNat_of_nonneg hz0⟩
    simp only [integerPoissonWeight, if_neg hneg]
  apply (hinj.hasSum_iff hzero).mp
  simpa only [Function.comp_def, integerPoissonWeight, Int.natCast_nonneg,
    if_true, Int.toNat_natCast] using hasSum_poissonWeight hμ

theorem poissonWindowMass_nonneg {μ : ℝ} (hμ : 0 < μ) (x length : ℝ) :
    0 ≤ poissonWindowMass μ x length :=
  Finset.sum_nonneg (fun z _ => integerPoissonWeight_nonneg hμ z)

theorem poissonWindowMass_le_one {μ : ℝ} (hμ : 0 < μ) (x length : ℝ) :
    poissonWindowMass μ x length ≤ 1 := by
  exact sum_le_hasSum (halfOpenIntegerWindow x length)
    (fun z _ => integerPoissonWeight_nonneg hμ z) (hasSum_integerPoissonWeight hμ.le)

/-- The pointwise band condition
is discharged from containment of the half-open interval itself.
-/
theorem poissonWindowMass_lower_eventually (T : ℝ) (hT : 0 ≤ T) :
    ∀ᶠ μ : ℝ in atTop, ∀ x length : ℝ, 1 ≤ length →
      μ - T * Real.sqrt μ ≤ x → x + length ≤ μ + T * Real.sqrt μ →
      (length / 2) * (fixedRadiusPoissonConstant T / Real.sqrt μ) ≤
        poissonWindowMass μ x length := by
  filter_upwards [poisson_halfOpen_window_lower_eventually T hT,
    eventually_ge_atTop (4 * (T + 1) ^ 2)] with μ hlocal hμ
  intro x length hlength hlo hhi
  apply hlocal x length hlength
  intro z hz
  have hz' := (mem_halfOpenIntegerWindow x length z).mp hz
  have hμ0 : 0 ≤ μ := by nlinarith
  have hsnonneg := Real.sqrt_nonneg μ
  have hsquare := Real.sq_sqrt hμ0
  have hslarge : 2 * (T + 1) ≤ Real.sqrt μ := by nlinarith
  have hprod := mul_nonneg (sub_nonneg.mpr hslarge) hsnonneg
  have hz0 : (0 : ℝ) ≤ z := by nlinarith
  refine ⟨by exact_mod_cast hz0, ?_⟩
  rw [abs_le]
  constructor <;> linarith

/-- The elementary mixture step in a uniform
conditional lower bound is multiplied by the probability of good shifts.
-/
theorem mixture_lower_of_good_mass {ι : Type*} (weight response : ι → ℝ)
    (hweight : ∀ i, 0 ≤ weight i) (hsum : Summable weight)
    (hresponse : ∀ i, 0 ≤ response i ∧ response i ≤ 1)
    (good : Set ι) {lower : ℝ} (hlower : 0 ≤ lower)
    (hgood : ∀ i ∈ good, lower ≤ response i) :
    lower * (∑' i, good.indicator weight i) ≤ ∑' i, weight i * response i := by
  have hsumR : Summable (fun i => weight i * response i) :=
    Summable.of_nonneg_of_le
      (fun i => mul_nonneg (hweight i) (hresponse i).1)
      (fun i => by nlinarith [hweight i, (hresponse i).2]) hsum
  rw [← tsum_mul_left]
  apply Summable.tsum_le_tsum _ ((hsum.indicator good).mul_left lower) hsumR
  intro i
  by_cases hi : i ∈ good
  · rw [Set.indicator_of_mem hi]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hgood i hi) (hweight i)
  · rw [Set.indicator_of_notMem hi, mul_zero]
    exact mul_nonneg (hweight i) (hresponse i).1

/-- independent averaging over all nonpivot
counts preserves the half-open local mass bound. The good-shift mass is
at least one half, exactly as obtained by the Chebyshev step.
-/
theorem poissonWindowMixture_lower_eventually {ι : Type*}
    (weight : ι → ℝ) (hweight : ∀ i, 0 ≤ weight i) (hsum : Summable weight)
    (T : ℝ) (hT : 0 ≤ T) :
    ∀ᶠ μ : ℝ in atTop, ∀ (shift : ι → ℝ) (good : Set ι) (x length : ℝ),
      1 ≤ length → (1 / 2 : ℝ) ≤ ∑' i, good.indicator weight i →
      (∀ i ∈ good, μ - T * Real.sqrt μ ≤ x - shift i ∧
        x - shift i + length ≤ μ + T * Real.sqrt μ) →
      (length / 4) * (fixedRadiusPoissonConstant T / Real.sqrt μ) ≤
        ∑' i, weight i * poissonWindowMass μ (x - shift i) length := by
  filter_upwards [poissonWindowMass_lower_eventually T hT,
    eventually_ge_atTop (1 : ℝ)] with μ hlocal hμ
  intro shift good x length hlength hgoodmass hband
  have hμpos : 0 < μ := by linarith
  let lower := (length / 2) * (fixedRadiusPoissonConstant T / Real.sqrt μ)
  have hlower : 0 ≤ lower := by
    dsimp only [lower]
    exact mul_nonneg (by linarith)
      (div_nonneg (fixedRadiusPoissonConstant_pos T).le (Real.sqrt_nonneg μ))
  have hmix := mixture_lower_of_good_mass weight
    (fun i => poissonWindowMass μ (x - shift i) length) hweight hsum
    (fun i => ⟨poissonWindowMass_nonneg hμpos _ _, poissonWindowMass_le_one hμpos _ _⟩)
    good hlower (fun i hi => hlocal _ _ hlength (hband i hi).1 (hband i hi).2)
  have hh := mul_le_mul_of_nonneg_left hgoodmass hlower
  dsimp only [lower] at hh hmix
  linarith

end LambertDigits.MultiValue.Model
