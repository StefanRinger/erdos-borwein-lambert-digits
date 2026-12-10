import LambertDigits.Arithmetic.Model.PoissonAtom
import LambertDigits.Resonance.Geometry.IndependentFoundation.Resonant.PoissonModeLower
import LambertDigits.Resonance.Geometry.IndependentFoundation.Resonant.PoissonLocalRatio
import LambertDigits.Profiles.Adaptive.PoissonGaussianJoint
import LambertDigits.Profiles.Adaptive.PoissonDeviation
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! All four Poisson estimates in Lemma, including the literal integer atom domain.
-/
noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.Resonant
open scoped Classical Topology NNReal
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:poissonmass (Lemma A.7), the actual integer atom of a
natural Poisson variable: the original mass at `z.toNat` for nonnegative
integers and zero for negative integers. -/
def poissonIntegerMass (μ : ℝ) (z : ℤ) : ℝ :=
  if 0 ≤ z then poissonWeight μ z.toNat else 0

/-- Paper: lem:poissonmass (Lemma A.7), exact identification with the
original Poisson event, rather than a separately assumed integer law. -/
theorem poissonIntegerMassIsActual (μ : ℝ≥0) (z : ℤ) :
    poissonIntegerMass (μ : ℝ) z =
      (poissonMeasure μ).real {n : ℕ | (n : ℤ) = z} := by
  by_cases hz : 0 ≤ z
  · have hset : {n : ℕ | (n : ℤ) = z} = {z.toNat} := by
      ext n
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      omega
    rw [hset, poissonMeasure_real_singleton]
    simp only [poissonIntegerMass, if_pos hz, poissonWeight]
  · have hset : {n : ℕ | (n : ℤ) = z} = ∅ := by
      ext n
      constructor
      · intro hn
        change (n : ℤ) = z at hn
        have hn0 : (0 : ℤ) ≤ n := by omega
        exact False.elim (hz (hn ▸ hn0))
      · intro hn
        exact False.elim hn
    rw [hset]
    simp [poissonIntegerMass, hz]

/-- Paper: lem:poissonmass (Lemma A.7), the uniform maximal atom bound,
including every real intensity in the compact range 1 ≤ μ < 2. -/
theorem poissonMaximalAtom {μ : ℝ} (hμ : 1 ≤ μ) (n : ℕ) :
    poissonWeight μ n ≤ 3 / Real.sqrt μ := by
  have hμ0 : 0 < μ := by linarith
  by_cases hμ2 : 2 ≤ μ
  · have hb := LambertDigits.Arithmetic.Model.poisson_mass_le_two_div_sqrt hμ2 n
    change poissonWeight μ n ≤ _ at hb
    exact hb.trans (div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 3)
      (Real.sqrt_nonneg μ))
  · have hp : poissonWeight μ n ≤ 1 := by
      have hs := (LambertDigits.Arithmetic.Model.poisson_mass_has_sum μ).summable.le_tsum n
        (fun k _ => LambertDigits.Arithmetic.Model.poisson_mass_nonneg hμ0.le k)
      rw [(LambertDigits.Arithmetic.Model.poisson_mass_has_sum μ).tsum_eq] at hs
      change poissonWeight μ n ≤ 1 at hs
      exact hs
    have hs : Real.sqrt μ ≤ 3 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
    exact hp.trans ((le_div_iff₀ (Real.sqrt_pos.mpr hμ0)).mpr (by simpa using hs))

/-- Paper: lem:poissonmass (Lemma A.7), one positive constant and one
common real threshold for every natural atom in the entire four-root window. -/
theorem poissonLocalAtom : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ μ : ℝ in atTop, ∀ z : ℕ, |(z : ℝ) - μ| ≤ 4 * Real.sqrt μ →
      c / Real.sqrt μ ≤ poissonWeight μ z ∧
      poissonWeight μ z ≤ 3 / Real.sqrt μ := by
  let c : ℝ := Real.exp (-17) / (2 * Real.sqrt (2 * Real.pi))
  refine ⟨c, by dsimp [c]; positivity, ?_⟩
  filter_upwards [poisson_mode_lower_eventually (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_ge_atTop (1024 : ℝ)] with μ hmode hμ
  intro z hz
  have hμ0 : 0 < μ := by linarith
  have hs0 := Real.sqrt_nonneg μ
  have hs2 := Real.sq_sqrt hμ0.le
  have hs32 : 32 ≤ Real.sqrt μ := by nlinarith
  let n : ℕ := ⌊μ⌋₊
  have hnlo : (n : ℝ) ≤ μ := Nat.floor_le hμ0.le
  have hnhi : μ ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one μ).le
  have hmk : μ / 2 ≤ (z : ℝ) := by
    have hzlo := (abs_le.mp hz).1
    nlinarith
  have hmn : μ / 2 ≤ (n : ℝ) := by linarith
  let H : ℝ := 4 * Real.sqrt μ + 1
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hdist : |(z : ℝ) - n| ≤ H := by
    calc
      _ ≤ |(z : ℝ) - μ| + |μ - n| := abs_sub_le _ _ _
      _ ≤ 4 * Real.sqrt μ + 1 :=
        add_le_add hz (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hratio : H * (H + 1) / (2 * (μ / 2)) ≤ 17 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (μ / 2))).mpr
    dsimp [H]
    nlinarith
  have he : Real.exp (-17) ≤ Real.exp (-(H * (H + 1) / (2 * (μ / 2)))) :=
    Real.exp_le_exp.mpr (by linarith)
  have hlocal := poisson_local_lower_of_distance hμ0 (half_pos hμ0)
    z n hnlo hnhi hmk hmn hH hdist
  refine ⟨?_, poissonMaximalAtom (by linarith) z⟩
  calc
    c / Real.sqrt μ = Real.exp (-17) * ((1 - (1 / 2 : ℝ)) /
        Real.sqrt (2 * Real.pi * μ)) := by
      dsimp [c]
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
      ring
    _ ≤ Real.exp (-17) * poissonWeight μ n :=
      mul_le_mul_of_nonneg_left hmode (Real.exp_pos _).le
    _ ≤ Real.exp (-(H * (H + 1) / (2 * (μ / 2)))) * poissonWeight μ n :=
      mul_le_mul_of_nonneg_right he (poissonWeight_pos hμ0 n).le
    _ ≤ poissonWeight μ z := hlocal

/-- Paper: lem:poissonmass (Lemma A.7), the maximal atom bound on the
literal full integer domain, including the zero negative atoms. -/
theorem poissonMaximalIntegerAtom {μ : ℝ} (hμ : 1 ≤ μ) (z : ℤ) :
    poissonIntegerMass μ z ≤ 3 / Real.sqrt μ := by
  by_cases hz : 0 ≤ z
  · simpa only [poissonIntegerMass, if_pos hz] using
      poissonMaximalAtom hμ z.toNat
  · simp only [poissonIntegerMass, if_neg hz]
    positivity

/-- Paper: lem:poissonmass (Lemma A.7), every integer in the original
four-root window is nonnegative once μ reaches the common threshold. -/
theorem poissonLocalIntegerNonnegative {μ : ℝ} (hμ : 1024 ≤ μ) {z : ℤ}
    (hz : |(z : ℝ) - μ| ≤ 4 * Real.sqrt μ) : 0 ≤ z := by
  have hμ0 : 0 ≤ μ := by linarith
  have hs : 4 ≤ Real.sqrt μ := Real.le_sqrt_of_sq_le (by nlinarith)
  have hfour : 4 * Real.sqrt μ ≤ μ := by
    calc
      _ ≤ Real.sqrt μ * Real.sqrt μ :=
        mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg μ)
      _ = μ := by rw [← pow_two, Real.sq_sqrt hμ0]
  have hzr : 0 ≤ (z : ℝ) := by
    have hlo := (abs_le.mp hz).1
    linarith
  exact_mod_cast hzr

/-- Paper: lem:poissonmass (Lemma A.7), one positive constant and one
common real threshold for every integer in the literal four-root window,
with the actual Poisson event mass on the full integer domain. -/
theorem poissonLocalIntegerAtom : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ μ : ℝ in atTop, ∀ z : ℤ, |(z : ℝ) - μ| ≤ 4 * Real.sqrt μ →
      c / Real.sqrt μ ≤ poissonIntegerMass μ z ∧
      poissonIntegerMass μ z ≤ 3 / Real.sqrt μ := by
  obtain ⟨c, hc, hlocal⟩ := poissonLocalAtom
  refine ⟨c, hc, ?_⟩
  filter_upwards [hlocal, eventually_ge_atTop (1024 : ℝ)] with μ hμ hlarge
  intro z hz
  have hz0 : 0 ≤ z := poissonLocalIntegerNonnegative hlarge hz
  have hcast : (z.toNat : ℝ) = (z : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hz0
  have h := hμ z.toNat (by simpa only [hcast] using hz)
  simpa only [poissonIntegerMass, if_pos hz0] using h

/-- Paper: lem:poissonmass (Lemma A.7), every fixed independent finite
product converges to the standard Gaussian product for all real intensities. -/
theorem poissonGaussianRealIntensity (r : ℕ) :
    TendstoInDistribution
      (fun μ : ℝ≥0 => fun z : Fin r → ℕ => fun j =>
        ((z j : ℝ) - μ) / Real.sqrt μ)
      atTop (id : (Fin r → ℝ) → (Fin r → ℝ))
      (fun μ => Measure.pi (fun _ : Fin r => poissonMeasure μ))
      (Measure.pi (fun _ : Fin r => gaussianReal 0 1)) := by
  refine ⟨fun _ => (by fun_prop : Measurable _).aemeasurable,
    (by fun_prop : Measurable (id : (Fin r → ℝ) → (Fin r → ℝ))).aemeasurable, ?_⟩
  apply Filter.tendsto_of_seq_tendsto
  intro u hu
  exact (LambertDigits.Profiles.Adaptive.poissonGaussianJoint r u (NNReal.tendsto_coe_atTop.mpr hu)).tendsto

/-- Paper: lem:poissonmass (Lemma A.7), the exact two-sided exponential
Chernoff tail on the full stated interval 0 < a ≤ μ. -/
alias poissonChernoffTail := LambertDigits.Profiles.Adaptive.poissonAbsoluteDeviation

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.poissonMaximalAtom
#print axioms LambertDigits.Foundations.Analytic.poissonLocalAtom
#print axioms LambertDigits.Foundations.Analytic.poissonGaussianRealIntensity
#print axioms LambertDigits.Foundations.Analytic.poissonChernoffTail

#print axioms LambertDigits.Foundations.Analytic.poissonIntegerMassIsActual
#print axioms LambertDigits.Foundations.Analytic.poissonMaximalIntegerAtom
#print axioms LambertDigits.Foundations.Analytic.poissonLocalIntegerNonnegative
#print axioms LambertDigits.Foundations.Analytic.poissonLocalIntegerAtom
