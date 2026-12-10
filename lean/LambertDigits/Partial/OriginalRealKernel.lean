import LambertDigits.Partial.ActiveLowTransfer

/-!
# Original exponent kernels with a freely chosen real target

The original exponent and common arithmetic exception are retained.
The two proofs below adapt ActiveLowTransfer's decomposition and finite
remainder comparison. Only the target type changes from integers to reals;
all actual exponents, the common exception and the active window are retained.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.NumberFields.Galois
open scoped BigOperators Topology Classical

namespace LambertDigits.Partial
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

def originalRealDefect (b : ℕ) (target : ℝ) (n : ℕ) : ℝ :=
  ((d.exponent (n + b) : ℝ) - (d.exponent n : ℝ)) / t - target

def middleRealDefect (X u : ℝ) (b : ℕ) (target : ℝ) (n : ℕ) : ℝ :=
  (windowDifference (middleActiveWindow d.factors.P₀ X u) n b : ℝ) - target

def middleRealProfileMean (X u L : ℝ) (b : ℕ) (target : ℝ) : ℂ :=
  sourcesMean u (fun n => Complex.ofReal
    (gridProfile L (middleRealDefect d X u b target n)))

def originalRealKernelMean (X u : ℝ) (b : ℕ) (target : ℝ) (g : ℕ → ℂ) : ℂ :=
  sourcesMean u (fun n => g n * kernel (L₀ X) (originalRealDefect d b target n))

def middleRealKernelMean (X u : ℝ) (b : ℕ) (target : ℝ) (g : ℕ → ℂ) : ℂ :=
  sourcesMean u (fun n => g n * kernel (L₀ X)
    (middleRealDefect d X u b target n))

/-- Paper: thm:res-partial (Theorem 3.19(ii)), original exponent low-frequency comparison for an arbitrary real target.
-/
theorem originalRealDefectDecomposition {X u : ℝ} (hu : 0 ≤ u)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P X) {n b : ℕ} (hn : 0 < n)
    (hg : LambertDigits.Additive.Model.globalOmegaGood X u n) (hb : b ≤ H X) (target : ℝ) :
    originalRealDefect d b target n = middleRealDefect d X u b target n +
      d.outsideRemainderDelta X u n b / t := by
  have ht : (t : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt d.one_le_t)
  unfold originalRealDefect middleRealDefect
  rw [d.exponent_difference_on_global_omega_good hu hS hn hg hb]
  field_simp
  ring

/-- Paper: thm:res-partial (Theorem 3.19(ii)), original exponent low-frequency comparison for an arbitrary real target.
-/
theorem originalRealKernelRemainderBound {X u M A : ℝ} {b : ℕ}
    (hu : 0 < u) (hS : ∀ p ∈ d.factors.S₀, p ≤ P X)
    (hb : b ≤ H X) (hA : 0 ≤ A)
    (target : ℝ) (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hK : ∀ x : ℝ, ‖kernel (L₀ X) x‖ ≤ M)
    (hshift : ∀ x δ : ℝ, |δ| ≤ d.remainderWidth X →
      ‖kernel (L₀ X) (x + δ) - kernel (L₀ X) x‖ ≤ A * gridProfile (L₀ X) x) :
    ‖originalRealKernelMean d X u b target g - middleRealKernelMean d X u b target g‖ ≤
      A * (middleRealProfileMean d X u (L₀ X) b target).re +
        2 * M * LambertDigits.Additive.Model.globalOmegaException X u := by
  have htest (x : ℝ) (n : ℕ) : ‖g n * kernel (L₀ X) x‖ ≤ M := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hg n) (norm_nonneg _)).trans
      (by simpa only [one_mul] using hK x)
  have hh := LambertDigits.Additive.Model.sources_mean_global_omega_comparison (X := X) hu
    (fun n => g n * kernel (L₀ X) (originalRealDefect d b target n))
    (fun n => g n * kernel (L₀ X) (middleRealDefect d X u b target n))
    (fun n => A * gridProfile (L₀ X) (middleRealDefect d X u b target n))
    (fun n => htest _ n) (fun n => htest _ n)
    (fun n => mul_nonneg hA (gridProfile_nonneg _ _)) (by
      intro n hn hgood
      have hnpos : 0 < n := by have hn' := (mem_Ioc.mp hn).1; omega
      rw [← mul_sub, norm_mul, originalRealDefectDecomposition d hu.le hS hnpos hgood hb]
      exact (mul_le_mul_of_nonneg_right (hg n) (norm_nonneg _)).trans
        (by simpa only [one_mul] using
          hshift _ _ (d.normalized_remainder_abs_le X u n b)))
  have he : (∑ n ∈ LambertDigits.Arithmetic.Model.sample u,
      A * gridProfile (L₀ X) (middleRealDefect d X u b target n)) / u =
        A * (middleRealProfileMean d X u (L₀ X) b target).re := by
    rw [middleRealProfileMean, sources_mean_of_real_re, ← mul_sum]
    ring
  change ‖originalRealKernelMean d X u b target g -
    middleRealKernelMean d X u b target g‖ ≤ _ at hh
  rwa [he] at hh

/-- Paper: thm:res-partial (Theorem 3.19(ii)). The active two-Poisson
law is already uniform over all real targets and all fixed-period bounded
source weights, including two distinct source residue classes.
-/
theorem middleRealKernelModelUniform {Q : ℕ} (hQ : 0 < Q) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ∀ b : ℕ, 1 ≤ b → b ≤ H X →
      ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) → Function.Periodic g Q →
      ∀ target M : ℝ, (∀ x : ℝ, ‖kernel (L₀ X) x‖ ≤ M) →
        ‖middleRealKernelMean d X u b target g -
          sourcesMean u g * poissonDifferenceMean
            (activeTwoMean d.factors.P₀ X u)
              (fun J => kernel (L₀ X) ((J : ℝ) - target))‖ ≤
          16 * M / lambda X ^ 4 := by
  filter_upwards [active_periodic_test_uniform hQ] with X hX
  intro u hu b hb hbH g hg hperiod target M hM
  simpa only [middleRealKernelMean, middleRealDefect] using
    hX d.factors.P₀ u hu b hb hbH g hg hperiod
      (fun J => kernel (L₀ X) ((J : ℝ) - target)) M (fun J => hM _)

/-- Source weights preserve both residue labels; equality of the labels
is never imposed. The source gap remains the actual gap b. -/
def mixedSourceWeight (Q b ξ ζ n : ℕ) : ℂ :=
  if n % Q = ξ ∧ (n + b) % Q = ζ then 1 else 0

/-- Paper: thm:res-partial (Theorem 3.19(ii)), bounded mixed source test.
-/
theorem mixedSourceWeightBound (Q b ξ ζ n : ℕ) :
    ‖mixedSourceWeight Q b ξ ζ n‖ ≤ 1 := by
  unfold mixedSourceWeight
  split <;> norm_num

/-- Paper: thm:res-partial (Theorem 3.19(ii)), fixed-period mixed source test.
-/
theorem mixedSourceWeightPeriodic (Q b ξ ζ : ℕ) :
    Function.Periodic (mixedSourceWeight Q b ξ ζ) Q := by
  intro n
  simp [mixedSourceWeight, Nat.add_mod, Nat.add_assoc]

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the actual two-source-class
coupling at an arbitrary real target, with no factor Q in its error.
-/
theorem mixedSourceMiddleKernelUniform {Q : ℕ} (hQ : 0 < Q) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ∀ b : ℕ, 1 ≤ b → b ≤ H X → ∀ ξ ζ : ℕ, ∀ target M : ℝ,
      (∀ x : ℝ, ‖kernel (L₀ X) x‖ ≤ M) →
        ‖middleRealKernelMean d X u b target (mixedSourceWeight Q b ξ ζ) -
          sourcesMean u (mixedSourceWeight Q b ξ ζ) * poissonDifferenceMean
            (activeTwoMean d.factors.P₀ X u)
              (fun J => kernel (L₀ X) ((J : ℝ) - target))‖ ≤
          16 * M / lambda X ^ 4 := by
  filter_upwards [middleRealKernelModelUniform d hQ] with X hX
  intro u hu b hb hbH ξ ζ target M hM
  exact hX u hu b hb hbH _ (mixedSourceWeightBound Q b ξ ζ)
    (mixedSourceWeightPeriodic Q b ξ ζ) target M hM

end LambertDigits.Partial
