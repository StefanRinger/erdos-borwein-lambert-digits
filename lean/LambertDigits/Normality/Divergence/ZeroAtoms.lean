import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.BernoulliPoisson
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.RegularityCounting

/-!
# The printed atom constant on the resonant active window

The existing odds comparison gives the constant two once the prime-square
tail is at most one eighth. No Fourier inversion or new probability axiom
is needed, and the weaker constant six is not identified with two.
-/

noncomputable section
open Finset LambertDigits.Digits.Foundation.Resonant
open scoped BigOperators Classical

namespace LambertDigits.Normality.Divergence

/-- Paper: zero:local, a finite Bernoulli atom bound
with the exact printed constant two and an explicit square-mass condition.
-/
theorem bernoulliAtom_le_two_div_sqrt (q : ℕ → ℝ) (P : Finset ℕ)
    (hq : ∀ p ∈ P, 0 ≤ q p ∧ q p ≤ 1 / 2)
    (hsq : (∑ p ∈ P, (q p)^2) ≤ 1 / 8) {A : ℝ} (hA : 4 ≤ A)
    (hmean : A / 2 ≤ bernoulliMean q P) (k : ℕ) :
    bernoulliLawAtom q P k ≤ 2 / Real.sqrt A := by
  have hb := bernoulliOddsMean_bounds q P hq
  have hν : 2 ≤ bernoulliOddsMean q P := by linarith [hb.1]
  have hdiff : bernoulliOddsMean q P - bernoulliMean q P ≤ 1 / 4 := by
    linarith [hb.2]
  have hlog : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    norm_num at h ⊢
    exact h
  have he : Real.exp (bernoulliOddsMean q P - bernoulliMean q P) ≤ 4 / 3 := by
    calc
      _ ≤ Real.exp (Real.log (4 / 3)) := Real.exp_le_exp.mpr (hdiff.trans hlog)
      _ = _ := Real.exp_log (by norm_num)
  have hp := poissonWeight_le_inv_sqrt hν k
  have hν0 : 0 < bernoulliOddsMean q P := by linarith
  have hA0 : 0 < A := by linarith
  have hsqrt : Real.sqrt A ≤ (3 / 2 : ℝ) * Real.sqrt (bernoulliOddsMean q P) := by
    have hsqν := Real.sq_sqrt hν0.le
    have hsqA := Real.sq_sqrt hA0.le
    have hrν := Real.sqrt_nonneg (bernoulliOddsMean q P)
    have hrA := Real.sqrt_nonneg A
    nlinarith [hb.1]
  calc
    _ ≤ Real.exp (bernoulliOddsMean q P - bernoulliMean q P) *
        LambertDigits.Digits.Foundation.PoissonCells.poissonWeight (bernoulliOddsMean q P) k :=
      bernoulliLawAtom_le_poisson q P
        (fun p hp => ⟨(hq p hp).1, by linarith [(hq p hp).2]⟩) k
    _ ≤ (4 / 3 : ℝ) * (1 / Real.sqrt (bernoulliOddsMean q P)) :=
      mul_le_mul he hp
        (LambertDigits.Digits.Foundation.PoissonCells.poissonWeight_pos hν0 k).le (by norm_num)
    _ ≤ _ := by
      have hrootν := Real.sqrt_pos.mpr hν0
      have hrootA := Real.sqrt_pos.mpr hA0
      apply (le_div_iff₀ hrootA).mpr
      rw [show (4 / 3 : ℝ) * (1 / Real.sqrt (bernoulliOddsMean q P)) * Real.sqrt A =
        ((4 / 3 : ℝ) * Real.sqrt A) / Real.sqrt (bernoulliOddsMean q P) by ring]
      apply (div_le_iff₀ hrootν).mpr
      nlinarith

/-- Paper: zero:local, every active subset of a prime
window beginning above eight has the printed atom bound.
-/
theorem activePrimeAtom_le_two_div_sqrt {P : Finset ℕ} {w z : ℕ}
    (hw : 8 ≤ w) (hP : P ⊆ middleWindow w z)
    {A : ℝ} (hA : 4 ≤ A)
    (hmean : A / 2 ≤ ∑ p ∈ P, (p : ℝ)⁻¹) (k : ℕ) :
    bernoulliAtom P k ≤ 2 / Real.sqrt A := by
  have hq : ∀ p ∈ P, 0 ≤ (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ ≤ 1 / 2 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (mem_filter.mp (hP hp)).2.two_le
    refine ⟨by positivity, ?_⟩
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp2
  have hsq : (∑ p ∈ P, ((p : ℝ)⁻¹)^2) ≤ 1 / 8 := by
    calc
      _ ≤ ∑ p ∈ middleWindow w z, ((p : ℝ)⁻¹)^2 :=
        sum_le_sum_of_subset_of_nonneg hP (fun p _ _ => sq_nonneg _)
      _ ≤ 1 / (w : ℝ) := by
        simpa only [one_div, inv_pow] using
          prime_square_tail_le (T := w) (z := z) (by omega)
      _ ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hw)
  exact bernoulliAtom_le_two_div_sqrt (fun p => (p : ℝ)⁻¹) P hq hsq hA hmean k

#check bernoulliAtom_le_two_div_sqrt
#check activePrimeAtom_le_two_div_sqrt
#print axioms bernoulliAtom_le_two_div_sqrt
#print axioms activePrimeAtom_le_two_div_sqrt

end LambertDigits.Normality.Divergence
