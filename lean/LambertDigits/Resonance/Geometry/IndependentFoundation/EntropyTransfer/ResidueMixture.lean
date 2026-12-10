import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.FiniteMixture
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.EmpiricalTotalVariation

/-!
# Literal arithmetic-class mixtures

Choose a residue uniformly in `range Q`, then choose an integer uniformly
in that actual residue class inside `(N,2N]`. The resulting law is compared
with the uniform law on the whole dyad. The inherited exact AP cardinality
bound is used for every bounded test, giving dimension-free total variation
at most `Q/N`. Entropy concavity is proved for these actual component laws.
The raw laws are defined also at zero scales; normalization is asserted
only with the displayed nonempty-fiber hypotheses.
-/

open Finset Real Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.EntropyTransfer

noncomputable section

def apLaw {α : Type*} [DecidableEq α] (X : ℕ → α)
    (N Q a : ℕ) (b : α) : ℝ :=
  (((Resonant.apClass N Q a).filter (fun n => X n = b)).card : ℝ) /
    (Resonant.apClass N Q a).card

def apEntropy {α : Type*} [Fintype α] [DecidableEq α]
    (X : ℕ → α) (N Q a : ℕ) : ℝ := finiteEntropy (apLaw X N Q a)

def residueMixtureLaw {α : Type*} [DecidableEq α] (X : ℕ → α)
    (N Q : ℕ) (b : α) : ℝ := (∑ a ∈ range Q, apLaw X N Q a b)/(Q : ℝ)

def residueMixtureEntropy {α : Type*} [Fintype α] [DecidableEq α]
    (X : ℕ → α) (N Q : ℕ) : ℝ := finiteEntropy (residueMixtureLaw X N Q)

def apSample (N Q a : ℕ) (hQ : 0 < Q) (hN : 2*Q ≤ N) : Sample ℕ :=
  Sample.uniformOn (Resonant.apClass N Q a) (Resonant.apClass_nonempty hQ hN)

def residueMixtureSample (N Q : ℕ) (hQ : 0 < Q) (hN : 2*Q ≤ N) :
    Sample (Σ _a : ℕ, ℕ) :=
  (prefixSample Q hQ).mixture (fun a => apSample N Q a hQ hN)

theorem apSample_law {α : Type*} [DecidableEq α] (X : ℕ → α)
    {N Q : ℕ} (a : ℕ) (hQ : 0 < Q) (hN : 2*Q ≤ N) (b : α) :
    (apSample N Q a hQ hN).law X b = apLaw X N Q a b := by
  exact Sample.uniformOn_law _ _ X b

theorem apSample_expectation (f : ℕ → ℝ)
    {N Q : ℕ} (a : ℕ) (hQ : 0 < Q) (hN : 2*Q ≤ N) :
    (apSample N Q a hQ hN).expectation f = Resonant.apMean N Q a f := by
  exact Sample.uniformOn_expectation _ _ f

theorem apSample_H {α : Type*} [Fintype α] [DecidableEq α] (X : ℕ → α)
    {N Q : ℕ} (a : ℕ) (hQ : 0 < Q) (hN : 2*Q ≤ N) :
    (apSample N Q a hQ hN).H X = apEntropy X N Q a := by
  rw [Sample.H_eq_finiteEntropy]
  unfold apEntropy
  congr 1
  funext b
  exact apSample_law X a hQ hN b

theorem residueMixtureSample_law {α : Type*} [DecidableEq α] (X : ℕ → α)
    {N Q : ℕ} (hQ : 0 < Q) (hN : 2*Q ≤ N) (b : α) :
    (residueMixtureSample N Q hQ hN).law (fun p => X p.2) b =
      residueMixtureLaw X N Q b := by
  rw [residueMixtureSample,Sample.mixture_law]
  simp only [prefixSample,apSample_law,residueMixtureLaw,← mul_sum]
  ring

theorem residueMixtureSample_expectation (f : ℕ → ℝ)
    {N Q : ℕ} (hQ : 0 < Q) (hN : 2*Q ≤ N) :
    (residueMixtureSample N Q hQ hN).expectation (fun p => f p.2) =
      (1/(Q : ℝ))*(∑ a ∈ range Q, Resonant.apMean N Q a f) := by
  rw [residueMixtureSample,Sample.mixture_expectation]
  simp only [prefixSample,apSample_expectation,← mul_sum]

theorem residueMixtureSample_H {α : Type*} [Fintype α] [DecidableEq α]
    (X : ℕ → α) {N Q : ℕ} (hQ : 0 < Q) (hN : 2*Q ≤ N) :
    (residueMixtureSample N Q hQ hN).H (fun p => X p.2) =
      residueMixtureEntropy X N Q := by
  rw [Sample.H_eq_finiteEntropy]
  unfold residueMixtureEntropy
  congr 1
  funext b
  exact residueMixtureSample_law X hQ hN b

theorem apLaw_nonneg {α : Type*} [DecidableEq α] (X : ℕ → α)
    (N Q a : ℕ) (b : α) : 0 ≤ apLaw X N Q a b := by
  unfold apLaw
  positivity

theorem residueMixtureLaw_nonneg {α : Type*} [DecidableEq α] (X : ℕ → α)
    (N Q : ℕ) (b : α) : 0 ≤ residueMixtureLaw X N Q b :=
  div_nonneg (sum_nonneg fun a _ => apLaw_nonneg X N Q a b) (Nat.cast_nonneg Q)

theorem sum_apLaw {α : Type*} [Fintype α] [DecidableEq α] (X : ℕ → α)
    {N Q : ℕ} (a : ℕ) (hQ : 0 < Q) (hN : 2*Q ≤ N) :
    ∑ b, apLaw X N Q a b = 1 := by
  simp_rw [← apSample_law X a hQ hN]
  exact Sample.sum_law_univ _ X

theorem sum_residueMixtureLaw {α : Type*} [Fintype α] [DecidableEq α]
    (X : ℕ → α) {N Q : ℕ} (hQ : 0 < Q) (hN : 2*Q ≤ N) :
    ∑ b, residueMixtureLaw X N Q b = 1 := by
  simp_rw [← residueMixtureSample_law X hQ hN]
  exact Sample.sum_law_univ _ _

theorem sum_residueMixtureLaw_mul {α : Type*} [Fintype α] [DecidableEq α]
    (X : ℕ → α) {N Q : ℕ} (hQ : 0 < Q) (hN : 2*Q ≤ N) (F : α → ℝ) :
    (∑ b, residueMixtureLaw X N Q b*F b) =
      (1/(Q : ℝ))*(∑ a ∈ range Q, Resonant.apMean N Q a (fun n => F (X n))) := by
  simp_rw [← residueMixtureSample_law X hQ hN]
  rw [← Sample.expectation_eq_sum_law_all]
  exact residueMixtureSample_expectation (fun n => F (X n)) hQ hN

/-- Actual entropy concavity for the uniform mixture of actual dyadic AP laws. -/
theorem average_apEntropy_le_residueMixtureEntropy
    {α : Type*} [Fintype α] [DecidableEq α] (X : ℕ → α)
    {N Q : ℕ} (hQ : 0 < Q) (hN : 2*Q ≤ N) :
    (∑ a ∈ range Q, apEntropy X N Q a)/(Q : ℝ) ≤
      residueMixtureEntropy X N Q := by
  have h := (prefixSample Q hQ).H_mixture_ge_average
    (fun a => apSample N Q a hQ hN) (fun p => X p.2)
  change _ ≤ (residueMixtureSample N Q hQ hN).H (fun p => X p.2) at h
  rw [residueMixtureSample_H] at h
  simpa only [prefixSample,apSample_H,← mul_sum,one_div,mul_comm,div_eq_mul_inv,mul_one] using h

theorem residueMixtureEntropy_le_log_card
    {α : Type*} [Fintype α] [DecidableEq α] (X : ℕ → α)
    {N Q : ℕ} (hQ : 0 < Q) (hN : 2*Q ≤ N) :
    residueMixtureEntropy X N Q ≤ log (Fintype.card α) := by
  rw [← residueMixtureSample_H X hQ hN]
  simpa only [card_univ] using (residueMixtureSample N Q hQ hN).H_le_log_card
    (fun p => X p.2) univ (fun _ _ => mem_univ _)

/-- All bounded tests obey the same AP boundary bound, so this TV estimate
has no dependence on the finite observable alphabet. -/
theorem finiteTV_dyadicLaw_residueMixtureLaw_le
    {α : Type*} [Fintype α] [DecidableEq α] (X : ℕ → α)
    {N Q : ℕ} (hQ : 0 < Q) (hN : 2*Q ≤ N) :
    finiteTV (dyadicLaw X N) (residueMixtureLaw X N Q) ≤ (Q : ℝ)/N := by
  have hN0 : 0 < N := by omega
  apply finiteTV_le_of_bounded_tests _ _ (sum_dyadicLaw X hN0)
    (sum_residueMixtureLaw X hQ hN)
  intro F hF0 hF1
  rw [sum_dyadicLaw_mul X hN0,sum_residueMixtureLaw_mul X hQ hN]
  exact Resonant.dyadicMean_close_uniform_apMean hN0 hQ (fun n => F (X n))
    (fun n _ => hF0 (X n)) (fun n _ => hF1 (X n))

end
end LambertDigits.Digits.Foundation.EntropyTransfer
