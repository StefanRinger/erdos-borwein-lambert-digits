import LambertDigits.Probability.MassBridge
import Mathlib.Probability.Moments.SubGaussian

/-!
# Sharp finite entropic variation

The centered Hoeffding estimate is applied to the actual finite reference law.
It yields the sharp quadratic estimate for the entropy frame and word estimates, with natural-log relative entropy and no positivity requirement
on unused reference atoms.
-/

noncomputable section
open scoped BigOperators Classical
open Finset Real MeasureTheory ProbabilityTheory LambertDigits.Probability

namespace LambertDigits.Rates

/-- Hoeffding's bound for a finite law and an observable in `[0,1]`. -/
theorem finite_centered_mgf_le {α : Type*} [Fintype α]
    (q : Law α) (f : α → ℝ) (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    (∑ a, q.mass a * exp (t * (f a - expectation q.mass f))) ≤ exp (t ^ 2 / 8) := by
  letI : MeasurableSpace α := ⊤
  have hg := hasSubgaussianMGF_of_mem_Icc (μ := massOfLaw q)
    (measurable_of_finite f).aemeasurable (ae_of_all _ hf)
  have ht := hg.mgf_le t
  rw [mgf, integral_mass_of_law q f, integral_mass_of_law] at ht
  simp only [expectation, sub_zero, nnnorm_one, NNReal.coe_pow,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at ht
  convert ht using 1 <;> congr 1 <;> ring

/-- Finite expectations of `[0,1]` observables satisfy the sharp squared
Pinsker bound. The parameter in the variational principle may have either sign. -/
theorem sharp_expectation_sq_le_kl {α : Type*} [Fintype α]
    (p q : Law α) (hpq : absoluteContinuous p.mass q.mass)
    (f : α → ℝ) (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) :
    2 * (expectation p.mass f - expectation q.mass f) ^ 2 ≤ kl p.mass q.mass := by
  let R := expectation p.mass f - expectation q.mass f
  let t := 4 * R
  have hg := finite_centered_mgf_le q f hf t
  have hpos : 0 < ∑ a, q.mass a * exp (t * (f a - expectation q.mass f)) := by
    have hex : ∃ a, 0 < q.mass a := by
      by_contra! hh
      have hz : ∑ a, q.mass a = 0 :=
        sum_eq_zero fun a _ => le_antisymm (hh a) (q.nonneg a)
      linarith [q.sum_eq_one]
    obtain ⟨a, ha⟩ := hex
    exact (mul_pos ha (exp_pos _)).trans_le
      (single_le_sum (fun b _ => mul_nonneg (q.nonneg b) (exp_pos _).le) (mem_univ a))
  have hl := log_le_log hpos hg
  rw [log_exp] at hl
  have hv := kl_variation p.nonneg q.nonneg p.sum_eq_one q.sum_eq_one hpq
    (fun a => t * (f a - expectation q.mass f))
  have he : expectation p.mass (fun a => t * (f a - expectation q.mass f)) = t * R := by
    rw [expectation_const_mul, expectation_sub, expectation_constant]
  rw [he] at hv
  dsimp [t, R] at hv hl
  nlinarith

/-- The sharp binary projection of finite relative entropy. -/
theorem sharp_event_sq_le_kl {α : Type*} [Fintype α]
    (p q : Law α) (hpq : absoluteContinuous p.mass q.mass) (A : Finset α) :
    2 * ((∑ a ∈ A, p.mass a) - ∑ a ∈ A, q.mass a) ^ 2 ≤ kl p.mass q.mass := by
  have h := sharp_expectation_sq_le_kl p q hpq
    (fun a => if a ∈ A then 1 else 0) (by intro a; split_ifs <;> norm_num)
  simpa [expectation, mul_ite, sum_ite_mem] using h

#print axioms finite_centered_mgf_le
#print axioms sharp_expectation_sq_le_kl
#print axioms sharp_event_sq_le_kl

end LambertDigits.Rates
