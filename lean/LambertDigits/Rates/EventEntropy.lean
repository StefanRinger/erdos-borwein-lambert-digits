import LambertDigits.Rates.Pinsker
import LambertDigits.Probability.Supermartingale
import LambertDigits.Probability.EntropyOptimization

/-!
# Relative entropy at a single event

The small reference mass is retained in the exponential moment. This is the
single-word entropy estimate.
It also covers reference masses zero and one and requires no interior-point
Taylor argument.
-/

noncomputable section
open scoped BigOperators Classical
open Finset Real LambertDigits.Probability LambertDigits.Averages

namespace LambertDigits.Rates

/-- A bounded observable has a relative-entropy estimate with its actual
reference mean as the variance budget. -/
theorem bounded_expectation_variation {α : Type*} [Fintype α]
    (p q : Law α) (hpq : absoluteContinuous p.mass q.mass)
    (f : α → ℝ) (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1)
    (t : ℝ) (ht : |t| ≤ 1) :
    t * (expectation p.mass f - expectation q.mass f) ≤
      kl p.mass q.mass + t ^ 2 * expectation q.mass f := by
  let g := fun a => t * (f a - expectation q.mass f) -
    t ^ 2 * 1 * expectation q.mass f
  have hg := exp_compensated_one_step q f 1 t (fun a _ => hf a) (by simpa using ht)
  have hlog : log (∑ a, q.mass a * exp (g a)) ≤ 0 := by
    apply log_nonpos
    · exact sum_nonneg fun a _ => mul_nonneg (q.nonneg a) (exp_pos _).le
    · exact hg
  have hv := kl_variation p.nonneg q.nonneg p.sum_eq_one q.sum_eq_one hpq g
  have he : expectation p.mass g =
      t * (expectation p.mass f - expectation q.mass f) -
        t ^ 2 * expectation q.mass f := by
    dsimp [g]
    rw [expectation_sub, expectation_const_mul, expectation_sub,
      expectation_constant, expectation_constant]
    ring
  rw [he] at hv
  linarith

/-- The optimized single-observable entropy bound, retaining the small
reference probability. -/
theorem bounded_expectation_kl_bound {α : Type*} [Fintype α]
    (p q : Law α) (hpq : absoluteContinuous p.mass q.mass)
    (f : α → ℝ) (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) :
    |expectation p.mass f - expectation q.mass f| ≤ kl p.mass q.mass +
      2 * sqrt (expectation q.mass f * kl p.mass q.mass) := by
  have hk := kl_nonneg p.nonneg q.nonneg p.sum_eq_one q.sum_eq_one hpq
  have hqf := expectation_nonneg q.nonneg (fun a => (hf a).1)
  have h := entropy_bound_optimized (C := 1) (R := expectation p.mass f -
    expectation q.mass f) (by norm_num) hk hqf
  simp only [one_mul] at h
  apply h
  intro t ht ht1
  have htbound : |t| ≤ 1 := by simpa [abs_of_pos ht] using ht1
  have hplus := bounded_expectation_variation p q hpq f hf t htbound
  have hminus := bounded_expectation_variation p q hpq f hf (-t) (by simpa using htbound)
  have hboth : |expectation p.mass f - expectation q.mass f| * t ≤
      kl p.mass q.mass + t ^ 2 * expectation q.mass f := by
    have habs : |t * (expectation p.mass f - expectation q.mass f)| ≤
        kl p.mass q.mass + t ^ 2 * expectation q.mass f := by
      rw [abs_le]
      constructor <;> nlinarith
    simpa only [abs_mul, abs_of_pos ht, mul_comm] using habs
  have hdiv := (le_div_iff₀ ht).2 hboth
  convert hdiv using 1 <;> field_simp <;> ring

/-- The single-event bound used for uniformity in the word length. -/
theorem event_kl_bound {α : Type*} [Fintype α]
    (p q : Law α) (hpq : absoluteContinuous p.mass q.mass) (A : Finset α) :
    |(∑ a ∈ A, p.mass a) - ∑ a ∈ A, q.mass a| ≤ kl p.mass q.mass +
      2 * sqrt ((∑ a ∈ A, q.mass a) * kl p.mass q.mass) := by
  have h := bounded_expectation_kl_bound p q hpq
    (fun a => if a ∈ A then 1 else 0) (by intro a; split_ifs <;> norm_num)
  simpa [expectation, mul_ite, sum_ite_mem] using h

/-- An individual alphabet atom with a finite KL upper budget. -/
theorem coordinate_kl_bound {α : Type*} [Fintype α]
    (p q : Law α) (hpq : absoluteContinuous p.mass q.mass)
    (a : α) {K : ℝ} (hK : kl p.mass q.mass ≤ K) :
    |p.mass a - q.mass a| ≤ K + 2 * sqrt (q.mass a * K) := by
  have h := event_kl_bound p q hpq {a}
  simp only [sum_singleton] at h
  exact h.trans (add_le_add hK (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hK (q.nonneg a))) (by norm_num)))

/-- An individual uniform atom, with a natural-log entropy budget. -/
theorem uniform_coordinate_kl_bound {α : Type*} [Fintype α] [Nonempty α]
    (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (a : α) {K : ℝ}
    (hK : log 2 * (logb 2 (Fintype.card α) - finiteEntropy p) ≤ K) :
    |p a - 1 / (Fintype.card α : ℝ)| ≤ K +
      2 * sqrt ((1 / (Fintype.card α : ℝ)) * K) := by
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  let q : Law α := ⟨fun _ => 1 / (Fintype.card α : ℝ),
    fun _ => (one_div_pos.mpr hc).le, sum_uniform⟩
  apply coordinate_kl_bound (⟨p, hp, hp1⟩ : Law α) q
    (fun _ _ => (one_div_pos.mpr hc).ne') a
  change finiteKL p (fun _ => 1 / (Fintype.card α : ℝ)) ≤ K
  rwa [finiteKL_uniform_eq_entropy_gap p hp1]

#print axioms bounded_expectation_variation
#print axioms bounded_expectation_kl_bound
#print axioms event_kl_bound
#print axioms uniform_coordinate_kl_bound

end LambertDigits.Rates
