import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.PoissonMoments

/-!
# Actual countable Poisson events and elementary tail inequalities

Event mass is the sum of the literal normalized Poisson weights over the
specified subset of natural numbers. Markov, variance and exponential
bounds are proved by pointwise domination of these convergent sums.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open LambertDigits.Digits.Foundation.PoissonCells
open scoped Classical

noncomputable section

def poissonEventMass (mu : ℝ) (E : Set ℕ) : ℝ :=
  ∑' n : ℕ, E.indicator (poissonWeight mu) n

theorem poisson_event_summable {mu : ℝ} (hmu : 0 ≤ mu) (E : Set ℕ) :
    Summable (E.indicator (poissonWeight mu)) := (hasSum_poissonWeight hmu).summable.indicator E

theorem poissonEventMass_nonneg {mu : ℝ} (hmu : 0 ≤ mu) (E : Set ℕ) :
    0 ≤ poissonEventMass mu E := by
  apply tsum_nonneg
  intro n
  by_cases hn : n ∈ E
  · simpa only [Set.indicator_of_mem hn] using poissonWeight_nonneg hmu n
  · simp only [Set.indicator_of_notMem hn, le_refl]

theorem poissonEventMass_univ {mu : ℝ} (hmu : 0 ≤ mu) :
    poissonEventMass mu Set.univ = 1 := by
  simpa only [poissonEventMass, Set.indicator_univ] using (hasSum_poissonWeight hmu).tsum_eq

theorem poissonEventMass_mono {mu : ℝ} (hmu : 0 ≤ mu) {E F : Set ℕ} (hEF : E ⊆ F) :
    poissonEventMass mu E ≤ poissonEventMass mu F := by
  apply Summable.tsum_le_tsum _ (poisson_event_summable hmu E) (poisson_event_summable hmu F)
  intro n
  by_cases hn : n ∈ E
  · simp only [Set.indicator_of_mem hn, Set.indicator_of_mem (hEF hn), le_refl]
  · rw [Set.indicator_of_notMem hn]
    by_cases hf : n ∈ F
    · simpa only [Set.indicator_of_mem hf] using poissonWeight_nonneg hmu n
    · simp only [Set.indicator_of_notMem hf, le_refl]

theorem poissonEventMass_le_one {mu : ℝ} (hmu : 0 ≤ mu) (E : Set ℕ) :
    poissonEventMass mu E ≤ 1 := by
  rw [← poissonEventMass_univ hmu]
  exact poissonEventMass_mono hmu (Set.subset_univ E)

theorem poissonEventMass_union_le {mu : ℝ} (hmu : 0 ≤ mu) (E F : Set ℕ) :
    poissonEventMass mu (E ∪ F) ≤ poissonEventMass mu E + poissonEventMass mu F := by
  rw [poissonEventMass, poissonEventMass, poissonEventMass,
    ← (poisson_event_summable hmu E).tsum_add (poisson_event_summable hmu F)]
  apply Summable.tsum_le_tsum _ (poisson_event_summable hmu (E ∪ F))
    ((poisson_event_summable hmu E).add (poisson_event_summable hmu F))
  intro n
  have hp := poissonWeight_nonneg hmu n
  by_cases he : n ∈ E <;> by_cases hf : n ∈ F <;> simp [Set.indicator, he, hf, hp]

theorem poisson_event_markov {mu : ℝ} (hmu : 0 ≤ mu) (E : Set ℕ)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hs : Summable (fun n => poissonWeight mu n * f n))
    {a : ℝ} (ha : 0 < a) (hE : ∀ n ∈ E, a ≤ f n) :
    poissonEventMass mu E ≤ (∑' n, poissonWeight mu n * f n) / a := by
  apply (le_div_iff₀ ha).mpr
  rw [poissonEventMass, ← tsum_mul_right]
  apply Summable.tsum_le_tsum _ ((poisson_event_summable hmu E).mul_right a) hs
  intro n
  by_cases hn : n ∈ E
  · rw [Set.indicator_of_mem hn]
    exact mul_le_mul_of_nonneg_left (hE n hn) (poissonWeight_nonneg hmu n)
  · rw [Set.indicator_of_notMem hn, zero_mul]
    exact mul_nonneg (poissonWeight_nonneg hmu n) (hf n)

theorem poisson_event_exponential_bound {mu : ℝ} (hmu : 0 ≤ mu)
    (E : Set ℕ) (t a : ℝ) (hE : ∀ n ∈ E, a ≤ t * ((n : ℝ) - mu)) :
    poissonEventMass mu E ≤ Real.exp (mu * (Real.exp t - 1 - t) - a) := by
  have hs := hasSum_poisson_centered_exponential mu t
  have h := poisson_event_markov hmu E (fun n => Real.exp (t * ((n : ℝ) - mu)))
    (fun n => (Real.exp_pos _).le) hs.summable (Real.exp_pos a)
    (fun n hn => Real.exp_le_exp.mpr (hE n hn))
  rw [hs.tsum_eq, ← Real.exp_sub] at h
  exact h

theorem poisson_event_variance_bound {mu : ℝ} (hmu : 0 ≤ mu)
    (E : Set ℕ) {a : ℝ} (ha : 0 < a) (hE : ∀ n ∈ E, a ≤ |(n : ℝ) - mu|) :
    poissonEventMass mu E ≤ mu / a^2 := by
  have hs : HasSum (fun n => poissonWeight mu n * ((n : ℝ) - mu)^2) mu := by
    simpa only [mul_comm] using hasSum_poisson_variance hmu
  have h := poisson_event_markov hmu E (fun n => ((n : ℝ) - mu)^2)
    (fun n => sq_nonneg _) hs.summable (sq_pos_of_pos ha) (by
      intro n hn
      have hh := (sq_le_sq₀ ha.le (abs_nonneg _)).mpr (hE n hn)
      simpa only [sq_abs] using hh)
  simpa only [hs.tsum_eq] using h

theorem poisson_lower_tail_variance {mu : ℝ} (hmu : 0 ≤ mu)
    {a : ℝ} (ha : 0 < a) :
    poissonEventMass mu {n | (n : ℝ) ≤ mu - a} ≤ mu / a^2 := by
  apply poisson_event_variance_bound hmu _ ha
  intro n hn
  have hh : a ≤ mu - (n : ℝ) := by
    have hn' : (n : ℝ) ≤ mu - a := hn
    linarith
  calc
    _ ≤ mu - (n : ℝ) := hh
    _ ≤ |mu - (n : ℝ)| := le_abs_self _
    _ = _ := abs_sub_comm _ _

theorem poisson_three_sigma_lower_tail {mu : ℝ} (hmu : 0 < mu) :
    poissonEventMass mu {n | (n : ℝ) ≤ mu - 3 * Real.sqrt mu} ≤ 1 / 9 := by
  have h := poisson_lower_tail_variance hmu.le (show 0 < 3 * Real.sqrt mu by positivity)
  have he : mu / (3 * Real.sqrt mu)^2 = (1 / 9 : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hmu.le]
    field_simp
    norm_num
  simpa only [he] using h

end
end LambertDigits.Digits.Foundation.EntropyTransfer
