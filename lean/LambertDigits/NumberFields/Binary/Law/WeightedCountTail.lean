import LambertDigits.NumberFields.Binary.Law.WeightedCount
import LambertDigits.Arithmetic.Model.PoissonMoment

/-! # Exact exponential moments and tails of the full weighted count -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution LambertDigits.Arithmetic.Model.PaperParameter
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary.Law.WeightedCount
variable {ι : Type} [Fintype ι]
set_option backward.isDefEq.respectTransparency false

/-- The actual one-coordinate generating function, for every real base. -/
theorem poisson_power_hasSum (μ b : ℝ) :
    HasSum (fun n : ℕ => poissonMass μ n * b^n) (Real.exp (μ * (b - 1))) := by
  have h : HasSum (fun n : ℕ => (b * μ)^n / (n.factorial : ℝ))
      (Real.exp (b * μ)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (b * μ)
  have hm := h.mul_left (Real.exp (-μ))
  have he : Real.exp (-μ) * Real.exp (b * μ) = Real.exp (μ * (b - 1)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he] at hm
  apply hm.congr
  intro S
  apply sum_congr rfl
  intro n _
  dsimp only
  unfold poissonMass
  rw [mul_pow]
  ring

/-- The full source exponential moment includes every actual integer weight. -/
theorem two_pow_hasSum (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    HasSum (fun x : ι → ℕ =>
      (productLaw (fun i => poissonDistribution (μ i) (hμ i))).mass x *
        (2 : ℝ)^(count w x))
      (Real.exp (∑ i, μ i * ((2 : ℝ)^(w i) - 1))) := by
  have hs := general_product_has_sum
    (fun i n => poissonMass (μ i) n * ((2 : ℝ)^(w i))^n)
    (fun i => Real.exp (μ i * ((2 : ℝ)^(w i) - 1)))
    (fun i => poisson_power_hasSum (μ i) ((2 : ℝ)^(w i)))
    (fun i n => mul_nonneg (poisson_mass_nonneg (hμ i) n) (by positivity))
  rw [← Real.exp_sum] at hs
  convert hs using 1
  funext x
  simp only [product_law_mass, poissonDistribution, count, Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum]
  simp only [pow_mul]

/-- A closed exponential upper-tail bound for the actual weighted count law. -/
theorem tail_le (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (cut : ℕ) :
    (law w μ hμ).eventMass (fun n => cut < n) ≤
      Real.exp (∑ i, μ i * ((2 : ℝ)^(w i) - 1)) / (2 : ℝ)^cut := by
  let p := productLaw (fun i => poissonDistribution (μ i) (hμ i))
  change (p.image (count w)).eventMass _ ≤ _
  rw [event_mass_image]
  have hs := (two_pow_hasSum w μ hμ).div_const ((2 : ℝ)^cut)
  apply ((p.event_summable (fun x => cut < count w x)).tsum_le_tsum ?_ hs.summable).trans_eq hs.tsum_eq
  intro x
  by_cases hx : cut < count w x
  · rw [if_pos hx]
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2^cut)).mpr
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hx.le) (p.nonneg x)
  · rw [if_neg hx]
    exact div_nonneg (mul_nonneg (p.nonneg x) (by positivity)) (by positivity)

/-- A fixed weight bound transfers the scalar-count tail at a scaled cutoff. -/
theorem tail_scaled_le (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    {W : ℕ} (hW : ∀ i, w i ≤ W) (cut : ℕ) :
    (law w μ hμ).eventMass (fun n => W * cut < n) ≤
      Real.exp (∑ i, μ i) / (2 : ℝ)^cut := by
  let p := productLaw (fun i => poissonDistribution (μ i) (hμ i))
  have hdom (x : ι → ℕ) : count w x ≤ W * count (fun _ : ι => 1) x := by
    unfold count
    simp only [one_mul, Finset.mul_sum]
    exact sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (hW i))
  have hmass : (law w μ hμ).eventMass (fun n => W * cut < n) ≤
      (law (fun _ : ι => 1) μ hμ).eventMass (fun n => cut < n) := by
    change (p.image (count w)).eventMass _ ≤ (p.image (count (fun _ : ι => 1))).eventMass _
    rw [event_mass_image, event_mass_image]
    apply event_mass_mono
    intro x hx
    by_contra hn
    have hc : count (fun _ : ι => 1) x ≤ cut := by omega
    exact (not_lt_of_ge ((hdom x).trans (Nat.mul_le_mul_left W hc))) hx
  apply hmass.trans
  simpa only [pow_one, show (2 : ℝ) - 1 = 1 by norm_num, mul_one] using
    tail_le (fun _ : ι => 1) μ hμ cut

#print axioms two_pow_hasSum
#print axioms tail_le
#print axioms tail_scaled_le
end LambertDigits.NumberFields.Binary.Law.WeightedCount
