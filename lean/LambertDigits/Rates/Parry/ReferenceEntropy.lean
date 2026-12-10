import LambertDigits.Rates.Pinsker
import LambertDigits.Probability.ProductMinimum
import LambertDigits.Probability.UniformDistribution

/-! # Finite relative entropy against Gibbs and dominated product references

These are finite information-theoretic estimates for reference blocks.
All reference laws and their support conditions remain literal finite laws.
-/
noncomputable section
open scoped BigOperators Classical
open Finset Real LambertDigits.Probability LambertDigits.Averages
namespace LambertDigits.Rates.Parry

/-- Changing a reference by a pointwise upper density factor costs at most
the logarithm of that factor. -/
theorem kl_reference_domination {α : Type*} [Fintype α]
    (p q r : Law α) {K : ℝ} (hK : 0 < K)
    (hpq : absoluteContinuous p.mass q.mass)
    (hqr : ∀ a, q.mass a ≤ K * r.mass a) :
    kl p.mass r.mass ≤ kl p.mass q.mass + log K := by
  have hpr : absoluteContinuous p.mass r.mass := by
    intro a ha hr
    have hq := hqr a
    rw [hr,mul_zero] at hq
    exact hpq a ha (le_antisymm hq (q.nonneg a))
  rw [kl_eq_sum_log_sub hpr,kl_eq_sum_log_sub hpq]
  have hterm (a : α) :
      p.mass a * (log (p.mass a)-log (r.mass a)) ≤
        p.mass a * (log (p.mass a)-log (q.mass a)) + p.mass a * log K := by
    by_cases ha : p.mass a = 0
    · simp [ha]
    have hqa : 0 < q.mass a := lt_of_le_of_ne (q.nonneg a) (Ne.symm (hpq a ha))
    have hra : 0 < r.mass a := lt_of_le_of_ne (r.nonneg a) (Ne.symm (hpr a ha))
    have hl := log_le_log hqa (hqr a)
    rw [log_mul hK.ne' hra.ne'] at hl
    nlinarith [mul_le_mul_of_nonneg_left hl (p.nonneg a)]
  have hh := sum_le_sum (fun a (_ : a∈(univ : Finset α)) => hterm a)
  simpa only [sum_add_distrib,←sum_mul,p.sum_eq_one,one_mul] using hh

/-- Marginal relative entropies are bounded by the relative entropy of the
joint law against the actual product reference. -/
theorem sum_marginal_kl_le_product {α : Type*} [Fintype α] {n : ℕ}
    (P : Law (Fin n → α)) (q : Fin n → Law α)
    (hPQ : absoluteContinuous P.mass (productLaw q).mass) :
    (∑ i, kl (pathMarginal P.mass i) (q i).mass) ≤
      kl P.mass (productLaw q).mass := by
  rw [kl_product_decomposition P q hPQ]
  have h := kl_nonneg P.nonneg (productLaw (pathMarginalLaw P)).nonneg
    P.sum_eq_one (productLaw (pathMarginalLaw P)).sum_eq_one
    (path_absolute_continuous_marginal_product P)
  exact le_add_of_nonneg_left h

/-- Projection to a block tuple, domination by a reference product and
the entropy chain rule combine without independence of the source. -/
theorem blocks_kl_le {Ω α : Type*} [Fintype Ω] [Fintype α] {n : ℕ}
    (p μ : Law Ω) (f : Ω → (Fin n → α)) (q : Fin n → Law α)
    {K : ℝ} (hK : 0 < K) (hpμ : absoluteContinuous p.mass μ.mass)
    (hmix : ∀ x, (imageLaw μ f).mass x ≤ K * (productLaw q).mass x) :
    (∑ i, kl (pathMarginal (imageLaw p f).mass i) (q i).mass) ≤
      kl p.mass μ.mass + log K := by
  classical
  have hac : absoluteContinuous (imageLaw p f).mass (imageLaw μ f).mass :=
    image_weight_absolute_continuous p.nonneg μ.nonneg hpμ f
  have hacprod : absoluteContinuous (imageLaw p f).mass (productLaw q).mass := by
    intro x hx hz
    have hbound := hmix x
    rw [hz,mul_zero] at hbound
    exact hac x hx (le_antisymm hbound ((imageLaw μ f).nonneg x))
  exact (sum_marginal_kl_le_product (imageLaw p f) q hacprod).trans
    ((kl_reference_domination (imageLaw p f) (imageLaw μ f) (productLaw q) hK hac hmix).trans
      (add_le_add (kl_data_processing p.nonneg μ.nonneg hpμ f) le_rfl))

/-- Gibbs lower bounds turn Shannon entropy in bits into a KL budget. -/
theorem kl_le_gibbs_entropy {α : Type*} [Fintype α]
    (p q : Law α) {h : ℝ}
    (hg : ∀ a, p.mass a ≠ 0 → exp (-h) ≤ q.mass a) :
    kl p.mass q.mass ≤ h - log 2 * finiteEntropy p.mass := by
  have hac : absoluteContinuous p.mass q.mass := by
    intro a ha
    exact ne_of_gt ((exp_pos _).trans_le (hg a ha))
  rw [kl_eq_sum_log_sub hac]
  have hterm (a : α) : p.mass a*(log (p.mass a)-log (q.mass a)) ≤
      p.mass a*log (p.mass a)+p.mass a*h := by
    by_cases ha : p.mass a=0
    · simp [ha]
    have hl := log_le_log (exp_pos (-h)) (hg a ha)
    rw [log_exp] at hl
    nlinarith [mul_le_mul_of_nonneg_left hl (p.nonneg a)]
  have hs := sum_le_sum (fun a (_ : a∈(univ : Finset α)) => hterm a)
  rw [sum_add_distrib,←sum_mul,p.sum_eq_one,one_mul] at hs
  have he : log 2 * finiteEntropy p.mass = -(∑ a, p.mass a*log (p.mass a)) := by
    unfold finiteEntropy
    rw [mul_div_cancel₀ _ (by positivity : log (2:ℝ)≠0)]
    simp only [negMulLog,neg_mul,←sum_neg_distrib]
  rw [he]
  linarith

end LambertDigits.Rates.Parry
