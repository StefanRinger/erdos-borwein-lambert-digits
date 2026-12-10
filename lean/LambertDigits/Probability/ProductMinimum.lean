import LambertDigits.Probability.ProductSource

/-!
# The minimum finite KL divergence over product references

The factors of the minimizing product are the actual marginal image
weights of the original field. Arbitrary other product references are
compared only under actual absolute continuity; zero marginals are not
replaced across positive mass by a logarithm convention. Every divergence
is in nats.
-/
noncomputable section
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability
variable {α : Type*} [Fintype α] {k : ℕ}

/-- The actual i-th marginal weight of a finite path law. -/
def pathMarginal (P : (Fin k → α) → ℝ) (i : Fin k) : α → ℝ :=
  imageWeight P (fun x => x i)

/-- The marginal weights are normalized probability laws. -/
def pathMarginalLaw (P : Law (Fin k → α)) (i : Fin k) : Law α where
  mass := pathMarginal P.mass i
  nonneg := image_weight_nonneg P.nonneg (fun x => x i)
  sum_eq_one := by rw [pathMarginal, image_weight_sum, P.sum_eq_one]

@[simp] theorem path_marginal_law_mass (P : Law (Fin k → α)) (i : Fin k) (z : α) :
    (pathMarginalLaw P i).mass z = pathMarginal P.mass i z := rfl

/-- Positive actual path mass forces positive mass in each of its own marginals. -/
theorem path_marginal_pos (P : Law (Fin k → α)) (x : Fin k → α)
    (hx : P.mass x ≠ 0) (i : Fin k) : 0 < pathMarginal P.mass i (x i) := by
  exact (lt_of_le_of_ne (P.nonneg x) (Ne.symm hx)).trans_le
    (weight_le_image_weight P.nonneg (fun y => y i) x)

/-- Every finite law is absolutely continuous with respect to the product of its own marginals. -/
theorem path_absolute_continuous_marginal_product (P : Law (Fin k → α)) :
    absoluteContinuous P.mass (fun x => ∏ i, pathMarginal P.mass i (x i)) := by
  intro x hx
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => (path_marginal_pos P x hx i).ne')

/-- Product absolute continuity implies absolute continuity of the marginals in the correct direction. -/
theorem path_marginal_absolute_continuous (P : Law (Fin k → α)) (q : Fin k → Law α)
    (hPQ : absoluteContinuous P.mass (productLaw q).mass) (i : Fin k) :
    absoluteContinuous (pathMarginal P.mass i) (q i).mass := by
  intro z hz hqz
  apply hz
  unfold pathMarginal imageWeight
  apply Finset.sum_eq_zero
  intro x _
  split_ifs with hxz
  · by_contra hx
    have hprod : (∏ j, (q j).mass (x j)) ≠ 0 := hPQ x hx
    have hi := Finset.prod_ne_zero_iff.mp hprod i (mem_univ i)
    exact hi (by simpa only [hxz] using hqz)
  · rfl

/-- A pure coordinate function is averaged under its actual marginal. -/
theorem path_marginal_expectation (P : (Fin k → α) → ℝ) (i : Fin k) (f : α → ℝ) :
    expectation (pathMarginal P i) f = expectation P (fun x => f (x i)) :=
  image_weight_expectation P (fun x => x i) f

/-- The exact KL decomposition against an arbitrary finite reference product. -/
theorem kl_product_decomposition (P : Law (Fin k → α)) (q : Fin k → Law α)
    (hPQ : absoluteContinuous P.mass (productLaw q).mass) :
    kl P.mass (productLaw q).mass =
      kl P.mass (fun x => ∏ i, pathMarginal P.mass i (x i)) +
        ∑ i, kl (pathMarginal P.mass i) (q i).mass := by
  let M : (Fin k → α) → ℝ := fun x => ∏ i, pathMarginal P.mass i (x i)
  have hPM : absoluteContinuous P.mass M := path_absolute_continuous_marginal_product P
  have hlog (x : Fin k → α) (hx : P.mass x ≠ 0) :
      Real.log (P.mass x / (productLaw q).mass x) =
        Real.log (P.mass x / M x) +
          ∑ i, Real.log (pathMarginal P.mass i (x i) / (q i).mass (x i)) := by
    have hqprod : (∏ i, (q i).mass (x i)) ≠ 0 := hPQ x hx
    have hq (i : Fin k) : (q i).mass (x i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hqprod i (mem_univ i)
    have hm (i : Fin k) : pathMarginal P.mass i (x i) ≠ 0 :=
      (path_marginal_pos P x hx i).ne'
    have hratio (i : Fin k) :
        Real.log (pathMarginal P.mass i (x i) / (q i).mass (x i)) =
          Real.log (pathMarginal P.mass i (x i)) - Real.log ((q i).mass (x i)) :=
      Real.log_div (hm i) (hq i)
    rw [Real.log_div hx (hPQ x hx), Real.log_div hx (hPM x hx)]
    simp_rw [hratio]
    rw [Finset.sum_sub_distrib]
    dsimp only [M, product_law_mass]
    rw [Real.log_prod (fun i _ => hq i), Real.log_prod (fun i _ => hm i)]
    ring
  calc
    kl P.mass (productLaw q).mass =
        expectation P.mass (fun x => Real.log (P.mass x / M x) +
          ∑ i, Real.log (pathMarginal P.mass i (x i) / (q i).mass (x i))) := by
      unfold kl expectation
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : P.mass x = 0
      · simp only [hx, zero_mul]
      · rw [hlog x hx]
    _ = kl P.mass M + ∑ i, expectation P.mass
        (fun x => Real.log (pathMarginal P.mass i (x i) / (q i).mass (x i))) := by
      rw [expectation_add, expectation_sum]
      rfl
    _ = kl P.mass M + ∑ i, kl (pathMarginal P.mass i) (q i).mass := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact (path_marginal_expectation P.mass i
        (fun z => Real.log (pathMarginal P.mass i z / (q i).mass z))).symm

/-- The sum of extra marginal KL costs is nonnegative. -/
theorem kl_product_additional_cost_nonneg (P : Law (Fin k → α)) (q : Fin k → Law α)
    (hPQ : absoluteContinuous P.mass (productLaw q).mass) :
    0 ≤ ∑ i, kl (pathMarginal P.mass i) (q i).mass := by
  apply Finset.sum_nonneg
  intro i _
  exact kl_nonneg (pathMarginalLaw P i).nonneg (q i).nonneg
    (pathMarginalLaw P i).sum_eq_one (q i).sum_eq_one
    (path_marginal_absolute_continuous P q hPQ i)

/-- The product of actual marginals minimizes finite product KL. -/
theorem kl_product_minimum (P : Law (Fin k → α)) (q : Fin k → Law α)
    (hPQ : absoluteContinuous P.mass (productLaw q).mass) :
    kl P.mass (fun x => ∏ i, pathMarginal P.mass i (x i)) ≤
      kl P.mass (productLaw q).mass := by
  rw [kl_product_decomposition P q hPQ]
  exact le_add_of_nonneg_right (kl_product_additional_cost_nonneg P q hPQ)

/-- The equivalent input through positive reference coordinates on the P support. -/
theorem kl_product_minimum_of_coordinates (P : Law (Fin k → α)) (q : Fin k → Law α)
    (hPQ : ∀ x, P.mass x ≠ 0 → ∀ i, (q i).mass (x i) ≠ 0) :
    kl P.mass (fun x => ∏ i, pathMarginal P.mass i (x i)) ≤
      kl P.mass (productLaw q).mass := by
  apply kl_product_minimum P q
  intro x hx
  change (∏ i, (q i).mass (x i)) ≠ 0
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hPQ x hx i)

/-- The minimum is an actually admissible product, including zero marginals. -/
theorem kl_product_minimum_attains (P : Law (Fin k → α)) :
    absoluteContinuous P.mass (productLaw (pathMarginalLaw P)).mass ∧
    ∀ q : Fin k → Law α,
      absoluteContinuous P.mass (productLaw q).mass →
      kl P.mass (productLaw (pathMarginalLaw P)).mass ≤
        kl P.mass (productLaw q).mass := by
  refine ⟨path_absolute_continuous_marginal_product P, ?_⟩
  intro q hq
  exact kl_product_minimum P q hq

#print axioms path_absolute_continuous_marginal_product
#print axioms path_marginal_absolute_continuous
#print axioms kl_product_decomposition
#print axioms kl_product_minimum
#print axioms kl_product_minimum_attains
end LambertDigits.Probability
