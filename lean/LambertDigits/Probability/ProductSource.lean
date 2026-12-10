import LambertDigits.Probability.UniformDistribution

/-!
# Independent finite product sources

The product structure is evaluated exactly on full paths and on every
prefix fiber. The conditional site row uses the same marginal distribution
also on zero-mass prefixes.
-/
noncomputable section
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability

/-- The independent product of arbitrary finite site laws. -/
def productLaw {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (rho : ι → Law α) : Law (ι → α) where
  mass x := ∏ i, (rho i).mass (x i)
  nonneg x := prod_nonneg (fun i _ => (rho i).nonneg (x i))
  sum_eq_one := by
    rw [← Fintype.prod_sum]
    simp only [fun i => (rho i).sum_eq_one, prod_const_one]

@[simp] theorem product_law_mass {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (rho : ι → Law α) (x : ι → α) :
    (productLaw rho).mass x = ∏ i, (rho i).mass (x i) := rfl

/-- A product of uniform distributions is the uniform distribution on the function space. -/
theorem product_uniform_mass {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (x : ι → α) :
    (productLaw (fun _ : ι => equalLaw α)).mass x =
      (equalLaw (ι → α)).mass x := by
  simp [productLaw, equalLaw, Fintype.card_fun, one_div_pow]

/-- Exact factorization of all product functionals, without sign assumptions. -/
theorem product_expectation_factors {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (rho : ι → Law α) (f : ι → α → ℝ) :
    expectation (productLaw rho).mass (fun x => ∏ i, f i (x i)) =
      ∏ i, expectation (rho i).mass (f i) := by
  simp only [expectation, product_law_mass, ← prod_mul_distrib]
  rw [Fintype.prod_sum]

/-- A pure coordinate function has its prescribed marginal mean. -/
theorem product_expectation_coordinate {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (rho : ι → Law α) (i : ι) (f : α → ℝ) :
    expectation (productLaw rho).mass (fun x => f (x i)) =
      expectation (rho i).mass f := by
  have h := product_expectation_factors rho (fun j z => if j = i then f z else 1)
  have hf (j : ι) : expectation (rho j).mass (fun z => if j = i then f z else 1) =
      if j = i then expectation (rho i).mass f else 1 := by
    by_cases hji : j = i
    · subst j
      simp
    · simp [hji]
  simp_rw [hf] at h
  simpa only [Fintype.prod_ite_eq'] using h

/-- Factorized tests inside a fixed prefix fiber. -/
theorem product_prefix_test {α : Type*} [Fintype α] {k : ℕ}
    (rho : Fin k → Law α) (n : ℕ) (x : Fin k → α) (f : Fin k → α → ℝ) :
    expectation (productLaw rho).mass
      (fun y => if equalTo n x y then ∏ i, f i (y i) else 0) =
      ∏ i, if i.val < n then (rho i).mass (x i) * f i (x i)
        else expectation (rho i).mass (f i) := by
  have hind (y : Fin k → α) :
      (if equalTo n x y then ∏ i, f i (y i) else 0) =
        ∏ i, if i.val < n then (if x i = y i then f i (y i) else 0) else f i (y i) := by
    by_cases hp : equalTo n x y
    · rw [if_pos hp]
      symm
      apply prod_congr rfl
      intro i _
      by_cases hi : i.val < n
      · simp [hi, hp i hi]
      · simp [hi]
    · rw [if_neg hp]
      symm
      change ¬ (∀ i : Fin k, i.val < n → x i = y i) at hp
      obtain ⟨i, hi⟩ := not_forall.mp hp
      obtain ⟨hin, hneq⟩ := Classical.not_imp.mp hi
      apply prod_eq_zero (mem_univ i)
      simp [hin, hneq]
  simp_rw [hind]
  rw [product_expectation_factors rho
    (fun i z => if i.val < n then (if x i = z then f i z else 0) else f i z)]
  apply prod_congr rfl
  intro i _
  by_cases hi : i.val < n
  · simp [hi, expectation, mul_ite]
  · simp [hi]

/-- Prefix mass is exactly the product of the marginal masses already read. -/
theorem product_prefix_mass {α : Type*} [Fintype α] {k : ℕ}
    (rho : Fin k → Law α) (n : ℕ) (x : Fin k → α) :
    prefixMass (productLaw rho).mass n x =
      ∏ i, if i.val < n then (rho i).mass (x i) else 1 := by
  have h := product_prefix_test rho n x (fun _ _ => 1)
  simpa only [prod_const_one, mul_one, expectation_constant,
    prefixMass, expectation, mul_ite, mul_one, mul_zero, fun i => (rho i).sum_eq_one] using h

/-- Free later coordinates remain independent within a positive prefix fiber. -/
theorem product_conditional_expectation_coordinate {α : Type*} [Fintype α] {k : ℕ}
    (rho : Fin k → Law α) (n : ℕ) (j : Fin k) (hnj : n ≤ j.val)
    (f : α → ℝ) (x : Fin k → α)
    (hx : prefixMass (productLaw rho).mass n x ≠ 0) :
    conditionalExpectation (productLaw rho).mass n (fun y => f (y j)) x =
      expectation (rho j).mass f := by
  have h := product_prefix_test rho n x (fun i z => if i = j then f z else 1)
  have hf (i : Fin k) :
      (if i.val < n then (rho i).mass (x i) * (if i = j then f (x i) else 1)
        else expectation (rho i).mass (fun z => if i = j then f z else 1)) =
      (if i.val < n then (rho i).mass (x i) else 1) *
        (if i = j then expectation (rho j).mass f else 1) := by
    by_cases hij : i = j
    · subst i
      simp [not_lt_of_ge hnj]
    · simp [hij, expectation_constant]
  simp only [Fintype.prod_ite_eq'] at h
  simp_rw [hf] at h
  rw [prod_mul_distrib, Fintype.prod_ite_eq', ← product_prefix_mass rho n x] at h
  have hnum : (∑ y, if equalTo n x y then
      (productLaw rho).mass y * f (y j) else 0) =
        prefixMass (productLaw rho).mass n x * expectation (rho j).mass f := by
    simpa only [expectation, mul_ite, mul_zero] using h
  rw [conditionalExpectation, hnum, mul_div_cancel_left₀ _ hx]

/-- The current conditional row is always the independent marginal distribution. -/
theorem product_conditional_row {α : Type*} [Fintype α] {k : ℕ}
    (rho : Fin k → Law α) (i : Fin k) (x : Fin k → α) (z : α) :
    conditionalRow (productLaw rho).mass (fun i => (rho i).mass) i x z =
      (rho i).mass z := by
  by_cases hx : prefixMass (productLaw rho).mass i.val x = 0
  · simp only [conditionalRow, hx, if_pos, ↓reduceIte]
  · have he := conditional_expectation_row (fun j => (rho j).mass) i
      (fun _ u => if u = z then (1 : ℝ) else 0)
      (fun _ => predictable.constant i.val _) hx
    rw [product_conditional_expectation_coordinate rho i.val i le_rfl
      (fun u => if u = z then 1 else 0) x hx] at he
    simpa only [expectation, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] using he.symm

/-- Against its own independent reference, the KL budget is exactly zero. -/
theorem product_kl_zero {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (rho : ι → Law α) :
    kl (productLaw rho).mass (fun x => ∏ i, (rho i).mass (x i)) = 0 := by
  apply sum_eq_zero
  intro x _
  by_cases hx : (productLaw rho).mass x = 0
  · simp [hx]
  · change (productLaw rho).mass x * Real.log
      ((productLaw rho).mass x / (productLaw rho).mass x) = 0
    simp [hx]

#print axioms product_prefix_test
#print axioms product_conditional_row
#print axioms product_uniform_mass
end LambertDigits.Probability
