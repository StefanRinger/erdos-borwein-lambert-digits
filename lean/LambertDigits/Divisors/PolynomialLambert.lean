import LambertDigits.Pisot.Transfer.LambertIdentity

/-! # Polynomially bounded signed Lambert series

The divisor reindexing proof is copied from `LambertDigits.Pisot.Transfer.LambertIdentity`,
with an arbitrary natural polynomial exponent in place of its linear
bound. The geometric row is the existing positive-index geometric series.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Divisors

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- `thm:pisot-large-divisors`: the actual positive-index signed Lambert value. -/
def lambertValue (β : ℝ) (c : ℕ → ℤ) : ℝ :=
  ∑' a : ℕ+, (c (a : ℕ) : ℝ) / (β ^ (a : ℕ) - 1)

/-- `thm:pisot-large-divisors`: the reciprocal base is strictly contractive. -/
private theorem norm_inv_lt_one {β : ℝ} (hβ : 1 < β) : ‖β⁻¹‖ < 1 := by
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
  exact inv_lt_one_of_one_lt₀ hβ

/-- `thm:pisot-large-divisors`: polynomial growth gives absolute convergence
of the genuine two-variable Lambert series. -/
theorem summable_lambert_product {β : ℝ} (hβ : 1 < β)
    {c : ℕ → ℤ} {C : ℝ} {e : ℕ}
    (hbound : ∀ n : ℕ, 0 < n → |(c n : ℝ)| ≤ C * (n : ℝ) ^ e) :
    Summable (fun z : ℕ+ × ℕ+ =>
      (c (z.2 : ℕ) : ℝ) * (β⁻¹) ^ ((z.1 : ℕ) * (z.2 : ℕ))) := by
  have hs := (summable_prod_mul_pow (𝕜 := ℝ) e (norm_inv_lt_one hβ)).mul_left C
  apply hs.of_norm_bounded
  intro z
  simp only [norm_mul, Real.norm_eq_abs, abs_pow,
    abs_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ β))]
  calc
    _ ≤ (C * ((z.2 : ℕ) : ℝ) ^ e) *
        (β⁻¹) ^ ((z.1 : ℕ) * (z.2 : ℕ)) :=
      mul_le_mul_of_nonneg_right (hbound _ z.2.pos) (by positivity)
    _ = _ := by ring

/-- `thm:pisot-large-divisors`: exact divisor-antidiagonal reindexing,
including the divisor one, under a fixed polynomial coefficient bound. -/
theorem tsum_lambert_product_eq_divisor {β : ℝ} (hβ : 1 < β)
    {c : ℕ → ℤ} {C : ℝ} {e : ℕ}
    (hbound : ∀ n : ℕ, 0 < n → |(c n : ℝ)| ≤ C * (n : ℝ) ^ e) :
    (∑' z : ℕ+ × ℕ+, (c (z.2 : ℕ) : ℝ) *
      (β⁻¹) ^ ((z.1 : ℕ) * (z.2 : ℕ))) =
        ∑' n : ℕ+, (LambertDigits.Pisot.Geometry.fullDivisorSum c (n : ℕ) : ℝ) * (β⁻¹) ^ (n : ℕ) := by
  let F : ℕ+ × ℕ+ → ℝ := fun z =>
    (c (z.2 : ℕ) : ℝ) * (β⁻¹) ^ ((z.1 : ℕ) * (z.2 : ℕ))
  have hs : Summable F := summable_lambert_product hβ hbound
  have hσ : Summable (fun z => F (sigmaAntidiagonalEquivProd z)) :=
    hs.comp_injective sigmaAntidiagonalEquivProd.injective
  change (∑' z, F z) = _
  rw [← sigmaAntidiagonalEquivProd.tsum_eq, hσ.tsum_sigma]
  apply tsum_congr
  intro n
  simp only [F, sigmaAntidiagonalEquivProd, Equiv.coe_fn_mk,
    divisorsAntidiagonalFactors, PNat.mk_coe, tsum_fintype, Finset.univ_eq_attach,
    LambertDigits.Pisot.Geometry.fullDivisorSum, Int.cast_sum, Finset.sum_mul]
  rw [(n : ℕ).divisorsAntidiagonal.sum_attach
    (fun z : ℕ × ℕ => (c z.2 : ℝ) * (β⁻¹) ^ (z.1 * z.2)),
    Nat.sum_divisorsAntidiagonal' (fun i j => (c j : ℝ) * (β⁻¹) ^ (i * j))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hi)]

/-- `thm:pisot-large-divisors`: each geometric row has its literal Lambert denominator. -/
theorem tsum_lambert_row {β : ℝ} (hβ : 1 < β) (c : ℕ → ℤ) (a : ℕ+) :
    (∑' b : ℕ+, (c (a : ℕ) : ℝ) *
      (β⁻¹) ^ ((b : ℕ) * (a : ℕ))) = (c (a : ℕ) : ℝ) / (β ^ (a : ℕ) - 1) := by
  calc
    _ = (c (a : ℕ) : ℝ) * ∑' b : ℕ+, 1 / (β ^ (a : ℕ)) ^ (b : ℕ) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro b
      simp only [one_div, inv_pow, ← pow_mul, Nat.mul_comm (a : ℕ) (b : ℕ)]
    _ = _ := by
      rw [LambertDigits.Pisot.Transfer.tsum_inv_pow_pnat (one_lt_pow₀ hβ a.pos.ne')]
      exact mul_one_div _ _

/-- `thm:pisot-large-divisors`: the signed Lambert series is genuinely summable. -/
theorem summable_lambertValue_terms {β : ℝ} (hβ : 1 < β)
    {c : ℕ → ℤ} {C : ℝ} {e : ℕ}
    (hbound : ∀ n : ℕ, 0 < n → |(c n : ℝ)| ≤ C * (n : ℝ) ^ e) :
    Summable (fun a : ℕ+ => (c (a : ℕ) : ℝ) / (β ^ (a : ℕ) - 1)) := by
  have hs := summable_lambert_product hβ hbound
  exact hs.prod_symm.prod.congr (fun a => tsum_lambert_row hβ c a)

/-- `thm:pisot-large-divisors`: absolute convergence of the signed Lambert series. -/
theorem summable_abs_lambertValue_terms {β : ℝ} (hβ : 1 < β)
    {c : ℕ → ℤ} {C : ℝ} {e : ℕ}
    (hbound : ∀ n : ℕ, 0 < n → |(c n : ℝ)| ≤ C * (n : ℝ) ^ e) :
    Summable (fun a : ℕ+ => |(c (a : ℕ) : ℝ) / (β ^ (a : ℕ) - 1)|) := by
  simpa only [Real.norm_eq_abs] using (summable_lambertValue_terms hβ hbound).norm

/-- `thm:pisot-large-divisors`: polynomial growth identifies the full divisor
power series with the actual signed Lambert value. -/
theorem betaSeries_fullDivisorSum_eq_lambertValue {β : ℝ} (hβ : 1 < β)
    {c : ℕ → ℤ} {C : ℝ} {e : ℕ}
    (hbound : ∀ n : ℕ, 0 < n → |(c n : ℝ)| ≤ C * (n : ℝ) ^ e) :
    LambertDigits.Pisot.Geometry.betaSeries β (LambertDigits.Pisot.Geometry.fullDivisorSum c) = lambertValue β c := by
  have hs := summable_lambert_product hβ hbound
  calc
    _ = ∑' n : ℕ+, (LambertDigits.Pisot.Geometry.fullDivisorSum c (n : ℕ) : ℝ) * (β⁻¹) ^ (n : ℕ) := by
      simp only [LambertDigits.Pisot.Geometry.betaSeries, div_eq_mul_inv, inv_pow]
    _ = ∑' z : ℕ+ × ℕ+, (c (z.2 : ℕ) : ℝ) *
        (β⁻¹) ^ ((z.1 : ℕ) * (z.2 : ℕ)) :=
      (tsum_lambert_product_eq_divisor hβ hbound).symm
    _ = ∑' b : ℕ+, ∑' a : ℕ+, (c (a : ℕ) : ℝ) *
        (β⁻¹) ^ ((b : ℕ) * (a : ℕ)) := hs.tsum_prod
    _ = ∑' a : ℕ+, ∑' b : ℕ+, (c (a : ℕ) : ℝ) *
        (β⁻¹) ^ ((b : ℕ) * (a : ℕ)) := hs.tsum_comm.symm
    _ = _ := tsum_congr (tsum_lambert_row hβ c)

#print axioms norm_inv_lt_one
#print axioms summable_lambert_product
#print axioms tsum_lambert_product_eq_divisor
#print axioms tsum_lambert_row
#print axioms summable_lambertValue_terms
#print axioms summable_abs_lambertValue_terms
#print axioms betaSeries_fullDivisorSum_eq_lambertValue

end LambertDigits.Divisors
