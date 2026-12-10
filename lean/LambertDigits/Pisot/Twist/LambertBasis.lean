import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Absolutely convergent Lambert series with two bounded weights

The two weights are kept separate until the actual divisor-antidiagonal
reindexing. Every infinite sum below starts at one.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Pisot.Twist

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def lambertConvolution (c g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ a ∈ n.divisors, c a * g (n / a)

theorem lambertConvolution_abs_le (c g : ℕ → ℤ)
    (hc : ∀ n, |(c n : ℝ)| ≤ 1) (hg : ∀ n, |(g n : ℝ)| ≤ 1) (n : ℕ) :
    |(lambertConvolution c g n : ℝ)| ≤ (n : ℝ) := by
  rw [lambertConvolution, Int.cast_sum]
  calc
    _ ≤ ∑ a ∈ n.divisors, |((c a * g (n / a) : ℤ) : ℝ)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ n.divisors, (1 : ℝ) := by
      apply sum_le_sum
      intro a _
      simpa only [Int.cast_mul, abs_mul, one_mul] using
        mul_le_mul (hc a) (hg (n / a)) (abs_nonneg _) zero_le_one
    _ = (n.divisors.card : ℝ) := by simp
    _ ≤ (n : ℝ) := by exact_mod_cast Nat.card_divisors_le_self n

theorem summable_weighted_lambert {β : ℝ} (hβ : 1 < β)
    (c g : ℕ → ℤ)
    (hc : ∀ n, |(c n : ℝ)| ≤ 1) (hg : ∀ n, |(g n : ℝ)| ≤ 1) :
    Summable (fun z : ℕ+ × ℕ+ =>
      (c (z.1 : ℕ) : ℝ) * (g (z.2 : ℕ) : ℝ) *
        (β⁻¹) ^ ((z.1 : ℕ) * (z.2 : ℕ))) := by
  have hβ0 : 0 ≤ β := by linarith
  have hr : ‖β⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hβ0)]
    exact inv_lt_one_of_one_lt₀ hβ
  have hs : Summable (fun z : ℕ+ × ℕ+ =>
      (β⁻¹) ^ ((z.1 : ℕ) * (z.2 : ℕ))) := by
    simpa only [pow_zero, one_mul] using
      (summable_prod_mul_pow (𝕜 := ℝ) 0 hr)
  apply hs.of_norm_bounded
  intro z
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_pow, abs_of_nonneg (inv_nonneg.mpr hβ0)]
  have hcg : |(c (z.1 : ℕ) : ℝ)| * |(g (z.2 : ℕ) : ℝ)| ≤ 1 := by
    simpa only [one_mul] using
      mul_le_mul (hc _) (hg _) (abs_nonneg _) zero_le_one
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hcg
    (pow_nonneg (inv_nonneg.mpr hβ0) _)

theorem summable_norm_weighted_lambert {β : ℝ} (hβ : 1 < β)
    (c g : ℕ → ℤ)
    (hc : ∀ n, |(c n : ℝ)| ≤ 1) (hg : ∀ n, |(g n : ℝ)| ≤ 1) :
    Summable (fun z : ℕ+ × ℕ+ =>
      ‖(c (z.1 : ℕ) : ℝ) * (g (z.2 : ℕ) : ℝ) *
        (β⁻¹) ^ ((z.1 : ℕ) * (z.2 : ℕ))‖) :=
  (summable_weighted_lambert hβ c g hc hg).norm

private theorem weighted_antidiagonal_sum (β : ℝ) (c g : ℕ → ℤ) (n : ℕ+) :
    (∑' z : (n : ℕ).divisorsAntidiagonal,
      (c ((divisorsAntidiagonalFactors n z).1 : ℕ) : ℝ) *
        (g ((divisorsAntidiagonalFactors n z).2 : ℕ) : ℝ) *
        (β⁻¹) ^ (((divisorsAntidiagonalFactors n z).1 : ℕ) *
          ((divisorsAntidiagonalFactors n z).2 : ℕ))) =
      (lambertConvolution c g (n : ℕ) : ℝ) * (β⁻¹) ^ (n : ℕ) := by
  simp only [divisorsAntidiagonalFactors, PNat.mk_coe, tsum_fintype,
    Finset.univ_eq_attach, lambertConvolution, Int.cast_sum, Int.cast_mul,
    Finset.sum_mul]
  rw [(n : ℕ).divisorsAntidiagonal.sum_attach
    (fun z : ℕ × ℕ => (c z.1 : ℝ) * (g z.2 : ℝ) * (β⁻¹) ^ (z.1 * z.2)),
    Nat.sum_divisorsAntidiagonal
      (fun i j => (c i : ℝ) * (g j : ℝ) * (β⁻¹) ^ (i * j))]
  apply sum_congr rfl
  intro a ha
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]

theorem summable_lambertConvolution_series {β : ℝ} (hβ : 1 < β)
    (c g : ℕ → ℤ)
    (hc : ∀ n, |(c n : ℝ)| ≤ 1) (hg : ∀ n, |(g n : ℝ)| ≤ 1) :
    Summable (fun n : ℕ+ => (lambertConvolution c g (n : ℕ) : ℝ) / β ^ (n : ℕ)) := by
  let F : ℕ+ × ℕ+ → ℝ := fun z =>
    (c (z.1 : ℕ) : ℝ) * (g (z.2 : ℕ) : ℝ) *
      (β⁻¹) ^ ((z.1 : ℕ) * (z.2 : ℕ))
  have hs : Summable F := summable_weighted_lambert hβ c g hc hg
  have hσ : Summable (fun z => F (sigmaAntidiagonalEquivProd z)) :=
    hs.comp_injective sigmaAntidiagonalEquivProd.injective
  apply hσ.sigma.congr
  intro n
  change (∑' z : (n : ℕ).divisorsAntidiagonal,
    F (divisorsAntidiagonalFactors n z)) = _
  simpa only [F, div_eq_mul_inv, inv_pow] using weighted_antidiagonal_sum β c g n

theorem tsum_weighted_lambert_eq_convolution {β : ℝ} (hβ : 1 < β)
    (c g : ℕ → ℤ)
    (hc : ∀ n, |(c n : ℝ)| ≤ 1) (hg : ∀ n, |(g n : ℝ)| ≤ 1) :
    (∑' z : ℕ+ × ℕ+, (c (z.1 : ℕ) : ℝ) * (g (z.2 : ℕ) : ℝ) *
      (β⁻¹) ^ ((z.1 : ℕ) * (z.2 : ℕ))) =
      ∑' n : ℕ+, (lambertConvolution c g (n : ℕ) : ℝ) / β ^ (n : ℕ) := by
  let F : ℕ+ × ℕ+ → ℝ := fun z =>
    (c (z.1 : ℕ) : ℝ) * (g (z.2 : ℕ) : ℝ) *
      (β⁻¹) ^ ((z.1 : ℕ) * (z.2 : ℕ))
  have hs : Summable F := summable_weighted_lambert hβ c g hc hg
  have hσ : Summable (fun z => F (sigmaAntidiagonalEquivProd z)) :=
    hs.comp_injective sigmaAntidiagonalEquivProd.injective
  change (∑' z, F z) = _
  rw [← sigmaAntidiagonalEquivProd.tsum_eq, hσ.tsum_sigma]
  apply tsum_congr
  intro n
  change (∑' z : (n : ℕ).divisorsAntidiagonal,
    F (divisorsAntidiagonalFactors n z)) = _
  simpa only [F, div_eq_mul_inv, inv_pow] using weighted_antidiagonal_sum β c g n

theorem summable_weighted_lambert_rows {β : ℝ} (hβ : 1 < β)
    (c g : ℕ → ℤ)
    (hc : ∀ n, |(c n : ℝ)| ≤ 1) (hg : ∀ n, |(g n : ℝ)| ≤ 1) :
    Summable (fun a : ℕ+ => (c (a : ℕ) : ℝ) *
      ∑' j : ℕ+, (g (j : ℕ) : ℝ) * (β⁻¹) ^ ((a : ℕ) * (j : ℕ))) := by
  apply (summable_weighted_lambert hβ c g hc hg).prod.congr
  intro a
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  exact mul_assoc _ _ _

theorem tsum_lambertConvolution_eq_rows {β : ℝ} (hβ : 1 < β)
    (c g : ℕ → ℤ)
    (hc : ∀ n, |(c n : ℝ)| ≤ 1) (hg : ∀ n, |(g n : ℝ)| ≤ 1) :
    (∑' n : ℕ+, (lambertConvolution c g (n : ℕ) : ℝ) / β ^ (n : ℕ)) =
      ∑' a : ℕ+, (c (a : ℕ) : ℝ) *
        ∑' j : ℕ+, (g (j : ℕ) : ℝ) * (β⁻¹) ^ ((a : ℕ) * (j : ℕ)) := by
  rw [← tsum_weighted_lambert_eq_convolution hβ c g hc hg,
    (summable_weighted_lambert hβ c g hc hg).tsum_prod]
  apply tsum_congr
  intro a
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  exact mul_assoc _ _ _

theorem hasSum_oddIndicator_mul_pow {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasSum (fun n : ℕ+ => ((if Odd (n : ℕ) then 1 else 0 : ℤ) : ℝ) * s ^ (n : ℕ))
      (s / (1 - s ^ 2)) := by
  let d : ℕ → ℕ+ := fun j => ⟨2 * j + 1, by omega⟩
  let F : ℕ+ → ℝ := fun n => ((if Odd (n : ℕ) then 1 else 0 : ℤ) : ℝ) * s ^ (n : ℕ)
  have hd : Function.Injective d := by
    intro i j hij
    have hh := congrArg (fun n : ℕ+ => (n : ℕ)) hij
    change 2 * i + 1 = 2 * j + 1 at hh
    omega
  have hsupport : Function.support F ⊆ Set.range d := by
    intro n hn
    change F n ≠ 0 at hn
    have hodd : Odd (n : ℕ) := by
      by_contra hnot
      apply hn
      simp [F, hnot]
    have hm := Nat.odd_iff.mp hodd
    refine ⟨(n : ℕ) / 2, ?_⟩
    apply Subtype.ext
    change 2 * ((n : ℕ) / 2) + 1 = (n : ℕ)
    omega
  have hterm (j : ℕ) : F (d j) = s * (s ^ 2) ^ j := by
    have ho : Odd (2 * j + 1) := ⟨j, rfl⟩
    simp only [F, d, PNat.mk_coe, if_pos ho,
      Int.cast_one, one_mul]
    rw [pow_add, pow_mul, pow_one]
    ring
  have hr : |s ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg s)]
    nlinarith
  have hg := (hasSum_geometric_of_abs_lt_one hr).mul_left s
  have hsum : HasSum (fun j : ℕ => F (d j)) (s / (1 - s ^ 2)) := by
    simpa only [hterm, div_eq_mul_inv] using hg
  exact (hd.hasSum_iff (fun x hx => by
    by_contra hn
    exact hx (hsupport hn))).mp hsum

theorem hasSum_alternating_mul_pow {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasSum (fun n : ℕ+ => ((if Odd (n : ℕ) then 1 else -1 : ℤ) : ℝ) * s ^ (n : ℕ))
      (s / (1 + s)) := by
  have hcoeff (j : ℕ) : (if Odd (j + 1) then 1 else -1 : ℤ) = (-1 : ℤ) ^ j := by
    simp only [Nat.odd_add_one, Nat.not_odd_iff_even]
    exact (neg_one_pow_eq_ite (R := ℤ) (n := j)).symm
  have hr : |(-s)| < 1 := by simpa [abs_of_pos hs0] using hs1
  apply (hasSum_pnat_iff_hasSum_succ
    (f := fun n : ℕ => ((if Odd n then 1 else -1 : ℤ) : ℝ) * s ^ n)).mpr
  have hterm (j : ℕ) :
      ((if Odd (j + 1) then 1 else -1 : ℤ) : ℝ) * s ^ (j + 1) = s * (-s) ^ j := by
    rw [hcoeff, Int.cast_pow, Int.cast_neg, Int.cast_one, neg_pow, pow_succ]
    ring
  simpa only [hterm, sub_neg_eq_add, div_eq_mul_inv] using
    (hasSum_geometric_of_abs_lt_one hr).mul_left s

theorem inv_div_one_sub_inv_sq {x : ℝ} (hx : 1 < x) :
    x⁻¹ / (1 - (x⁻¹) ^ 2) = 1 / (x - x⁻¹) := by
  have hx0 : x ≠ 0 := by linarith
  have hi : 0 < x⁻¹ := inv_pos.mpr (by linarith)
  have hi1 : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  have hden : 1 - (x⁻¹) ^ 2 ≠ 0 := by nlinarith
  have hdiff : x - x⁻¹ ≠ 0 := by linarith
  field_simp

theorem inv_div_one_add_inv {x : ℝ} (hx : 0 < x) :
    x⁻¹ / (1 + x⁻¹) = 1 / (x + 1) := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hd : 1 + x⁻¹ ≠ 0 := by positivity
  have hs : x + 1 ≠ 0 := by positivity
  field_simp

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.summable_norm_weighted_lambert
#print axioms LambertDigits.Pisot.Twist.summable_lambertConvolution_series
#print axioms LambertDigits.Pisot.Twist.tsum_lambertConvolution_eq_rows

#print axioms LambertDigits.Pisot.Twist.hasSum_oddIndicator_mul_pow
#print axioms LambertDigits.Pisot.Twist.hasSum_alternating_mul_pow
