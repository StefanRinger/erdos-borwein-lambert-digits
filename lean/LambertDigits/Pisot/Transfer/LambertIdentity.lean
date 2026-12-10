import LambertDigits.Foundations.Canonical.Pisot_Geometry.SequencesAssembly
import LambertDigits.Resonance.ZeroBlocks.Coefficients
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal

/-!
# Weighted Lambert series in every real base greater than one

The positive-index convention retains the first coefficient.  Absolute
convergence and the divisor reindexing use Mathlib's existing summable
weighted geometric double series and its exact antidiagonal equivalence.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Pisot.Transfer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- The literal Erdős--Borwein series, with a real base. -/
def erdosBorweinBeta (β : ℝ) : ℝ :=
  ∑' n : ℕ+, 1 / (β ^ (n : ℕ) - 1)

theorem erdosBorweinBeta_natCast (B : ℕ) :
    erdosBorweinBeta (B : ℝ) = LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein B := rfl

private theorem norm_inv_lt_one {β : ℝ} (hβ : 1 < β) : ‖β⁻¹‖ < 1 := by
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
  exact inv_lt_one_of_one_lt₀ hβ

theorem tsum_inv_pow_pnat {β : ℝ} (hβ : 1 < β) :
    (∑' n : ℕ+, 1 / β ^ (n : ℕ)) = 1 / (β - 1) := by
  have hβ0 : β ≠ 0 := by linarith
  have hβ1 : β - 1 ≠ 0 := by linarith
  have hr : 1 - β⁻¹ ≠ 0 := ne_of_gt (sub_pos.mpr (inv_lt_one_of_one_lt₀ hβ))
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (1 : ℝ) / β ^ n)]
  calc
    (∑' n : ℕ, 1 / β ^ (n + 1)) =
        β⁻¹ * ∑' n : ℕ, β⁻¹ ^ n := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      rw [pow_succ, one_div, inv_pow]
      ring
    _ = β⁻¹ * (1 - β⁻¹)⁻¹ := by
      rw [tsum_geometric_of_norm_lt_one (norm_inv_lt_one hβ)]
    _ = 1 / (β - 1) := by field_simp

/-- A linear coefficient bound suffices for the literal two-variable series. -/
theorem summable_lambert_product {β : ℝ} (hβ : 1 < β)
    {c : ℕ → ℤ} {C : ℝ}
    (hbound : ∀ n : ℕ, 1 ≤ n → |(c n : ℝ)| ≤ C * (n : ℝ)) :
    Summable (fun z : ℕ+ × ℕ+ =>
      (c (z.2 : ℕ) : ℝ) * (β⁻¹) ^ ((z.1 : ℕ) * (z.2 : ℕ))) := by
  have hs := (summable_prod_mul_pow (𝕜 := ℝ) 1 (norm_inv_lt_one hβ)).mul_left C
  apply hs.of_norm_bounded
  intro z
  simp only [norm_mul, Real.norm_eq_abs, abs_pow,
    abs_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ β)), pow_one]
  calc
    _ ≤ (C * (z.2 : ℕ)) * (β⁻¹) ^ ((z.1 : ℕ) * (z.2 : ℕ)) :=
      mul_le_mul_of_nonneg_right (hbound _ z.2.pos) (by positivity)
    _ = _ := by ring

/-- Exact divisor-antidiagonal reindexing, retaining the divisor one. -/
theorem tsum_lambert_product_eq_divisor {β : ℝ} (hβ : 1 < β)
    {c : ℕ → ℤ} {C : ℝ}
    (hbound : ∀ n : ℕ, 1 ≤ n → |(c n : ℝ)| ≤ C * (n : ℝ)) :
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

private theorem tsum_lambert_row {β : ℝ} (hβ : 1 < β)
    (c : ℕ → ℤ) (a : ℕ+) :
    (∑' b : ℕ+, (c (a : ℕ) : ℝ) *
      (β⁻¹) ^ ((b : ℕ) * (a : ℕ))) = (c (a : ℕ) : ℝ) / (β ^ (a : ℕ) - 1) := by
  calc
    _ = (c (a : ℕ) : ℝ) * ∑' b : ℕ+, 1 / (β ^ (a : ℕ)) ^ (b : ℕ) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro b
      simp only [one_div, inv_pow, ← pow_mul, Nat.mul_comm (a : ℕ) (b : ℕ)]
    _ = _ := by
      rw [tsum_inv_pow_pnat (one_lt_pow₀ hβ a.pos.ne')]
      exact mul_one_div _ _

/-- The full signed Lambert identity for a real base, under linear growth. -/
theorem betaSeries_fullDivisorSum_eq_lambert {β : ℝ} (hβ : 1 < β)
    {c : ℕ → ℤ} {C : ℝ}
    (hbound : ∀ n : ℕ, 1 ≤ n → |(c n : ℝ)| ≤ C * (n : ℝ)) :
    LambertDigits.Pisot.Geometry.betaSeries β (LambertDigits.Pisot.Geometry.fullDivisorSum c) =
      ∑' a : ℕ+, (c (a : ℕ) : ℝ) / (β ^ (a : ℕ) - 1) := by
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

theorem betaSeries_fullDivisorSum_eq_lambert_of_bounded {β : ℝ} (hβ : 1 < β)
    {c : ℕ → ℤ} {C : ℝ}
    (hbound : ∀ n : ℕ, 1 ≤ n → |(c n : ℝ)| ≤ C) :
    LambertDigits.Pisot.Geometry.betaSeries β (LambertDigits.Pisot.Geometry.fullDivisorSum c) =
      ∑' a : ℕ+, (c (a : ℕ) : ℝ) / (β ^ (a : ℕ) - 1) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hbound 1 le_rfl)
  apply betaSeries_fullDivisorSum_eq_lambert hβ
  intro n hn
  exact (hbound n hn).trans (le_mul_of_one_le_right hC (by exact_mod_cast hn))

theorem fullDivisorSum_one_eq_tau (n : ℕ) :
    LambertDigits.Pisot.Geometry.fullDivisorSum (fun _ => 1) n = LambertDigits.Resonance.ZeroBlocks.tauCoefficients n := by
  simp [LambertDigits.Pisot.Geometry.fullDivisorSum, LambertDigits.Resonance.ZeroBlocks.tauCoefficients, LambertDigits.Digits.Foundation.BinaryObstruction.tau]

theorem betaSeries_tau_eq_erdosBorweinBeta {β : ℝ} (hβ : 1 < β) :
    LambertDigits.Pisot.Geometry.betaSeries β LambertDigits.Resonance.ZeroBlocks.tauCoefficients = erdosBorweinBeta β := by
  have h := betaSeries_fullDivisorSum_eq_lambert_of_bounded hβ
    (c := fun _ => 1) (C := 1) (fun _ _ => by norm_num)
  simpa only [funext fullDivisorSum_one_eq_tau, Int.cast_one, erdosBorweinBeta] using h

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.betaSeries_fullDivisorSum_eq_lambert
#print axioms LambertDigits.Pisot.Transfer.betaSeries_fullDivisorSum_eq_lambert_of_bounded
#print axioms LambertDigits.Pisot.Transfer.betaSeries_tau_eq_erdosBorweinBeta
