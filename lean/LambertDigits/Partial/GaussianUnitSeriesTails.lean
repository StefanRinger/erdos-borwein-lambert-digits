import LambertDigits.Partial.GaussianUnitMassBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Exact local series and their tails in the Gaussian unit product -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Partial

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the local sparse series
with multiplicity d in the exponent.
-/
def gaussianUnitLocalSeries (p d : ℕ) : ℝ :=
  ∑' k : ℕ, ((p : ℝ)⁻¹)^(d*(3^k-1))

private theorem sparseExponentStrictMono {d : ℕ} (hd : 0 < d) :
    StrictMono (fun k : ℕ => d*(3^k-1)) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have hpos : 0 < (3 : ℕ)^k := pow_pos (by decide) k
  have he : 3^k-1 < 3^(k+1)-1 := by
    rw [pow_succ]
    omega
  exact Nat.mul_lt_mul_of_pos_left he hd

private theorem sparseSeriesTailMajorant {d : ℕ} (hd : 0 < d)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (K k : ℕ) :
    q^(d*(3^(k+K)-1)) ≤ q^(d*(3^K-1))*q^k := by
  have he := (sparseExponentStrictMono hd).add_le_nat k K
  calc
    q^(d*(3^(k+K)-1)) ≤ q^(k+d*(3^K-1)) :=
      pow_le_pow_of_le_one hq0 hq1.le he
    _ = _ := by rw [pow_add, mul_comm]

private theorem sparseSeriesTailSummable {d : ℕ} (hd : 0 < d)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (K : ℕ) :
    Summable (fun k : ℕ => q^(d*(3^(k+K)-1))) := by
  apply Summable.of_nonneg_of_le (fun k => pow_nonneg hq0 _)
    (sparseSeriesTailMajorant hd hq0 hq1 K)
  exact (hasSum_geometric_of_lt_one hq0 hq1).summable.mul_left _

/-- Paper: eq:gaussian-unit-mass (Equation G.6), every local series
is a genuine convergent positive sum.
-/
theorem gaussianUnitLocalSeriesSummable {p d : ℕ} (hp : 2 ≤ p) (hd : 0 < d) :
    Summable (fun k : ℕ => ((p : ℝ)⁻¹)^(d*(3^k-1))) := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hq1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpR
  simpa only [Nat.add_zero] using sparseSeriesTailSummable hd (by positivity) hq1 0

/-- Paper: eq:gaussian-unit-mass (Equation G.6), a uniform geometric
majorant for the exact tail after any finite number of local terms.
-/
theorem gaussianUnitLocalSeriesTail {p d : ℕ} (hp : 2 ≤ p) (hd : 0 < d) (K : ℕ) :
    gaussianUnitLocalSeries p d -
      ∑ k ∈ range K, ((p : ℝ)⁻¹)^(d*(3^k-1)) ≤
      ((p : ℝ)⁻¹)^(d*(3^K-1)) / (1-(p : ℝ)⁻¹) := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hq0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hq1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpR
  have hmajor := (hasSum_geometric_of_lt_one hq0 hq1).summable.mul_left
    (((p : ℝ)⁻¹)^(d*(3^K-1)))
  have hs := sparseSeriesTailSummable hd hq0 hq1 K
  have hbound := hs.tsum_le_tsum (sparseSeriesTailMajorant hd hq0 hq1 K) hmajor
  have hsum := (gaussianUnitLocalSeriesSummable hp hd).sum_add_tsum_nat_add K
  rw [tsum_mul_left, (hasSum_geometric_of_lt_one hq0 hq1).tsum_eq] at hbound
  change (∑' k : ℕ, ((p : ℝ)⁻¹)^(d*(3^k-1))) - _ ≤ _
  rw [← hsum]
  simpa only [add_sub_cancel_left, div_eq_mul_inv] using hbound

/-- Paper: eq:gaussian-unit-mass (Equation G.6), literal tail at the
ramified prime after exponent 80 is at most 2^-241.
-/
theorem gaussianUnitTwoSeriesTail :
    gaussianUnitLocalSeries 2 1 - (gaussianUnitTwoCut : ℝ) ≤ (2 : ℝ)⁻¹^241 := by
  have h := gaussianUnitLocalSeriesTail (by decide : 2 ≤ (2:ℕ)) (by decide : 0 < (1:ℕ)) 5
  norm_num [Finset.sum_range_succ, gaussianUnitTwoCut] at h ⊢
  exact h

/-- Paper: eq:gaussian-unit-mass (Equation G.6), literal inert local
tail after exponent 16 is at most p^-52/(1-1/p).
-/
theorem gaussianUnitOddSeriesTail {p : ℕ} (hp : 3 ≤ p) :
    gaussianUnitLocalSeries p 2 - (gaussianUnitOddCut p : ℝ) ≤
      ((p : ℝ)⁻¹)^52 / (1-(p : ℝ)⁻¹) := by
  have h := gaussianUnitLocalSeriesTail (by omega : 2 ≤ p) (by decide : 0 < (2:ℕ)) 3
  norm_num [Finset.sum_range_succ, gaussianUnitOddCut, inv_pow] at h ⊢
  exact h

end LambertDigits.Partial
#print axioms LambertDigits.Partial.gaussianUnitLocalSeriesSummable
#print axioms LambertDigits.Partial.gaussianUnitLocalSeriesTail
#print axioms LambertDigits.Partial.gaussianUnitTwoSeriesTail
#print axioms LambertDigits.Partial.gaussianUnitOddSeriesTail
