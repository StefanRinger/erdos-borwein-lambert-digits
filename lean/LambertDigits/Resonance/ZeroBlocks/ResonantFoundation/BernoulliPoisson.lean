import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.RankinModel
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.Elementary
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.PoissonMaximum
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ResonantConstants

/-!
# Literal Bernoulli atoms compared with Poisson atoms

The exact odds-polynomial identity and the elementary symmetric-sum bound
give a pointwise comparison.  All quantities refer to the original finite
product law; the resulting inverse-square-root bound is a theorem.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

open LambertDigits.Digits.Foundation.PoissonCells

noncomputable section

def bernoulliOdds (q : ℕ → ℝ) (p : ℕ) : ℝ := q p / (1 - q p)
def bernoulliOddsMean (q : ℕ → ℝ) (P : Finset ℕ) : ℝ := ∑ p ∈ P, bernoulliOdds q p
def bernoulliMean (q : ℕ → ℝ) (P : Finset ℕ) : ℝ := ∑ p ∈ P, q p
def bernoulliEmptyWeight (q : ℕ → ℝ) (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - q p)

theorem bernoulliLawWeight_eq_empty_mul_odds (q : ℕ → ℝ) {P d : Finset ℕ}
    (hq : ∀ p ∈ P, q p < 1) (hd : d ⊆ P) :
    bernoulliLawWeight q P d = bernoulliEmptyWeight q P * ∏ p ∈ d, bernoulliOdds q p := by
  have he : (∏ p ∈ d, (1 - q p)) * (∏ p ∈ d, bernoulliOdds q p) = ∏ p ∈ d, q p := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have hn : 1 - q p ≠ 0 := ne_of_gt (sub_pos.mpr (hq p (hd hp)))
    unfold bernoulliOdds
    field_simp
  unfold bernoulliLawWeight bernoulliEmptyWeight
  rw [← prod_sdiff hd (f := fun p => 1 - q p)]
  calc
    _ = (∏ p ∈ P \ d, (1 - q p)) * (∏ p ∈ d, q p) := by ring
    _ = _ := by rw [← he]; ring

theorem bernoulliLawAtom_eq_empty_mul_elementary (q : ℕ → ℝ) (P : Finset ℕ)
    (hq : ∀ p ∈ P, q p < 1) (k : ℕ) :
    bernoulliLawAtom q P k = bernoulliEmptyWeight q P * elementarySum P (bernoulliOdds q) k := by
  unfold bernoulliLawAtom elementarySum
  rw [powersetCard_eq_filter, mul_sum]
  apply sum_congr rfl
  intro d hd
  exact bernoulliLawWeight_eq_empty_mul_odds q hq (mem_powerset.mp (mem_filter.mp hd).1)

theorem bernoulliEmptyWeight_le_exp_neg_mean (q : ℕ → ℝ) (P : Finset ℕ)
    (hq : ∀ p ∈ P, q p ≤ 1) :
    bernoulliEmptyWeight q P ≤ Real.exp (-bernoulliMean q P) := by
  have hh : (∏ p ∈ P, (1 - q p)) ≤ ∏ p ∈ P, Real.exp (-q p) := by
    apply prod_le_prod₀
    · intro p hp
      exact sub_nonneg.mpr (hq p hp)
    · intro p hp
      linarith [Real.add_one_le_exp (-q p)]
  rw [← Real.exp_sum, sum_neg_distrib] at hh
  exact hh

theorem bernoulliLawAtom_le_poisson (q : ℕ → ℝ) (P : Finset ℕ)
    (hq : ∀ p ∈ P, 0 ≤ q p ∧ q p < 1) (k : ℕ) :
    bernoulliLawAtom q P k ≤
      Real.exp (bernoulliOddsMean q P - bernoulliMean q P) *
        poissonWeight (bernoulliOddsMean q P) k := by
  have ho : ∀ p ∈ P, 0 ≤ bernoulliOdds q p := by
    intro p hp
    exact div_nonneg (hq p hp).1 (sub_pos.mpr (hq p hp).2).le
  have hν : 0 ≤ bernoulliOddsMean q P := sum_nonneg ho
  have hE : 0 ≤ bernoulliEmptyWeight q P :=
    prod_nonneg (fun p hp => (sub_pos.mpr (hq p hp).2).le)
  rw [bernoulliLawAtom_eq_empty_mul_elementary q P (fun p hp => (hq p hp).2)]
  calc
    _ ≤ bernoulliEmptyWeight q P * (bernoulliOddsMean q P)^k / (k.factorial : ℝ) := by
      simpa only [bernoulliOddsMean, mul_div_assoc] using mul_le_mul_of_nonneg_left
        (elementarySum_le_pow_div_factorial P (bernoulliOdds q) ho k) hE
    _ ≤ Real.exp (-bernoulliMean q P) * (bernoulliOddsMean q P)^k / (k.factorial : ℝ) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (bernoulliEmptyWeight_le_exp_neg_mean q P
          (fun p hp => (hq p hp).2.le)) (pow_nonneg hν _)) (by positivity)
    _ = _ := by
      unfold poissonWeight
      rw [← mul_div_assoc, ← mul_assoc, ← Real.exp_add]
      congr 2
      ring

theorem bernoulliOdds_sub_probability {q : ℕ → ℝ} {p : ℕ} (hq : q p < 1) :
    bernoulliOdds q p - q p = (q p)^2 / (1 - q p) := by
  have hn : 1 - q p ≠ 0 := ne_of_gt (sub_pos.mpr hq)
  unfold bernoulliOdds
  field_simp
  <;> ring

theorem bernoulliOddsMean_bounds (q : ℕ → ℝ) (P : Finset ℕ)
    (hq : ∀ p ∈ P, 0 ≤ q p ∧ q p ≤ 1 / 2) :
    bernoulliMean q P ≤ bernoulliOddsMean q P ∧
      bernoulliOddsMean q P - bernoulliMean q P ≤ 2 * ∑ p ∈ P, (q p)^2 := by
  have hterm (p : ℕ) (hp : p ∈ P) :
      0 ≤ bernoulliOdds q p - q p ∧ bernoulliOdds q p - q p ≤ 2 * (q p)^2 := by
    have hlt : q p < 1 := by linarith [(hq p hp).2]
    rw [bernoulliOdds_sub_probability hlt]
    constructor
    · exact div_nonneg (sq_nonneg _) (sub_pos.mpr hlt).le
    · apply (div_le_iff₀ (sub_pos.mpr hlt)).mpr
      have hh := mul_le_mul_of_nonneg_left (hq p hp).2 (sq_nonneg (q p))
      nlinarith
  have h0 : 0 ≤ ∑ p ∈ P, (bernoulliOdds q p - q p) := sum_nonneg (fun p hp => (hterm p hp).1)
  have h1 := sum_le_sum (fun p hp => (hterm p hp).2)
  simp only [sum_sub_distrib, ← mul_sum] at h0 h1
  exact ⟨by dsimp [bernoulliMean, bernoulliOddsMean]; linarith, h1⟩

theorem bernoulliLawAtom_le_six_div_sqrt (q : ℕ → ℝ) (P : Finset ℕ)
    (hq : ∀ p ∈ P, 0 ≤ q p ∧ q p ≤ 1 / 2)
    (hsq : (∑ p ∈ P, (q p)^2) ≤ 1 / 2) {lam : ℝ} (hlam : 4 ≤ lam)
    (hmean : lam / 2 ≤ bernoulliMean q P) (k : ℕ) :
    bernoulliLawAtom q P k ≤ 6 / Real.sqrt lam := by
  have hb := bernoulliOddsMean_bounds q P hq
  have hν : 2 ≤ bernoulliOddsMean q P := by linarith [hb.1]
  have hdiff : bernoulliOddsMean q P - bernoulliMean q P ≤ 1 := by linarith [hb.2]
  have he : Real.exp (bernoulliOddsMean q P - bernoulliMean q P) ≤ 3 :=
    (Real.exp_le_exp.mpr hdiff).trans Real.exp_one_lt_three.le
  have hp := poissonWeight_le_inv_sqrt hν k
  have hν0 : 0 < bernoulliOddsMean q P := by linarith
  have hlam0 : 0 < lam := by linarith
  have hsqrt : Real.sqrt lam ≤ 2 * Real.sqrt (bernoulliOddsMean q P) := by
    have hsqν := Real.sq_sqrt hν0.le
    have hsqlam := Real.sq_sqrt hlam0.le
    have hrν := Real.sqrt_nonneg (bernoulliOddsMean q P)
    have hrlam := Real.sqrt_nonneg lam
    nlinarith [hb.1]
  calc
    _ ≤ Real.exp (bernoulliOddsMean q P - bernoulliMean q P) *
        poissonWeight (bernoulliOddsMean q P) k :=
      bernoulliLawAtom_le_poisson q P (fun p hp => ⟨(hq p hp).1, by linarith [(hq p hp).2]⟩) k
    _ ≤ 3 * (1 / Real.sqrt (bernoulliOddsMean q P)) :=
      mul_le_mul he hp (poissonWeight_pos hν0 k).le (by norm_num)
    _ ≤ _ := by
      have hrootν := Real.sqrt_pos.mpr hν0
      have hrootlam := Real.sqrt_pos.mpr hlam0
      apply (le_div_iff₀ hrootlam).mpr
      rw [show 3 * (1 / Real.sqrt (bernoulliOddsMean q P)) * Real.sqrt lam =
        (3 * Real.sqrt lam) / Real.sqrt (bernoulliOddsMean q P) by ring]
      apply (div_le_iff₀ hrootν).mpr
      nlinarith

end
end LambertDigits.Digits.Foundation.Resonant
