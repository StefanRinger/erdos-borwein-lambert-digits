import LambertDigits.Thin.RankinDefinitions
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The elementary divisor bound τ(n) ≤ Cε n^ε -/

noncomputable section
open Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin

/-- The divisor bound used in Lemma, here for every positive
real exponent. The proof separates out finitely many small primes.
-/
theorem divisor_count_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let r : ℝ := (2 : ℝ) ^ (-ε)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr0]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsum : Summable (fun k : ℕ => ((k : ℝ) + 1) * r ^ k) := by
    have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1 hr
    have h₀ := summable_geometric_of_norm_lt_one hr
    apply (h₁.add h₀).congr
    intro k
    ring
  let C₀ : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) * r ^ k
  have hC₀ : 1 ≤ C₀ := by
    have hh := hsum.le_tsum 0 (fun k _ => by positivity)
    simpa only [Nat.cast_zero, zero_add, pow_zero, one_mul, C₀] using hh
  have hsmall (p k : ℕ) (hp : 2 ≤ p) :
      ((k : ℝ) + 1) * ((p : ℝ) ^ (-ε)) ^ k ≤ C₀ := by
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hb : (p : ℝ) ^ (-ε) ≤ r :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hpR (by linarith)
    calc
      ((k : ℝ) + 1) * ((p : ℝ) ^ (-ε)) ^ k ≤ ((k : ℝ) + 1) * r ^ k := by
        gcongr
      _ ≤ C₀ := hsum.le_tsum k (fun j _ => by positivity)
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 : ℝ) ^ ε⁻¹)
  have hlarge (p k : ℕ) (hp : 2 ≤ p) (hNp : N ≤ p) :
      ((k : ℝ) + 1) * ((p : ℝ) ^ (-ε)) ^ k ≤ 1 := by
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    have hpN : (2 : ℝ) ^ ε⁻¹ ≤ (p : ℝ) :=
      hN.trans (Nat.cast_le.mpr hNp)
    have hpexp : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc
        2 = ((2 : ℝ) ^ ε⁻¹) ^ ε := (Real.rpow_inv_rpow (by norm_num) hε.ne').symm
        _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hpN hε.le
    have hb : (p : ℝ) ^ (-ε) ≤ (1 : ℝ) / 2 := by
      rw [Real.rpow_neg hp0.le, ← one_div, div_le_iff₀ (Real.rpow_pos_of_pos hp0 ε)]
      linarith
    have hk : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (show k + 1 ≤ 2 ^ k from k.lt_two_pow_self)
    calc
      ((k : ℝ) + 1) * ((p : ℝ) ^ (-ε)) ^ k ≤
          ((k : ℝ) + 1) * ((1 : ℝ) / 2) ^ k := by gcongr
      _ ≤ (2 : ℝ) ^ k * ((1 : ℝ) / 2) ^ k := by gcongr
      _ = 1 := by rw [← mul_pow]; norm_num
  refine ⟨C₀ ^ N, pow_pos (zero_lt_one.trans_le hC₀) _, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let F : ℕ → ℝ := fun p => ((n.factorization p : ℝ) + 1) *
    ((p : ℝ) ^ (-ε)) ^ n.factorization p
  have hF (p : ℕ) (hp : p ∈ n.primeFactors) : F p ≤ if p < N then C₀ else 1 := by
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with hpN
    · exact hsmall p (n.factorization p) hp2
    · exact hlarge p (n.factorization p) hp2 (Nat.le_of_not_gt hpN)
  have hprod : (∏ p ∈ n.primeFactors, F p) ≤ C₀ ^ N := by
    calc
      (∏ p ∈ n.primeFactors, F p) ≤
          ∏ p ∈ n.primeFactors, (if p < N then C₀ else 1) :=
        Finset.prod_le_prod₀ (fun p _ => by dsimp [F]; positivity) hF
      _ = C₀ ^ (n.primeFactors.filter (fun p => p < N)).card := by
        rw [← Finset.prod_filter]
        simp only [Finset.prod_const]
      _ ≤ C₀ ^ N := by
        apply pow_le_pow_right₀ hC₀
        have hsub : n.primeFactors.filter (fun p => p < N) ⊆ range N := by
          intro p hp
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
        simpa only [Finset.card_range] using Finset.card_le_card hsub
  have hpow (p k : ℕ) : ((p : ℝ) ^ (-ε)) ^ k = ((p : ℝ) ^ k) ^ (-ε) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p),
      ← Real.rpow_natCast_mul (Nat.cast_nonneg p)]
    congr 1
    ring
  have hnprod : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hpowers : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ (-ε)) ^ n.factorization p) =
      (n : ℝ) ^ (-ε) := by
    simp_rw [hpow]
    rw [Real.finsetProd_rpow _ _ (fun p _ => by positivity), hnprod]
  have hdivisors : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    exact_mod_cast Nat.card_divisors hn0
  have hratio : (∏ p ∈ n.primeFactors, F p) = (n.divisors.card : ℝ) * (n : ℝ) ^ (-ε) := by
    dsimp [F]
    rw [Finset.prod_mul_distrib, hpowers, hdivisors]
  rw [hratio, Real.rpow_neg hnR.le, ← div_eq_mul_inv] at hprod
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hnR ε)).mp hprod

theorem divisor_count_le_rpow_one_hundredth :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) / 100) :=
  divisor_count_le_rpow ((1 : ℝ) / 100) (by norm_num)

end LambertDigits.Thin
