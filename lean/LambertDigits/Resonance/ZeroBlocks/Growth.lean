import LambertDigits.Resonance.ZeroBlocks.Definitions
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Polynomial growth and absolute convergence

The coefficient-class growth condition bounds the actual signed coefficients.
No convergence of a totalized `tsum` is silently assumed: the positive-index
series is shown summable for every base at least two.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators

namespace LambertDigits.Resonance.ZeroBlocks

/-- Product of the exceptional-prime growth constants.
-/
def MStarData.C₀ {a : ℕ} (d : MStarData a) : ℝ := ∏ p ∈ d.S₀, d.C p

theorem MStarData.C₀_pos {a : ℕ} (d : MStarData a) : 0 < d.C₀ := by
  apply Finset.prod_pos
  intro p hp
  exact lt_of_lt_of_le zero_lt_one (d.one_le_C p hp)

private theorem factorization_sum_split (S : Finset ℕ) (n : ℕ) :
    (∑ p ∈ S, n.factorization p) +
      (∑ p ∈ n.factorization.support \ S, n.factorization p) =
        ∑ p ∈ n.factorization.support, n.factorization p := by
  classical
  have hsmall : (∑ p ∈ S ∩ n.factorization.support, n.factorization p) =
      ∑ p ∈ S, n.factorization p := by
    apply sum_subset inter_subset_left
    intro p hp hnp
    have hn : p ∉ n.factorization.support := by
      intro h
      exact hnp (mem_inter.mpr ⟨hp, h⟩)
    exact Finsupp.notMem_support_iff.mp hn
  rw [← hsmall, inter_comm]
  exact sum_inter_add_sum_sdiff _ _ _

/-- The literal `C₀ K_*^Ω(n)` estimate, retaining exceptional factors. -/
theorem MStarData.exponential_bound {a : ℕ} (d : MStarData a) (n : ℕ) :
    |(d.coeff n : ℝ)| ≤ d.C₀ * d.K ^ (∑ p ∈ n.factorization.support, n.factorization p) := by
  classical
  have hK : 0 ≤ d.K := (by norm_num : (0 : ℝ) ≤ 2).trans d.two_le_K
  have hH : (∏ p ∈ d.S₀, |(d.H p (n.factorization p) : ℝ)|) ≤
      d.C₀ * d.K ^ (∑ p ∈ d.S₀, n.factorization p) := by
    calc
      _ ≤ ∏ p ∈ d.S₀, d.C p * d.K ^ n.factorization p := by
        apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
        intro p hp
        exact d.H_growth p hp _
      _ = _ := by simp only [MStarData.C₀, prod_mul_distrib, prod_pow_eq_pow_sum]
  have hG : (∏ p ∈ n.factorization.support \ d.S₀,
      (d.G p (n.factorization p) : ℝ)) ≤
        d.K ^ (∑ p ∈ n.factorization.support \ d.S₀, n.factorization p) := by
    calc
      _ ≤ ∏ p ∈ n.factorization.support \ d.S₀, d.K ^ n.factorization p := by
        apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        intro p hp
        have hprime : Nat.Prime p := by
          rw [Nat.support_factorization] at hp
          exact (Nat.mem_primeFactors.mp (mem_sdiff.mp hp).1).1
        exact d.G_growth p hprime (mem_sdiff.mp hp).2 _
      _ = _ := prod_pow_eq_pow_sum _ _ _
  have hc : |(d.coeff n : ℝ)| =
      (∏ p ∈ d.S₀, |(d.H p (n.factorization p) : ℝ)|) *
        (∏ p ∈ n.factorization.support \ d.S₀,
          (d.G p (n.factorization p) : ℝ)) := by
    simp [MStarData.coeff, abs_mul, Finset.abs_prod]
  rw [hc]
  calc
    _ ≤ (d.C₀ * d.K ^ (∑ p ∈ d.S₀, n.factorization p)) *
      d.K ^ (∑ p ∈ n.factorization.support \ d.S₀, n.factorization p) :=
        mul_le_mul hH hG (prod_nonneg (fun _ _ => Nat.cast_nonneg _))
          (mul_nonneg d.C₀_pos.le (pow_nonneg hK _))
    _ = _ := by rw [mul_assoc, ← pow_add, factorization_sum_split]

private theorem two_pow_factorization_sum_le {n : ℕ} (hn : 0 < n) :
    2 ^ (∑ p ∈ n.factorization.support, n.factorization p) ≤ n := by
  rw [← prod_pow_eq_pow_sum]
  calc
    _ ≤ ∏ p ∈ n.factorization.support, p ^ n.factorization p := by
      apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      intro p hp
      have hp' : Nat.Prime p := by
        rw [Nat.support_factorization] at hp
        exact (Nat.mem_primeFactors.mp hp).1
      exact Nat.pow_le_pow_left hp'.two_le _
    _ = n := by
      simpa only [Finsupp.prod] using Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hn)

/-- An integer polynomial exponent is obtained without real exponentiation:
`K ≤ ceil(K) ≤ 2^ceil(K)` and `2^Ω(n) ≤ n`. -/
theorem MStarData.polynomial_bound {a : ℕ} (d : MStarData a) {n : ℕ} (hn : 0 < n) :
    |(d.coeff n : ℝ)| ≤ d.C₀ * (n : ℝ) ^ ⌈d.K⌉₊ := by
  have hK : 0 ≤ d.K := (by norm_num : (0 : ℝ) ≤ 2).trans d.two_le_K
  have hbase : d.K ≤ (2 : ℝ) ^ ⌈d.K⌉₊ := by
    calc
      d.K ≤ (⌈d.K⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (2 : ℝ) ^ ⌈d.K⌉₊ := by
        exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n := ⌈d.K⌉₊)))
  have htwo : (2 : ℝ) ^ (∑ p ∈ n.factorization.support, n.factorization p) ≤ n := by
    exact_mod_cast two_pow_factorization_sum_le hn
  apply (d.exponential_bound n).trans
  apply mul_le_mul_of_nonneg_left _ d.C₀_pos.le
  calc
    d.K ^ (∑ p ∈ n.factorization.support, n.factorization p) ≤
        ((2 : ℝ) ^ ⌈d.K⌉₊) ^ (∑ p ∈ n.factorization.support, n.factorization p) :=
      pow_le_pow_left₀ hK hbase _
    _ = ((2 : ℝ) ^ (∑ p ∈ n.factorization.support, n.factorization p)) ^ ⌈d.K⌉₊ := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (n : ℝ) ^ ⌈d.K⌉₊ := pow_le_pow_left₀ (by positivity) htwo _

/-- Every paper coefficient sequence has a fixed polynomial growth bound. -/
theorem polynomialGrowth {a : ℕ} {g : ℕ → ℤ} (hg : IsMStar a g) :
    ∃ C : ℝ, 0 < C ∧ ∃ e : ℕ, ∀ n : ℕ, 0 < n → |(g n : ℝ)| ≤ C * (n : ℝ) ^ e := by
  obtain ⟨d, hd⟩ := hg
  refine ⟨d.C₀, d.C₀_pos, ⌈d.K⌉₊, fun n hn => ?_⟩
  rw [hd n hn]
  exact d.polynomial_bound hn

/-- Absolute convergence for the actual real-valued positive-index series. -/
theorem summable_seriesTerms {a B : ℕ} {g : ℕ → ℤ}
    (hB : 2 ≤ B) (hg : IsMStar a g) :
    Summable (fun n : ℕ+ => (g (n : ℕ) : ℝ) / (B : ℝ) ^ (n : ℕ)) := by
  obtain ⟨C, hC, e, hbound⟩ := polynomialGrowth hg
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hB)
  have hBgt : (1 : ℝ) < B := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hB)
  have hinv : ‖(B : ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hBpos)]
    exact (inv_lt_one₀ hBpos).mpr hBgt
  have hs := ((summable_pow_mul_geometric_of_norm_lt_one e hinv).mul_left C).comp_injective
    (i := fun n : ℕ+ => (n : ℕ)) PNat.coe_injective
  apply hs.of_norm_bounded
  intro n
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_div,
    abs_of_pos (pow_pos hBpos _)]
  calc
    |(g (n : ℕ) : ℝ)| / (B : ℝ) ^ (n : ℕ) ≤
        (C * (n : ℝ) ^ e) / (B : ℝ) ^ (n : ℕ) :=
      div_le_div_of_nonneg_right (hbound n n.pos) (pow_nonneg hBpos.le _)
    _ = C * ((n : ℝ) ^ e * ((B : ℝ)⁻¹) ^ (n : ℕ)) := by
      rw [div_eq_mul_inv, inv_pow]
      ring

#print axioms MStarData.polynomial_bound
#print axioms summable_seriesTerms

end LambertDigits.Resonance.ZeroBlocks
