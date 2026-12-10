import LambertDigits.NumberFields.Binary.Law.Growth

/-! # Growth and exact factorization for the weighted local data -/
noncomputable section
open Filter Finset
open scoped Classical BigOperators Topology
namespace LambertDigits.NumberFields.Binary.Law

theorem PartiallyActiveFactors.polynomial_bound {a : ℕ} (d : PartiallyActiveFactors a)
    {n : ℕ} (hn : 0 < n) :
    |(d.coeff n : ℝ)| ≤ (∏ p ∈ d.S₀, d.C p) * (n : ℝ) ^ ⌈d.K⌉₊ :=
  d.polynomialBound hn

theorem PartiallyActiveFactors.summable_seriesTerms {a B : ℕ}
    (d : PartiallyActiveFactors a) (hB : 2 ≤ B) :
    Summable (fun n : ℕ+ => (d.coeff (n : ℕ) : ℝ) / (B : ℝ) ^ (n : ℕ)) := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hBgt : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have hinv : ‖(B : ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hBpos)]
    exact (inv_lt_one₀ hBpos).mpr hBgt
  have hs := ((summable_pow_mul_geometric_of_norm_lt_one ⌈d.K⌉₊ hinv).mul_left
    d.growthConstant).comp_injective (i := fun n : ℕ+ => (n : ℕ)) PNat.coe_injective
  apply hs.of_norm_bounded
  intro n
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_div,
    abs_of_pos (pow_pos hBpos _)]
  calc
    |(d.coeff (n : ℕ) : ℝ)| / (B : ℝ) ^ (n : ℕ) ≤
        (d.growthConstant * (n : ℝ) ^ ⌈d.K⌉₊) / (B : ℝ) ^ (n : ℕ) :=
      div_le_div_of_nonneg_right (d.polynomialBound n.pos) (pow_nonneg hBpos.le _)
    _ = d.growthConstant * ((n : ℝ) ^ ⌈d.K⌉₊ * ((B : ℝ)⁻¹) ^ (n : ℕ)) := by
      rw [div_eq_mul_inv, inv_pow]
      ring

namespace PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Exact global factorization, including the exceptional factors at valuation zero. -/
theorem coeff_factor (n : ℕ) :
    d.factors.coeff n = (c : ℤ) ^ d.exponent n * d.unitMark n := by
  have hprod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
      (∏ p ∈ S, d.factors.localFactor p (n.factorization p)) =
        (c : ℤ) ^ (∑ p ∈ S, d.e p (n.factorization p)) *
          ∏ p ∈ S, d.u p (n.factorization p) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      rw [prod_insert hp, sum_insert hp, prod_insert hp,
        d.factor p (hS p (mem_insert_self _ _)), ih (fun q hq => hS q (mem_insert_of_mem hq)),
        pow_add]
      ring
  have hS0 := hprod d.factors.S₀ d.factors.S₀_prime
  have hreg := hprod (n.factorization.support \ d.factors.S₀)
    (fun p hp => Nat.prime_of_mem_primeFactors (by
      simpa only [Nat.support_factorization] using (Finset.mem_sdiff.mp hp).1))
  have hleft : (∏ p ∈ d.factors.S₀, d.factors.localFactor p (n.factorization p)) =
      ∏ p ∈ d.factors.S₀, d.factors.H p (n.factorization p) := by
    apply prod_congr rfl
    intro p hp
    simp only [PartiallyActiveFactors.localFactor, if_pos hp]
  have hright : (∏ p ∈ n.factorization.support \ d.factors.S₀,
      d.factors.localFactor p (n.factorization p)) =
      ∏ p ∈ n.factorization.support \ d.factors.S₀, d.factors.G p (n.factorization p) := by
    apply prod_congr rfl
    intro p hp
    simp only [PartiallyActiveFactors.localFactor, if_neg (Finset.mem_sdiff.mp hp).2]
  rw [hleft] at hS0
  rw [hright] at hreg
  unfold PartiallyActiveFactors.coeff exponent unitMark
  rw [hS0, hreg, pow_add]
  ring

#print axioms coeff_factor
end PartiallyActiveData

#print axioms PartiallyActiveFactors.polynomial_bound
#print axioms PartiallyActiveFactors.summable_seriesTerms
end LambertDigits.NumberFields.Binary.Law
