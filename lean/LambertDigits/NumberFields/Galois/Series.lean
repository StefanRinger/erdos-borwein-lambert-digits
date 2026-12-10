import LambertDigits.NumberFields.Galois.Foundations
import LambertDigits.Resonance.ZeroBlocks.Growth

/-! # Growth and convergence of the actual partially active series

The absolute values of the local factors directly provide existing M*-data
with the same active set and density. No shadow model is required for
these absolute estimates.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Galois

def PartiallyActiveFactors.absStar {a : ℕ} (d : PartiallyActiveFactors a) :
    LambertDigits.Resonance.ZeroBlocks.MStarData a where
  two_le_a := d.two_le_a
  S₀ := d.S₀
  S₀_prime := d.S₀_prime
  P₀ := d.P₀
  P₀_prime := d.P₀_prime
  P₀_disjoint := d.P₀_disjoint
  G := fun p v => (d.G p v).natAbs
  H := fun p v => |d.H p v|
  G_zero := by
    intro p hp hnot
    rw [d.G_zero p hp hnot]
    rfl
  G_one_active := by
    intro p hp
    rw [d.G_one_active p hp]
    exact Int.natAbs_natCast a
  G_one_inactive := by
    intro p hp hnot hinactive
    rw [d.G_one_inactive p hp hnot hinactive]
    rfl
  H_zero := by intro p hp; exact abs_ne_zero.mpr (d.H_zero p hp)
  K := d.K
  two_le_K := d.two_le_K
  C := d.C
  one_le_C := d.one_le_C
  G_growth := by
    intro p hp hnot v
    simpa only [Nat.cast_natAbs, Int.cast_abs] using d.G_growth p hp hnot v
  H_growth := by
    intro p hp v
    simpa only [Int.cast_abs, abs_abs] using d.H_growth p hp v
  κ₀ := d.κ₀
  κ₀_pos := d.κ₀_pos
  active_mertens := d.active_mertens

theorem PartiallyActiveFactors.absStar_coeff {a : ℕ} (d : PartiallyActiveFactors a) (n : ℕ) :
    d.absStar.coeff n = |d.coeff n| := by
  simp [LambertDigits.Resonance.ZeroBlocks.MStarData.coeff, PartiallyActiveFactors.absStar,
    PartiallyActiveFactors.coeff, abs_mul, Finset.abs_prod]

theorem PartiallyActiveFactors.polynomial_bound {a : ℕ} (d : PartiallyActiveFactors a)
    {n : ℕ} (hn : 0 < n) :
    |(d.coeff n : ℝ)| ≤ (∏ p ∈ d.S₀, d.C p) * (n : ℝ) ^ ⌈d.K⌉₊ := by
  have h := d.absStar.polynomial_bound hn
  rw [PartiallyActiveFactors.absStar_coeff, Int.cast_abs, abs_abs] at h
  exact h

theorem PartiallyActiveFactors.summable_seriesTerms {a B : ℕ}
    (d : PartiallyActiveFactors a) (hB : 2 ≤ B) :
    Summable (fun n : ℕ+ => (d.coeff (n : ℕ) : ℝ) / (B : ℝ) ^ (n : ℕ)) := by
  have hs := LambertDigits.Resonance.ZeroBlocks.summable_seriesTerms hB
    (show LambertDigits.Resonance.ZeroBlocks.IsMStar a d.absStar.coeff from ⟨d.absStar, fun _ _ => rfl⟩)
  apply hs.of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_div,
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg B : (0 : ℝ) ≤ B) (n : ℕ)),
    PartiallyActiveFactors.absStar_coeff, Int.cast_abs]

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
end LambertDigits.NumberFields.Galois
