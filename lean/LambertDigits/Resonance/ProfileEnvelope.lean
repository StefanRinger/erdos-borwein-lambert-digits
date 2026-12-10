import LambertDigits.Resonance.ProfileBounds
import LambertDigits.Resonance.ProfileMajorant
import LambertDigits.Normality.Divergence.Growth

/-! # Nonnegative envelopes for common arithmetic tails -/

noncomputable section
open Finset Filter
open scoped Classical BigOperators

namespace LambertDigits.Resonance.Lattice
open LambertDigits.Normality.Divergence
open LambertDigits.Resonance.ZeroBlocks

/-- The far tails eventually see only indices at least two. -/
def HasEnvelope (P : Set ℕ) (u : ℕ → ℤ) : Prop :=
  ∃ a : ℕ, ∃ d : MStarDataDiv a, d.P₀ = P ∧
    ∀ n : ℕ, 2 ≤ n → |(u n : ℝ)| ≤ (d.coeff n : ℝ)

private def allPowers (a : ℕ) (ha : 2 ≤ a) : MData a where
  two_le_a := ha
  G := fun v => a ^ v
  G_zero := pow_zero _
  G_one := pow_one _
  K := a
  two_le_K := by exact_mod_cast ha
  growth := by intro v; simp

private theorem allPowers_coeff (a : ℕ) (ha : 2 ≤ a) (n : ℕ) :
    ((allPowers a ha).coeff n : ℝ) = (a : ℝ) ^ ArithmeticFunction.cardFactors n := by
  simp only [MData.coeff, allPowers, Int.cast_pow, Int.cast_natCast, Nat.cast_pow,
    prod_pow_eq_pow_sum, ArithmeticFunction.cardFactors_eq_sum_factorization,
    Finsupp.sum]

theorem ExponentialGrowth.hasEnvelope {u : ℕ → ℤ} (hu : ExponentialGrowth u) :
    HasEnvelope {p : ℕ | p.Prime} u := by
  obtain ⟨C, K, hC, hK, hbound⟩ := hu
  let A := ⌈(C + 1) * K⌉₊
  have hA : (C + 1) * K ≤ (A : ℝ) := Nat.le_ceil _
  have hA2 : 2 ≤ A := by
    exact_mod_cast (show (2 : ℝ) ≤ A by nlinarith)
  refine ⟨A, MStarDataDiv.ofMertens (allPowers A hA2).toStar, rfl, ?_⟩
  intro n hn
  rw [MStarDataDiv.coeff_ofMertens, MData.toStar_coeff, allPowers_coeff]
  have hΩ := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (show 1 < n by omega)
  have hpow : C ≤ (C + 1) ^ ArithmeticFunction.cardFactors n := by
    calc
      C ≤ (C + 1) ^ (1 : ℕ) := by simp
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hΩ
  calc
    _ ≤ C * K ^ ArithmeticFunction.cardFactors n := hbound n (by omega)
    _ ≤ (C + 1) ^ ArithmeticFunction.cardFactors n * K ^ ArithmeticFunction.cardFactors n :=
      mul_le_mul_of_nonneg_right hpow (pow_nonneg (by linarith) _)
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) hA _

variable {a : ℕ}

theorem DominatedBy.exponentialGrowth {u : ℕ → ℤ} {d : MStarDataDiv a}
    (hu : DominatedBy d u) : ExponentialGrowth u := by
  obtain ⟨C, hC, hbound⟩ := hu
  refine ⟨C * d.growthConstant, d.K, mul_pos hC d.growthConstant_pos, d.two_le_K, ?_⟩
  intro n hn
  rw [mul_assoc, ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum]
  exact (hbound n hn).trans (mul_le_mul_of_nonneg_left (d.exponentialBound n) hC.le)

/-- Absorb a global constant at exceptional factors, retaining the active primes. -/
private def amplify (d : MStarDataDiv a) (L : ℕ) (hL : 1 ≤ L) : MStarDataDiv a :=
  { d with
    H := fun p v => (L : ℤ) * |d.H p v|
    H_zero := by
      intro p hp
      exact mul_ne_zero (by exact_mod_cast (show L ≠ 0 by omega))
        (abs_ne_zero.mpr (d.H_zero p hp))
    C := fun p => (L : ℝ) * d.C p
    one_le_C := fun p hp => one_le_mul_of_one_le_of_one_le (by exact_mod_cast hL) (d.one_le_C p hp)
    H_growth := by
      intro p hp v
      rw [Int.cast_mul, Int.cast_natCast, Int.cast_abs, abs_mul, abs_abs,
        abs_of_nonneg (Nat.cast_nonneg L), mul_assoc]
      exact mul_le_mul_of_nonneg_left (d.H_growth p hp v) (Nat.cast_nonneg L) }

private theorem amplify_coeff (d : MStarDataDiv a) (L : ℕ) (hL : 1 ≤ L) (n : ℕ) :
    ((amplify d L hL).coeff n : ℝ) = (L : ℝ) ^ d.S₀.card * |(d.coeff n : ℝ)| := by
  simp [amplify, MStarDataDiv.coeff, prod_mul_distrib, abs_mul, Finset.abs_prod, mul_assoc]

/-- If the exceptional set is empty, one inactive prime can carry the global
constant, even when its valuation vanishes. -/
private def markInactive (d : MStarDataDiv a) (hS : d.S₀ = ∅)
    {p : ℕ} (hp : p.Prime) (hP : p ∉ d.P₀) : MStarDataDiv a where
  two_le_a := d.two_le_a
  S₀ := {p}
  S₀_prime := by simpa using hp
  P₀ := d.P₀
  P₀_prime := d.P₀_prime
  P₀_disjoint := by
    intro q hq hqp
    exact hP ((mem_singleton.mp hqp) ▸ hq)
  G := d.G
  H := fun q v => d.G q v
  G_zero := fun q hq _ => d.G_zero q hq (by simp [hS])
  G_one_active := d.G_one_active
  G_one_inactive := fun q hq _ => d.G_one_inactive q hq (by simp [hS])
  H_zero := by
    intro q hq
    rw [mem_singleton.mp hq, d.G_zero p hp (by simp [hS])]
    norm_num
  K := d.K
  two_le_K := d.two_le_K
  C := fun _ => 1
  one_le_C := fun _ _ => le_rfl
  G_growth := fun q hq _ => d.G_growth q hq (by simp [hS])
  H_growth := by
    intro q hq v
    rw [mem_singleton.mp hq, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact d.G_growth p hp (by simp [hS]) v
  κ₀ := d.κ₀
  κ₀_pos := d.κ₀_pos
  active_divergence := d.active_divergence

private theorem markInactive_coeff (d : MStarDataDiv a) (hS : d.S₀ = ∅)
    {p : ℕ} (hp : p.Prime) (hP : p ∉ d.P₀) (n : ℕ) :
    (markInactive d hS hp hP).coeff n = d.coeff n := by
  simp only [MStarDataDiv.coeff, markInactive, hS, prod_empty, one_mul,
    sdiff_empty, prod_singleton, sdiff_singleton_eq_erase]
  by_cases hmem : p ∈ n.factorization.support
  · exact mul_prod_erase _ (fun q => (d.G q (n.factorization q) : ℤ)) hmem
  · rw [erase_eq_of_notMem hmem, Finsupp.notMem_support_iff.mp hmem,
      d.G_zero p hp (by simp [hS])]
    simp

private theorem envelope_of_exceptional {u : ℕ → ℤ} {d : MStarDataDiv a}
    (hS : d.S₀.Nonempty) (hu : DominatedBy d u) : HasEnvelope d.P₀ u := by
  obtain ⟨C, hC, hbound⟩ := hu
  let L := ⌈C⌉₊
  have hL : 1 ≤ L := Nat.ceil_pos.mpr hC
  refine ⟨a, amplify d L hL, rfl, ?_⟩
  intro n hn
  rw [amplify_coeff]
  apply (hbound n (by omega)).trans
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (Nat.le_ceil C).trans
  simpa only [pow_one] using
    (pow_le_pow_right₀ (by exact_mod_cast hL : (1 : ℝ) ≤ L)
      (show 1 ≤ d.S₀.card from Finset.card_pos.mpr hS))

theorem DominatedBy.hasEnvelope {u : ℕ → ℤ} {d : MStarDataDiv a}
    (hu : DominatedBy d u) : HasEnvelope d.P₀ u := by
  by_cases hS : d.S₀.Nonempty
  · exact envelope_of_exceptional hS hu
  have he : d.S₀ = ∅ := not_nonempty_iff_eq_empty.mp hS
  by_cases hP : ∃ p : ℕ, p.Prime ∧ p ∉ d.P₀
  · obtain ⟨p, hp, hpP⟩ := hP
    apply envelope_of_exceptional (d := markInactive d he hp hpP) (singleton_nonempty _)
    obtain ⟨C, hC, hbound⟩ := hu
    refine ⟨C, hC, ?_⟩
    intro n hn
    rw [markInactive_coeff]
    exact hbound n hn
  · have hfull : d.P₀ = {p : ℕ | p.Prime} := by
      ext p
      exact ⟨d.P₀_prime p, fun hp => by_contra (fun h => hP ⟨p, hp, h⟩)⟩
    rw [hfull]
    exact hu.exponentialGrowth.hasEnvelope

end LambertDigits.Resonance.Lattice
