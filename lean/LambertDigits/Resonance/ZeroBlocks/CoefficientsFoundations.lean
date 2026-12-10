import LambertDigits.Resonance.ZeroBlocks.Definitions

/-! # Exact local support criteria for the coefficient classes -/

noncomputable section
open Filter Finset
open scoped Topology BigOperators

namespace LambertDigits.Resonance.ZeroBlocks

@[simp] theorem MData.coeff_one {a : ℕ} (d : MData a) : d.coeff 1 = 1 := by
  simp [MData.coeff]

/-- Exceptional factors at valuation zero are present even at one. -/
@[simp] theorem MStarData.coeff_one {a : ℕ} (d : MStarData a) :
    d.coeff 1 = ∏ p ∈ d.S₀, d.H p 0 := by
  simp [MStarData.coeff]

theorem MStarData.coeff_one_ne_zero {a : ℕ} (d : MStarData a) : d.coeff 1 ≠ 0 := by
  rw [d.coeff_one]
  exact prod_ne_zero_iff.mpr (fun p hp => d.H_zero p hp)

theorem MStarData.localFactor_zero_ne_zero {a p : ℕ} (d : MStarData a)
    (hp : Nat.Prime p) : d.localFactor p 0 ≠ 0 := by
  by_cases hS : p ∈ d.S₀
  · simpa only [MStarData.localFactor, if_pos hS] using d.H_zero p hS
  · simp only [MStarData.localFactor, if_neg hS, d.G_zero p hp hS, Nat.cast_one, ne_eq,
      one_ne_zero, not_false_eq_true]

theorem MStarData.localFactor_one_ne_zero {a p : ℕ} (d : MStarData a)
    (hp : Nat.Prime p) (hS : p ∉ d.S₀) : d.localFactor p 1 ≠ 0 := by
  by_cases hP : p ∈ d.P₀
  · rw [MStarData.localFactor, if_neg hS, d.G_one_active p hP]
    exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) d.two_le_a))
  · simp [MStarData.localFactor, hS, d.G_one_inactive p hp hS hP]

/-- The coefficient is nonzero exactly when every local prime factor is
nonzero; primes outside the finite product contribute the required value one. -/
theorem MStarData.coeff_ne_zero_iff {a : ℕ} (d : MStarData a) (n : ℕ) :
    d.coeff n ≠ 0 ↔ ∀ p : ℕ, Nat.Prime p → d.localFactor p (n.factorization p) ≠ 0 := by
  classical
  constructor
  · intro hc p hp
    have hh := mul_ne_zero_iff.mp hc
    by_cases hS : p ∈ d.S₀
    · simpa only [MStarData.localFactor, if_pos hS] using
        (prod_ne_zero_iff.mp hh.1 p hS)
    · by_cases hf : p ∈ n.factorization.support
      · simpa only [MStarData.localFactor, if_neg hS] using
          (prod_ne_zero_iff.mp hh.2 p (mem_sdiff.mpr ⟨hf, hS⟩))
      · rw [Finsupp.notMem_support_iff.mp hf]
        exact d.localFactor_zero_ne_zero hp
  · intro h
    apply mul_ne_zero
    · apply prod_ne_zero_iff.mpr
      intro p hp
      simpa only [MStarData.localFactor, if_pos hp] using h p (d.S₀_prime p hp)
    · apply prod_ne_zero_iff.mpr
      intro p hp
      have hp' : Nat.Prime p := by
        have hf := (mem_sdiff.mp hp).1
        rw [Nat.support_factorization] at hf
        exact (Nat.mem_primeFactors.mp hf).1
      simpa only [MStarData.localFactor, if_neg (mem_sdiff.mp hp).2] using h p hp'

#print axioms MStarData.coeff_ne_zero_iff

end LambertDigits.Resonance.ZeroBlocks
