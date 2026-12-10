import LambertDigits.Foundations.Analytic.LiteralZeroHeight

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Normality.Divergence LambertDigits.Resonance.ZeroBlocks

/-- Paper: zero:onepoint, exact infinite divisor-indicator form of each ordinary prime contribution.
-/
theorem literalPrimePowerTsum {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    (∑ v ∈ Icc 2 (m.factorization p), (v : ℝ)) =
      ∑' v : ℕ, if 2 ≤ v ∧ p ^ v ∣ m then (v : ℝ) else 0 := by
  rw [tsum_eq_sum (s := Icc 2 (m.factorization p)) (fun v hv => by
    apply if_neg
    intro h
    apply hv
    exact mem_Icc.mpr ⟨h.1, (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hm)).mp h.2⟩)]
  apply sum_congr rfl
  intro v hv
  rw [if_pos ⟨(mem_Icc.mp hv).1,
    (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hm)).mpr (mem_Icc.mp hv).2⟩]

/-- Paper: zero:onepoint, exact infinite indicator form of each exceptional prime valuation.
-/
theorem literalExceptionalPowerTsum {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    (m.factorization p : ℝ) =
      ∑' v : ℕ, if 1 ≤ v ∧ p ^ v ∣ m then (1 : ℝ) else 0 := by
  rw [tsum_eq_sum (s := Icc 1 (m.factorization p)) (fun v hv => by
    apply if_neg
    intro h
    apply hv
    exact mem_Icc.mpr ⟨h.1, (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hm)).mp h.2⟩)]
  have he : (∑ v ∈ Icc 1 (m.factorization p), if 1 ≤ v ∧ p ^ v ∣ m then (1 : ℝ) else 0) =
      ∑ v ∈ Icc 1 (m.factorization p), (1 : ℝ) := by
    apply sum_congr rfl
    intro v hv
    rw [if_pos ⟨(mem_Icc.mp hv).1,
      (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hm)).mpr (mem_Icc.mp hv).2⟩]
  rw [he]
  simp

/-- Paper: zero:onepoint, formal identification with both printed infinite prime-power sums.
-/
theorem literalZeroHeightEqPrinted {a : ℕ} (d : MStarDataDiv a) (c w : ℕ)
    {m : ℕ} (hm : 0 < m) :
    literalZeroHeight d c w m = Real.log d.growthConstant / Real.log (c : ℝ) +
      (Real.log d.K / Real.log (c : ℝ)) *
        ((∑ p ∈ d.S₀, ∑' v : ℕ, if 1 ≤ v ∧ p ^ v ∣ m then (1 : ℝ) else 0) +
          ∑ p ∈ w.primesLE \ d.S₀, ∑' v : ℕ,
            if 2 ≤ v ∧ p ^ v ∣ m then (v : ℝ) else 0) := by
  unfold literalZeroHeight
  push_cast
  congr 2
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro p hp
    exact literalExceptionalPowerTsum (d.S₀_prime p hp) hm
  · apply sum_congr rfl
    intro p hp
    exact literalPrimePowerTsum (Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1) hm

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.literalPrimePowerTsum
#print axioms LambertDigits.Foundations.Analytic.literalExceptionalPowerTsum
#print axioms LambertDigits.Foundations.Analytic.literalZeroHeightEqPrinted
