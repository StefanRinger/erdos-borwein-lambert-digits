import LambertDigits.Normality.Divergence.Class

/-! # Exact local support for the divergence class

Only the local algebra is copied; no active Mertens property is assumed.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical

namespace LambertDigits.Normality.Divergence

/-- Paper: lem:zero:support (Lemma 6.1). Copied local proof for the divergence data. -/
theorem MStarDataDiv.coeff_one_ne_zero {a : ℕ} (d : MStarDataDiv a) : d.coeff 1 ≠ 0 := by
  rw [d.coeff_one]
  exact prod_ne_zero_iff.mpr (fun p hp => d.H_zero p hp)

/-- Paper: lem:zero:support (Lemma 6.1). Copied local proof for the divergence data. -/
theorem MStarDataDiv.localFactor_zero_ne_zero {a p : ℕ} (d : MStarDataDiv a)
    (hp : Nat.Prime p) : d.localFactor p 0 ≠ 0 := by
  by_cases hS : p ∈ d.S₀
  · simpa only [MStarDataDiv.localFactor, if_pos hS] using d.H_zero p hS
  · simp only [MStarDataDiv.localFactor, if_neg hS, d.G_zero p hp hS, Nat.cast_one, ne_eq,
      one_ne_zero, not_false_eq_true]

/-- Paper: lem:zero:support (Lemma 6.1). Copied local proof for the divergence data. -/
theorem MStarDataDiv.localFactor_one_ne_zero {a p : ℕ} (d : MStarDataDiv a)
    (hp : Nat.Prime p) (hS : p ∉ d.S₀) : d.localFactor p 1 ≠ 0 := by
  by_cases hP : p ∈ d.P₀
  · rw [MStarDataDiv.localFactor, if_neg hS, d.G_one_active p hP]
    exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) d.two_le_a))
  · simp [MStarDataDiv.localFactor, hS, d.G_one_inactive p hp hS hP]

/-- Paper: lem:zero:support (Lemma 6.1). Copied local proof for the divergence data. -/
theorem MStarDataDiv.coeff_ne_zero_iff {a : ℕ} (d : MStarDataDiv a) (n : ℕ) :
    d.coeff n ≠ 0 ↔ ∀ p : ℕ, Nat.Prime p → d.localFactor p (n.factorization p) ≠ 0 := by
  classical
  constructor
  · intro hc p hp
    have hh := mul_ne_zero_iff.mp hc
    by_cases hS : p ∈ d.S₀
    · simpa only [MStarDataDiv.localFactor, if_pos hS] using
        (prod_ne_zero_iff.mp hh.1 p hS)
    · by_cases hf : p ∈ n.factorization.support
      · simpa only [MStarDataDiv.localFactor, if_neg hS] using
          (prod_ne_zero_iff.mp hh.2 p (mem_sdiff.mpr ⟨hf, hS⟩))
      · rw [Finsupp.notMem_support_iff.mp hf]
        exact d.localFactor_zero_ne_zero hp
  · intro h
    apply mul_ne_zero
    · apply prod_ne_zero_iff.mpr
      intro p hp
      simpa only [MStarDataDiv.localFactor, if_pos hp] using h p (d.S₀_prime p hp)
    · apply prod_ne_zero_iff.mpr
      intro p hp
      have hp' : Nat.Prime p := by
        have hf := (mem_sdiff.mp hp).1
        rw [Nat.support_factorization] at hf
        exact (Nat.mem_primeFactors.mp hf).1
      simpa only [MStarDataDiv.localFactor, if_neg (mem_sdiff.mp hp).2] using h p hp'

/-- Paper: lem:zero:support (Lemma 6.1), the literal geometric local factor. -/
def localSupportFactor {a : ℕ} (d : MStarDataDiv a) (p : ℕ) : ℝ :=
  (1 - (p : ℝ)⁻¹) *
    ∑' v : ℕ, if d.localFactor p v ≠ 0 then ((p : ℝ)⁻¹) ^ v else 0

/-- Paper: lem:zero:support (Lemma 6.1), the literal support Euler product. -/
def eulerSupportDensity {a : ℕ} (d : MStarDataDiv a) : ℝ :=
  ∏' p : Nat.Primes, localSupportFactor d (p : ℕ)

#check @MStarDataDiv.coeff_one_ne_zero
#print axioms MStarDataDiv.coeff_one_ne_zero
#check @MStarDataDiv.localFactor_zero_ne_zero
#print axioms MStarDataDiv.localFactor_zero_ne_zero
#check @MStarDataDiv.localFactor_one_ne_zero
#print axioms MStarDataDiv.localFactor_one_ne_zero
#check @MStarDataDiv.coeff_ne_zero_iff
#print axioms MStarDataDiv.coeff_ne_zero_iff
#check @localSupportFactor
#print axioms localSupportFactor
#check @eulerSupportDensity
#print axioms eulerSupportDensity

end LambertDigits.Normality.Divergence
