import LambertDigits.Normality.Divergence.ActiveMoment

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Normality.Divergence

/-- Auxiliary lemma for Paper: transfer:geometric-tails (Lemma A.8):
    every local fractional-moment majorant is at most the prime power. -/
theorem activeWeight_le_primePower (S : Set ℕ) {p : ℕ}
    (hp : p.Prime) (v : ℕ) :
    activeWeight S p v ≤ (p : ℝ) ^ v := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  by_cases hv0 : v = 0
  · simp [hv0]
  by_cases hv1 : v = 1
  · subst v
    by_cases hpS : p ∈ S <;> simp [activeWeight, hpS]
    · linarith
    · exact le_trans (by norm_num) hp.two_le
  · simp only [activeWeight, if_neg hv0, if_neg hv1]
    exact pow_le_pow_left₀ (by norm_num) (by linarith : (3 / 2 : ℝ) ≤ p) v

/-- Auxiliary lemma for Paper: transfer:geometric-tails (Lemma A.8):
    the fractional-moment majorant has a linear pointwise bound. -/
theorem activeProfile_le_index (S : Set ℕ) (n : ℕ) :
    primeProfile (activeWeight S) n ≤ (n : ℝ) := by
  by_cases hn : n = 0
  · simp [hn]
  rw [primeProfile_apply_ne_zero _ hn]
  calc
    _ ≤ ∏ p ∈ n.factorization.support, (p : ℝ) ^ n.factorization p := by
      apply prod_le_prod₀
      · intro p _
        exact activeWeight_nonneg S p _
      · intro p hp
        exact activeWeight_le_primePower S
          (Nat.prime_of_mem_primeFactors
            (by simpa only [Nat.support_factorization] using hp)) _
    _ = _ := by
      exact_mod_cast Nat.prod_factorization_pow_eq_self hn

/-- Paper: lem:tail (Lemma F.5) and transfer:geometric-tails (Lemma A.8),
    linear pointwise growth of the specified fractional moment. -/
theorem coefficientMoment_le_linear {a : ℕ} (d : MStarDataDiv a)
    {n : ℕ} (hn : 0 < n) :
    |(d.coeff n : ℝ)| ^ d.tailExponent ≤
      (∏ p ∈ d.S₀, d.C p) ^ d.tailExponent * (n : ℝ) := by
  exact (coefficientMoment_le_activeProfile d hn).trans
    (mul_le_mul_of_nonneg_left
      (activeProfile_le_index ((d.S₀ : Set ℕ) ∪ d.P₀) n)
      (Real.rpow_nonneg
        (prod_nonneg (fun p hp => le_trans (by norm_num) (d.one_le_C p hp))) _))

/-- Paper: lem:tail (Lemma F.5), the coefficient representation imposes
    no condition on the unused zeroth coefficient. -/
theorem activeMomentPointwiseBound {a : ℕ} (d : MStarDataDiv a)
    {u : ℕ → ℤ} (hu : ∀ n : ℕ, 0 < n → u n = d.coeff n) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      |(u n : ℝ)| ^ d.tailExponent ≤ C * (n : ℝ) := by
  refine ⟨(∏ p ∈ d.S₀, d.C p) ^ d.tailExponent, ?_, ?_⟩
  · exact Real.rpow_pos_of_pos
      (prod_pos (fun p hp => lt_of_lt_of_le zero_lt_one (d.one_le_C p hp))) _
  · intro n hn
    rw [hu n hn]
    exact coefficientMoment_le_linear d hn

end LambertDigits.Normality.Divergence

#check LambertDigits.Normality.Divergence.activeWeight_le_primePower
#print axioms LambertDigits.Normality.Divergence.activeWeight_le_primePower
#check LambertDigits.Normality.Divergence.activeProfile_le_index
#print axioms LambertDigits.Normality.Divergence.activeProfile_le_index
#check LambertDigits.Normality.Divergence.coefficientMoment_le_linear
#print axioms LambertDigits.Normality.Divergence.coefficientMoment_le_linear
#check LambertDigits.Normality.Divergence.activeMomentPointwiseBound
#print axioms LambertDigits.Normality.Divergence.activeMomentPointwiseBound
