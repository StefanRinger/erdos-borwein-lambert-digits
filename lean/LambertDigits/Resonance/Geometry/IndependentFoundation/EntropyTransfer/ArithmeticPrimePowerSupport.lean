import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.ArithmeticValuationCap

/-!
# Exact support truncation before summing arithmetic prime-power errors

If every arithmetic argument lies in (0,X], divisibility by q>X has
exactly zero mass. We remove those events before summing any AP boundary
error. In particular the repeated-excess expansion uses only pairs
(p,r) with r≥2 and p^r≤X, rather than charging every formal pair up to the
uniform logarithmic valuation cap.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset
open scoped Classical
noncomputable section

def boundedPrimePowerPairs (P : Finset ℕ) (L X : ℕ) : Finset (ℕ × ℕ) :=
  (P ×ˢ Icc 2 L).filter fun pr => pr.1^pr.2 ≤ X

theorem mem_boundedPrimePowerPairs (P : Finset ℕ) (L X p r : ℕ) :
    (p,r) ∈ boundedPrimePowerPairs P L X ↔ p ∈ P ∧ 2 ≤ r ∧ r ≤ L ∧ p^r ≤ X := by
  simp only [boundedPrimePowerPairs, mem_filter, mem_product, mem_Icc, and_assoc]

namespace Sample

variable {Ω ι : Type*} (S : Sample Ω)

theorem arithmeticDivisibilityMass_eq_zero_of_large
    (f : Ω → ℕ) (X q : ℕ) (hn : ∀ ω ∈ S.s, f ω ≠ 0)
    (hX : ∀ ω ∈ S.s, f ω ≤ X) (hq : X < q) :
    S.arithmeticDivisibilityMass f q = 0 := by
  have he : (S.s.filter fun ω => q ∣ f ω) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro ω hω
    obtain ⟨hs, hdiv⟩ := mem_filter.mp hω
    have hqf := Nat.le_of_dvd (Nat.pos_of_ne_zero (hn ω hs)) hdiv
    exact (not_le_of_gt hq) (hqf.trans (hX ω hs))
  simp only [arithmeticDivisibilityMass, he, sum_empty]

/-- An exact finite filter identity, before any probability upper bound. -/
theorem arithmeticDivisibility_sum_eq_filter
    (f : Ω → ℕ) (T : Finset ι) (q : ι → ℕ) (X : ℕ)
    (hn : ∀ ω ∈ S.s, f ω ≠ 0) (hX : ∀ ω ∈ S.s, f ω ≤ X) :
    (∑ i ∈ T, S.arithmeticDivisibilityMass f (q i)) =
      ∑ i ∈ T.filter (fun i => q i ≤ X), S.arithmeticDivisibilityMass f (q i) := by
  symm
  apply sum_filter_of_ne
  intro i _ hne
  by_contra hi
  exact hne (S.arithmeticDivisibilityMass_eq_zero_of_large f X (q i) hn hX (by omega))

theorem actualExcessExpectation_eq_filtered_divisibility_sum
    (f : Ω → ℕ) (P : Finset ℕ) (L X : ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hn : ∀ ω ∈ S.s, f ω ≠ 0) (hX : ∀ ω ∈ S.s, f ω ≤ X)
    (hcap : ∀ ω ∈ S.s, ∀ p ∈ P, (f ω).factorization p ≤ L) :
    S.actualExcessExpectation f P =
      ∑ p ∈ P, ∑ r ∈ (Icc 2 L).filter (fun r => p^r ≤ X),
        S.arithmeticDivisibilityMass f (p^r) := by
  rw [S.actualExcessExpectation_eq_divisibility_sum f P L hprime hn hcap]
  exact sum_congr rfl fun p _ =>
    S.arithmeticDivisibility_sum_eq_filter f (Icc 2 L) (fun r => p^r) X hn hX

/-- The exponent cap is derived and every impossible event is removed. -/
theorem actualExcessExpectation_eq_boundedPrimePower_sum
    (f : Ω → ℕ) (P : Finset ℕ) (X : ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hn : ∀ ω ∈ S.s, f ω ≠ 0) (hX : ∀ ω ∈ S.s, f ω ≤ X) :
    S.actualExcessExpectation f P =
      ∑ pr ∈ boundedPrimePowerPairs P (Nat.log 2 X) X,
        S.arithmeticDivisibilityMass f (pr.1^pr.2) := by
  rw [S.actualExcessExpectation_eq_divisibility_sum_of_bound f P X hprime hn hX]
  rw [← sum_product (f := fun pr : ℕ × ℕ => S.arithmeticDivisibilityMass f (pr.1^pr.2))]
  exact S.arithmeticDivisibility_sum_eq_filter f (P ×ˢ Icc 2 (Nat.log 2 X))
    (fun pr => pr.1^pr.2) X hn hX

end Sample
end
end LambertDigits.Digits.Foundation.EntropyTransfer
