import LambertDigits.Foundations.Analytic.FrameStructure

/-!
# Local structure on the original integer source

The auxiliary natural AP interval is eliminated.  Every actual source integer
at least two is admitted using its genuine modulus congruence, independently
of any real interval or output scale from which it was sampled.
-/

noncomputable section
open Finset LambertDigits.Digits.Foundation.Resonant LambertDigits.Normality.Divergence
open scoped Classical

namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:structure, lem:active-structure (Lemma F.1(a-d)),
F:structure, the full local multiplicative structure with
no auxiliary interval scale.  The integer source may come from any real
sampling interval; its actual residue and signed row value are retained.
-/
theorem multiplicativeSourceStructure {a Q D r n s : ℕ}
    (d : MStarDataDiv a) (P : Finset ℕ) (hQ : 0 < Q)
    (hQeq : Q = LambertDigits.Foundations.Entropy.frameworkModulus D) (hr : 2 ≤ r) (hrD : r ≤ D)
    (hn : 2 ≤ n) (hns : Nat.ModEq Q n s) (j : ℤ)
    (hm : 1 ≤ LambertDigits.Pisot.Transfer.activeRowsValue r n j)
    (hS : ∀ p ∈ d.S₀, p ≤ D)
    (hP : ∀ p ∈ P, p ∈ d.P₀) (hPD : ∀ p ∈ P, D < p) :
    MultiplicativeStructureAt d D P Q r n s j := by
  have hsource : n ∈ apClass (n - 1) Q s := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hns⟩
  exact signedMultiplicativeStructure d P hQ hQeq hr hrD hsource j hm hS hP hPD

/-- Paper: lem:structure, lem:active-structure (Lemma F.1(a,b,d)),
the full local additive omega/Omega structure from the literal dummy-payload
record.  No auxiliary interval scale or integer-valued output scale is assumed. -/
theorem additiveSourceStructure {Q D r n s : ℕ}
    (P : Finset ℕ) (hQ : 0 < Q) (hQeq : Q = LambertDigits.Foundations.Entropy.frameworkModulus D)
    (hr : 2 ≤ r) (hrD : r ≤ D) (hn : 2 ≤ n) (hns : Nat.ModEq Q n s)
    (j : ℤ) (hm : 1 ≤ LambertDigits.Pisot.Transfer.activeRowsValue r n j)
    (hP : ∀ p ∈ P, p.Prime) (hPD : ∀ p ∈ P, D < p) :
    AdditiveStructureAt D P Q r n s j := by
  have hsource : n ∈ apClass (n - 1) Q s := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hns⟩
  exact signedAdditiveStructure P hQ hQeq hr hrD hsource j hm hP hPD

end LambertDigits.Foundations.Analytic

#check @LambertDigits.Foundations.Analytic.multiplicativeSourceStructure
#print axioms LambertDigits.Foundations.Analytic.multiplicativeSourceStructure
#check @LambertDigits.Foundations.Analytic.additiveSourceStructure
#print axioms LambertDigits.Foundations.Analytic.additiveSourceStructure
