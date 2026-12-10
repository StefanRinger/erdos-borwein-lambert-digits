import LambertDigits.Normality.Divergence.Exponential.RemainderRecords
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RemainderEntropy

/-! Selective data adapters for the already proved finite Gibbs coding theorem. -/
noncomputable section
open Finset Real LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical
namespace LambertDigits.Normality.Divergence
namespace MStarDataDiv

def majorantBase {a : ℕ} (d : MStarDataDiv a) : ℕ := ⌈d.K⌉₊

/-- Paper: lem:Frest (Lemma F.3), the integer coding majorant. -/
theorem two_le_majorantBase {a : ℕ} (d : MStarDataDiv a) : 2 ≤ d.majorantBase := by
  have h : (2 : ℝ) ≤ (d.majorantBase : ℝ) :=
    d.two_le_K.trans (Nat.le_ceil d.K)
  exact_mod_cast h

end MStarDataDiv
namespace Exponential.RecordEntropy
open LambertDigits.Resonance.Geometry.Converse.RemainderEntropy

/-- Paper: lem:Frest (Lemma F.3), exact decorated remainder coding. -/
theorem value_le_payloadBound {a : ℕ} (d : MStarDataDiv a) {v h : ℕ}
    (hv : 2 ≤ v) (hh : (h : ℝ) ≤ d.K ^ v) :
    h ≤ payloadBound d.majorantBase v := by
  have hK : 0 ≤ d.K := by linarith [d.two_le_K]
  have hceil : (h : ℝ) ≤ (d.majorantBase : ℝ) ^ v :=
    hh.trans (pow_le_pow_left₀ hK (Nat.le_ceil d.K) v)
  have hn : h ≤ d.majorantBase ^ v := by exact_mod_cast hceil
  exact hn.trans (Nat.pow_le_pow_right
    (by have := d.two_le_majorantBase; omega) (by omega : v ≤ 2 * (v - 1)))

/-- Paper: lem:Frest (Lemma F.3), exact decorated remainder coding. -/
theorem entropy_mstar_repeated_le_mean {Ω : Type*} (S : Sample Ω)
    {a : ℕ} (d : MStarDataDiv a) (R : Ω → RepeatRecord)
    (hvalid : ∀ i ∈ S.s, ∀ x ∈ R i, 2 ≤ x.1)
    (hgrowth : ∀ i ∈ S.s, ∀ x ∈ R i, (x.2.2 : ℝ) ≤ d.K ^ x.1)
    {mu : ℝ} (hmu : 0 < mu)
    (hmean : S.expectation (fun i => (excessWeight (R i) : ℝ)) ≤ mu) :
    S.H R ≤ natMeanEntropyBound mu + mu * log (8 * d.majorantBase ^ 2 : ℕ) := by
  apply entropy_repeated_le_mean S (by have := d.two_le_majorantBase; omega)
    R hvalid _ hmu hmean
  intro i hi x hx
  exact value_le_payloadBound d (hvalid i hi x hx) (hgrowth i hi x hx)

/-- Paper: lem:Frest (Lemma F.3), exact decorated remainder coding. -/
theorem excessWeight_paperRestRecord {a : ℕ} (d : MStarDataDiv a)
    (D : ℕ) (P : Finset ℕ) (n : ℕ) :
    excessWeight (paperRestRecord d D P n).repeatedLarge =
      ∑ p ∈ paperLargePrimes D n, (n.factorization p - 1) := by
  unfold excessWeight paperRestRecord
  simp only [Multiset.map_map, Function.comp_def, Finset.sum_map_val]
  unfold paperRepeatedPrimes
  rw [sum_filter]
  apply sum_congr rfl
  intro p hp
  split_ifs with hv
  · rfl
  · omega

#print axioms value_le_payloadBound
#print axioms entropy_mstar_repeated_le_mean
#print axioms excessWeight_paperRestRecord
end Exponential.RecordEntropy
end LambertDigits.Normality.Divergence
