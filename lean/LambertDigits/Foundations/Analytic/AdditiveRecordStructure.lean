import LambertDigits.Foundations.Analytic.SignedRecordStructure
import LambertDigits.Resonance.ZeroBlocks.Coefficients

/-! the additive the corresponding statement formulation has literally the dummy
payload b_p(v)=1 at all repeated large primes. The fixed auxiliary
data use a=2 solely to apply existing general record adapters.
Their coefficient series is never presented as the additive series;
only the actual prime counts, valuations, and dummy records occur
in the conclusion.
-/

noncomputable section
open Finset LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Resonance.Geometry.Converse
open scoped Classical

namespace LambertDigits.Foundations.Analytic

/-- A fixed local carrier: repeated prime powers have exactly the
paper's additive dummy payload one, while first powers permit reuse of
the existing general local-record type. -/
def additiveDummyLocalData : LambertDigits.Resonance.ZeroBlocks.MData 2 where
  two_le_a := by decide
  G := fun v => if v = 1 then 2 else 1
  G_zero := by simp
  G_one := by simp
  K := 2
  two_le_K := le_rfl
  growth := by
    intro v
    by_cases hv : v = 1
    · simp [hv]
    · simp only [if_neg hv, Nat.cast_one]
      exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

/-- Paper: lem:structure (Lemma F.1(b)), the fixed full-prime carrier
whose actual repeated-prime records have dummy numerical payload one. -/
def additiveRecordData : MStarDataDiv 2 :=
  MStarDataDiv.ofMertens additiveDummyLocalData.toStar

/-- Paper: lem:structure (Lemma F.1(b)), every prime is active and
the exceptional set is empty in the actual additive record. -/
theorem additiveRecordDataLiteral :
    additiveRecordData.P₀ = {p : ℕ | p.Prime} ∧ additiveRecordData.S₀ = ∅ :=
  ⟨rfl, rfl⟩

/-- Paper: lem:structure (Lemma F.1(b)), the multiset payload is
literally (v,true,1), with the original valuations and their multiplicities. -/
theorem additiveRepeatedPayload (D : ℕ) (P : Finset ℕ) (n : ℕ) :
    (paperRestRecord additiveRecordData D P n).repeatedLarge =
      (LambertDigits.Normality.Divergence.Exponential.paperRepeatedPrimes D n).val.map (fun p => (n.factorization p, true, 1)) := by
  change ((LambertDigits.Normality.Divergence.Exponential.paperRepeatedPrimes D n).val.map
    (fun p => (n.factorization p, decide (p ∈ additiveRecordData.P₀),
      additiveRecordData.G p (n.factorization p)))) = _
  apply Multiset.map_congr rfl
  intro p hp
  have hpR : p ∈ LambertDigits.Normality.Divergence.Exponential.paperRepeatedPrimes D n := hp
  have hpL := (mem_filter.mp hpR).1
  have hpprime := LambertDigits.Normality.Divergence.Exponential.paperLargePrimes_prime hpL
  have hv := (mem_filter.mp hpR).2
  have hv1 : n.factorization p ≠ 1 := by omega
  have hactive : p ∈ additiveRecordData.P₀ := hpprime
  have hvalue : additiveRecordData.G p (n.factorization p) = 1 := by
    change (if n.factorization p = 1 then 2 else 1) = 1
    rw [if_neg hv1]
  simp only [hactive, decide_true, hvalue]

/-- Paper: lem:structure, lem:active-structure (Lemma F.1(a,b,d)),
the literal additive omega/Omega identities reconstructed from the same
signed V/Q/Ecap record, with dummy payload one and arbitrary signed row index. -/
theorem signedAdditiveStructure {N Q D r n s : ℕ}
    (P : Finset ℕ) (hQ : 0 < Q) (hQeq : Q = LambertDigits.Foundations.Entropy.frameworkModulus D)
    (hr : 2 ≤ r) (hrD : r ≤ D) (hn : n ∈ apClass N Q s) (j : ℤ)
    (hm : 1 ≤ LambertDigits.Pisot.Transfer.activeRowsValue r n j)
    (hP : ∀ p ∈ P, p.Prime) (hPD : ∀ p ∈ P, D < p) :
    let m := (LambertDigits.Pisot.Transfer.activeRowsValue r n j).toNat
    let t := LambertDigits.Pisot.Transfer.activeRowsOffset r s j
    let W := Pisot.signedPaperRemainder additiveRecordData D P Q s t n
    let R := W.expand Q (s + LambertDigits.Pisot.Transfer.signedRemainderRepresentative Q t) 0
    ArithmeticFunction.cardDistinctFactors m =
      primeCountIn P (LambertDigits.Pisot.Transfer.signedArithmeticValue n t) +
        R.outsideActiveCount + offsetActiveCorrection {p : ℕ | p.Prime} D r s t ∧
    ArithmeticFunction.cardFactors m =
      primeCountIn P (LambertDigits.Pisot.Transfer.signedArithmeticValue n t) +
        R.outsideActiveCount + offsetActiveCorrection {p : ℕ | p.Prime} D r s t +
          recordExcess R r ∧
    (Squarefree m → recordExcess R r = 0) := by
  have hh := signedMultiplicativeStructure additiveRecordData P hQ hQeq hr hrD hn j hm
    (by intro p hp; simp only [additiveRecordDataLiteral.2, Finset.notMem_empty] at hp) hP hPD
  dsimp only at hh ⊢
  rw [additiveRecordDataLiteral.1, activeFactorCountAllPrimes] at hh
  refine ⟨hh.1, ?_, hh.2.2.2.2.1⟩
  have hbalance := Nat.sub_add_cancel
    (LambertDigits.Profiles.Adaptive.distinctFactorsLeFactors (LambertDigits.Pisot.Transfer.activeRowsValue r n j).toNat)
  have he := hh.2.1
  unfold LambertDigits.Profiles.Adaptive.omegaExcess at he
  omega

/-- Paper: lem:structure (Lemma F.1), at every sufficiently large
frame every retained dilation satisfies the finite record adapter's bound. -/
theorem retainedDilationAtLeastTwo {D r : ℕ} (hD : 4 ≤ D)
    (hr : r ∈ Ioc (D / 2) D) : 2 ≤ r := by
  have hh := (mem_Ioc.mp hr).1
  omega

end LambertDigits.Foundations.Analytic

#check @LambertDigits.Foundations.Analytic.additiveRecordDataLiteral
#print axioms LambertDigits.Foundations.Analytic.additiveRecordDataLiteral
#check @LambertDigits.Foundations.Analytic.additiveRepeatedPayload
#print axioms LambertDigits.Foundations.Analytic.additiveRepeatedPayload
#check @LambertDigits.Foundations.Analytic.signedAdditiveStructure
#print axioms LambertDigits.Foundations.Analytic.signedAdditiveStructure
#check @LambertDigits.Foundations.Analytic.retainedDilationAtLeastTwo
#print axioms LambertDigits.Foundations.Analytic.retainedDilationAtLeastTwo
