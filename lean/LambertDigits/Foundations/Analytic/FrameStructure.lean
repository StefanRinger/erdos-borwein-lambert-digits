import LambertDigits.Foundations.Analytic.AdditiveRecordStructure
import LambertDigits.Normality.Divergence.Pisot.Parameters
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ExponentialParameter

/-! the final the corresponding statement framework conditions follow from the existing
scale results. No abstract structure assumptions remain in the
asymptotic conclusion. The source, actual active prime window, all
signed j, and m>=1 remain those of the paper. These statements do
not depend on eta_0 or B at all.
-/

noncomputable section
open Finset Filter LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology

namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:structure (Lemma F.1(a-d)), the literal multiplicative
conclusion, with every coordinate decoded from the same signed record. -/
def MultiplicativeStructureAt {a : ℕ} (d : MStarDataDiv a)
    (D : ℕ) (P : Finset ℕ) (Q r n s : ℕ) (j : ℤ) : Prop :=
  let m := (LambertDigits.Pisot.Transfer.activeRowsValue r n j).toNat
  let t := LambertDigits.Pisot.Transfer.activeRowsOffset r s j
  let W := Pisot.signedPaperRemainder d D P Q s t n
  let R := W.expand Q (s + LambertDigits.Pisot.Transfer.signedRemainderRepresentative Q t) 0
  activeFactorCount d.P₀ m =
      primeCountIn P (LambertDigits.Pisot.Transfer.signedArithmeticValue n t) +
        R.outsideActiveCount + offsetActiveCorrection d.P₀ D r s t ∧
  recordExcess R r = LambertDigits.Profiles.Adaptive.omegaExcess m ∧
  (d.coeff m : ℝ) =
    (a : ℝ) ^ primeCountIn P (LambertDigits.Pisot.Transfer.signedArithmeticValue n t) * R.value d r ∧
  IntegerPowerLocalization a (R.value d r) ∧
  (Squarefree m → recordExcess R r = 0) ∧
  (RoughAt D m → Squarefree m → R.value d r =
    (d.coeff 1 : ℝ) * (a : ℝ) ^ R.outsideActiveCount)

/-- Paper: lem:structure, lem:active-structure (Lemma F.1(a-d)), the
full multiplicative frame at every sufficiently large actual output scale.
The threshold precedes all residues, positive source points, dilations,
and signed row indices; the cofactor is only required to be at least one. -/
theorem multiplicativeFrameStructure {a : ℕ} (d : MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop, ∀ s n r : ℕ,
      r ∈ Ioc (ActiveParameters.D d Y / 2) (ActiveParameters.D d Y) →
      n ∈ apClass (ActiveParameters.N d Y) (ActiveParameters.Q d Y) s →
      ∀ j : ℤ, 1 ≤ LambertDigits.Pisot.Transfer.activeRowsValue r n j →
      MultiplicativeStructureAt d (ActiveParameters.D d Y)
        (ActiveParameters.primes d Y) (ActiveParameters.Q d Y) r n s j := by
  filter_upwards [
    (ActiveParameters.D_tendsto d).eventually_ge_atTop 4,
    (ActiveParameters.D_tendsto d).eventually_ge_atTop (d.S₀.sup id),
    d.eventually_activeWindowPrimes_gt_dilation] with Y hD hS hlarge
  intro s n r hr hn j hm
  have hr2 := retainedDilationAtLeastTwo hD hr
  have hQeq : ActiveParameters.Q d Y =
      LambertDigits.Foundations.Entropy.frameworkModulus (ActiveParameters.D d Y) :=
    (Pisot.framework_modulus_eq_dilation_crt_modulus _).symm
  exact signedMultiplicativeStructure d (ActiveParameters.primes d Y)
    (ActiveParameters.Q_pos d Y) hQeq hr2 (mem_Ioc.mp hr).2 hn j hm
    (fun p hp => (Finset.le_sup (f := id) hp).trans hS)
    (fun p hp => ((d.mem_activeWindowPrimes_nat Y p).mp hp).2.1)
    hlarge

/-- Paper: lem:structure (Lemma F.1(a,b,d)), the additive conclusion
uses the original omega and Omega and the paper's dummy-payload record. -/
def AdditiveStructureAt (D : ℕ) (P : Finset ℕ) (Q r n s : ℕ) (j : ℤ) : Prop :=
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
  (Squarefree m → recordExcess R r = 0)

/-- Paper: lem:structure, lem:active-structure (Lemma F.1(a,b,d)),
the full additive frame with lambda=loglogY. All primes are active and
the numerical payload at every repeated prime is exactly one. -/
theorem additiveFrameStructure :
    ∀ᶠ Y : ℕ in atTop, ∀ s n r : ℕ,
      r ∈ Ioc (ExponentialParameters.D Y / 2) (ExponentialParameters.D Y) →
      n ∈ apClass (ExponentialParameters.N Y) (ExponentialParameters.Q Y) s →
      ∀ j : ℤ, 1 ≤ LambertDigits.Pisot.Transfer.activeRowsValue r n j →
      AdditiveStructureAt (ExponentialParameters.D Y)
        (LambertDigits.Resonance.ZeroBlocks.activePrimeWindow {p : ℕ | p.Prime}
          (ExponentialParameters.w Y) (ExponentialParameters.z Y))
        (ExponentialParameters.Q Y) r n s j := by
  filter_upwards [ExponentialParameters.D_tendsto.eventually_ge_atTop 4,
    ExponentialParameters.D_le_w_eventually] with Y hD hDw
  intro s n r hr hn j hm
  have hr2 := retainedDilationAtLeastTwo hD hr
  have hQeq : ExponentialParameters.Q Y =
      LambertDigits.Foundations.Entropy.frameworkModulus (ExponentialParameters.D Y) :=
    (Pisot.framework_modulus_eq_dilation_crt_modulus _).symm
  exact signedAdditiveStructure _ (ExponentialParameters.Q_pos Y) hQeq
    hr2 (mem_Ioc.mp hr).2 hn j hm
    (fun p hp => ((LambertDigits.Resonance.ZeroBlocks.mem_activePrimeWindow _ _ p _).mp hp).1)
    (fun p hp => hDw.trans_lt
      ((LambertDigits.Resonance.ZeroBlocks.mem_activePrimeWindow _ _ p _).mp hp).2.2.1)

end LambertDigits.Foundations.Analytic

#check @LambertDigits.Foundations.Analytic.multiplicativeFrameStructure
#print axioms LambertDigits.Foundations.Analytic.multiplicativeFrameStructure
#check @LambertDigits.Foundations.Analytic.additiveFrameStructure
#print axioms LambertDigits.Foundations.Analytic.additiveFrameStructure
