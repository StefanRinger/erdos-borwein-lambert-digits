import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticData
import LambertDigits.Foundations.Canonical.LambertDigits.Examples.Poisson.RemainderConnection

/-!
# The finite signed V/Q/Ecap code on the same coupled source

The natural code is just the value of the existing finite image code.
The decoder recovers that code exactly, and the original marginal
transports its true arithmetic entropy to the coupled source.
-/

noncomputable section
open Finset Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Resonance.Geometry.Converse
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Transfer

def multiplicativeRemainderNatDecoder {a : ℕ} (d : MStarData a) (eta c : ℝ) (Y s w : ℕ) :
    multiplicativeRemainderCode d eta c Y s :=
  if hw : w < (multiplicativeProtocol d eta c Y s).alphabet.card then ⟨w, hw⟩
  else ⟨0, card_pos.mpr (multiplicativeProtocol d eta c Y s).alphabet_nonempty⟩

theorem multiplicative_remainder_nat_decoder_fin {a : ℕ} (d : MStarData a) (eta c : ℝ) (Y s : ℕ)
    (w : multiplicativeRemainderCode d eta c Y s) :
    multiplicativeRemainderNatDecoder d eta c Y s w.val = w := by
  simp only [multiplicativeRemainderNatDecoder, dif_pos w.isLt]

theorem multiplicative_remainder_nat_decoder_encode {a : ℕ} (d : MStarData a)
    (eta c : ℝ) (Y s n : ℕ) :
    multiplicativeRemainderNatDecoder d eta c Y s
      ((multiplicativeProtocol d eta c Y s).encode n).val =
        (multiplicativeProtocol d eta c Y s).encode n :=
  multiplicative_remainder_nat_decoder_fin d eta c Y s _

def multiplicativeWNat {a : ℕ} (d : MStarData a) (eta c : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD Y))) (omega : ℕ) : ℕ :=
  ((multiplicativeProtocol d eta c Y s.val).encode
    (multiplicativeSourceNat eta c Y s omega)).val

def multiplicativeRemainderAlphabet {a : ℕ} (d : MStarData a) (eta c : ℝ) (Y : ℕ) : Finset ℕ :=
  univ.biUnion fun s : Fin (frameworkModulus (multiplicativeD Y)) =>
    range (multiplicativeProtocol d eta c Y s.val).alphabet.card

theorem multiplicative_w_nat_mem {a : ℕ} (d : MStarData a) (eta c : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD Y))) (omega : ℕ) :
    multiplicativeWNat d eta c Y s omega ∈ multiplicativeRemainderAlphabet d eta c Y := by
  apply mem_biUnion.mpr
  exact ⟨s, mem_univ _, mem_range.mpr ((multiplicativeProtocol d eta c Y s.val).encode
    (multiplicativeSourceNat eta c Y s omega)).isLt⟩

theorem multiplicative_w_nat_decode {a : ℕ} (d : MStarData a) (eta c : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD Y))) (omega : ℕ) :
    multiplicativeRemainderNatDecoder d eta c Y s.val (multiplicativeWNat d eta c Y s omega) =
      (multiplicativeProtocol d eta c Y s.val).encode
        (multiplicativeSourceNat eta c Y s omega) :=
  multiplicative_remainder_nat_decoder_encode d eta c Y s.val _

/-- Exact change of entropy units for the two existing finite samples. -/
def entropySampleInBits {I : Type*} (S : LambertDigits.Digits.Foundation.EntropyTransfer.Sample I) : LambertDigits.Averages.Sample I where
  s := S.s
  w := S.w
  w_nonneg := S.w_nonneg
  sum_w := S.sum_w

theorem entropy_sample_in_bits_entropy {I A : Type*} [DecidableEq A]
    (S : LambertDigits.Digits.Foundation.EntropyTransfer.Sample I) (X : I → A) :
    (entropySampleInBits S).H X = S.H X / log 2 := by
  simp only [LambertDigits.Averages.Sample.H, entropySampleInBits, Sample.H,
    LambertDigits.Averages.Sample.law, Sample.law, negMulLog, mul_neg, neg_mul]

theorem entropy_sample_entropy_fin_val {I : Type*} (S : LambertDigits.Digits.Foundation.EntropyTransfer.Sample I)
    {k : ℕ} (F : I → Fin k) : S.H (fun i => (F i).val) = S.H F := by
  apply le_antisymm
  · apply S.H_le_of_determined
    intro i hi j hj he
    exact congrArg Fin.val he
  · apply S.H_le_of_determined
    intro i hi j hj he
    exact Fin.ext he

theorem multiplicative_w_nat_entropy_eq {a : ℕ} (d : MStarData a) (eta c : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD Y)))
    (hK : Nonempty (multiplicativeCoupling d eta c Y s))
    (hN : 2 * frameworkModulus (multiplicativeD Y) ≤ multiplicativeN Y) :
    discreteEntropyBit (multiplicativeMassNat d eta c Y s) (multiplicativeWNat d eta c Y s) =
      (apSample (multiplicativeN Y) (frameworkModulus (multiplicativeD Y)) s.val
        (framework_modulus_pos _) hN).H
          (signedPaperRemainderField d (multiplicativeD Y) (multiplicativePrimes d Y)
            (frameworkModulus (multiplicativeD Y)) (multiplicativeShifts eta c Y) s.val) / log 2 := by
  let S := apSample (multiplicativeN Y) (frameworkModulus (multiplicativeD Y)) s.val
    (framework_modulus_pos _) hN
  let F := multiplicativeProtocol d eta c Y s.val
  have hsource : imageMass (multiplicativeMassNat d eta c Y s) (multiplicativeSourceNat eta c Y s) =
      samplesMass (entropySampleInBits S) := by
    rw [multiplicative_source_nat_uniform d eta c Y s hK,
      ← LambertDigits.Examples.Poisson.sieve_sample_eq_framework_sample, ModelComparison.probe_eq_apClass]
    funext n
    simp only [samplesMass, entropySampleInBits, S, apSample, Sample.uniformOn, uniformMass, one_div]
  have hh := LambertDigits.Examples.Poisson.discrete_entropy_bit_source_law
    (multiplicative_mass_nat_has_sum d eta c Y s).summable (multiplicativeSourceNat eta c Y s)
    (entropySampleInBits S) hsource (fun n => (F.encode n).val)
  change discreteEntropyBit (multiplicativeMassNat d eta c Y s)
    (fun omega => (F.encode (multiplicativeSourceNat eta c Y s omega)).val) = _
  rw [hh, entropy_sample_in_bits_entropy, entropy_sample_entropy_fin_val S F.encode, F.H_encode S rfl]
  rfl

#print axioms multiplicative_w_nat_decode
#print axioms multiplicative_w_nat_entropy_eq

end LambertDigits.Pisot.Transfer
