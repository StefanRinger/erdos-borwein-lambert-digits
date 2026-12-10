import LambertDigits.MultiValue.Model.Pisot.ArithmeticData
import LambertDigits.Normality.Divergence.Pisot.RemainderSource
import LambertDigits.Foundations.Canonical.LambertDigits.Examples.Poisson.RemainderConnection

noncomputable section
open Finset Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant LambertDigits.Pisot.Transfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Normality.Divergence.Pisot (entropySampleInBits entropy_sample_in_bits_entropy entropy_sample_entropy_fin_val)
open scoped Classical BigOperators

namespace LambertDigits.MultiValue.Model.Pisot
variable {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)

/-- Exact finite signed remainder coding and entropy transport on the genuine source.
-/
def multiplicativeRemainderNatDecoder {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) (Y s w : ℕ) :
    multiplicativeRemainderCode d Y s :=
  if hw : w < (multiplicativeProtocol d Y s).alphabet.card then ⟨w, hw⟩
  else ⟨0, card_pos.mpr (multiplicativeProtocol d Y s).alphabet_nonempty⟩

/-- Exact finite signed remainder coding and entropy transport on the genuine source.
-/
theorem multiplicative_remainder_nat_decoder_fin {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) (Y s : ℕ)
    (w : multiplicativeRemainderCode d Y s) :
    multiplicativeRemainderNatDecoder d Y s w.val = w := by
  simp only [multiplicativeRemainderNatDecoder, dif_pos w.isLt]

/-- Exact finite signed remainder coding and entropy transport on the genuine source.
-/
theorem multiplicative_remainder_nat_decoder_encode {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (Y s n : ℕ) :
    multiplicativeRemainderNatDecoder d Y s
      ((multiplicativeProtocol d Y s).encode n).val =
        (multiplicativeProtocol d Y s).encode n :=
  multiplicative_remainder_nat_decoder_fin d Y s _

/-- Exact finite signed remainder coding and entropy transport on the genuine source.
-/
def multiplicativeWNat {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d Y))) (omega : ℕ) : ℕ :=
  ((multiplicativeProtocol d Y s.val).encode
    (multiplicativeSourceNat d Y s omega)).val

/-- Exact finite signed remainder coding and entropy transport on the genuine source.
-/
def multiplicativeRemainderAlphabet {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) (Y : ℕ) : Finset ℕ :=
  univ.biUnion fun s : Fin (frameworkModulus (multiplicativeD d Y)) =>
    range (multiplicativeProtocol d Y s.val).alphabet.card

/-- Exact finite signed remainder coding and entropy transport on the genuine source.
-/
theorem multiplicative_w_nat_mem {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d Y))) (omega : ℕ) :
    multiplicativeWNat d Y s omega ∈ multiplicativeRemainderAlphabet d Y := by
  apply mem_biUnion.mpr
  exact ⟨s, mem_univ _, mem_range.mpr ((multiplicativeProtocol d Y s.val).encode
    (multiplicativeSourceNat d Y s omega)).isLt⟩

/-- Exact finite signed remainder coding and entropy transport on the genuine source.
-/
theorem multiplicative_w_nat_decode {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d Y))) (omega : ℕ) :
    multiplicativeRemainderNatDecoder d Y s.val (multiplicativeWNat d Y s omega) =
      (multiplicativeProtocol d Y s.val).encode
        (multiplicativeSourceNat d Y s omega) :=
  multiplicative_remainder_nat_decoder_encode d Y s.val _

/-- Exact finite signed remainder coding and entropy transport on the genuine source.
-/
theorem multiplicative_w_nat_entropy_eq {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d Y)))
    (hK : Nonempty (multiplicativeCoupling d Y s))
    (hN : 2 * frameworkModulus (multiplicativeD d Y) ≤ multiplicativeN d Y) :
    discreteEntropyBit (multiplicativeMassNat d Y s) (multiplicativeWNat d Y s) =
      (apSample (multiplicativeN d Y) (frameworkModulus (multiplicativeD d Y)) s.val
        (framework_modulus_pos _) hN).H
          (signedPaperRemainderField d (multiplicativeD d Y) (multiplicativeClassPrimes d Y)
            (frameworkModulus (multiplicativeD d Y)) (multiplicativeShifts d Y) s.val) / log 2 := by
  let S := apSample (multiplicativeN d Y) (frameworkModulus (multiplicativeD d Y)) s.val
    (framework_modulus_pos _) hN
  let F := multiplicativeProtocol d Y s.val
  have hsource : imageMass (multiplicativeMassNat d Y s) (multiplicativeSourceNat d Y s) =
      samplesMass (entropySampleInBits S) := by
    rw [multiplicative_source_nat_uniform d Y s hK,
      ← LambertDigits.Examples.Poisson.sieve_sample_eq_framework_sample, ModelComparison.probe_eq_apClass]
    funext n
    simp only [samplesMass, entropySampleInBits, S, apSample, Sample.uniformOn, uniformMass, one_div]
  have hh := LambertDigits.Examples.Poisson.discrete_entropy_bit_source_law
    (multiplicative_mass_nat_has_sum d Y s).summable (multiplicativeSourceNat d Y s)
    (entropySampleInBits S) hsource (fun n => (F.encode n).val)
  change discreteEntropyBit (multiplicativeMassNat d Y s)
    (fun omega => (F.encode (multiplicativeSourceNat d Y s omega)).val) = _
  rw [hh, entropy_sample_in_bits_entropy, entropy_sample_entropy_fin_val S F.encode, F.H_encode S rfl]
  rfl

#print axioms multiplicative_w_nat_decode
#print axioms multiplicative_w_nat_entropy_eq

end LambertDigits.MultiValue.Model.Pisot
