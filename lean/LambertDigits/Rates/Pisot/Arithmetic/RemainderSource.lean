import LambertDigits.Rates.Pisot.Arithmetic.ArithmeticData
import LambertDigits.Foundations.Canonical.LambertDigits.Examples.Poisson.RemainderConnection
import LambertDigits.Normality.Divergence.Pisot.RemainderSource

noncomputable section
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Pisot
open Finset Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant LambertDigits.Pisot.Transfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence.Exponential
open scoped Classical BigOperators

namespace LambertDigits.Rates.Pisot.Arithmetic
variable {a : ℕ} (d : MStarDataDiv a) (padding : ℝ)

/-- Exact finite signed remainder coding and entropy transport on the genuine source. -/
def multiplicativeRemainderNatDecoder {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) (Y s w : ℕ) :
    multiplicativeRemainderCode d padding Y s :=
  if hw : w < (multiplicativeProtocol d padding Y s).alphabet.card then ⟨w, hw⟩
  else ⟨0, card_pos.mpr (multiplicativeProtocol d padding Y s).alphabet_nonempty⟩

/-- Exact finite signed remainder coding and entropy transport on the genuine source. -/
theorem multiplicative_remainder_nat_decoder_fin {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) (Y s : ℕ)
    (w : multiplicativeRemainderCode d padding Y s) :
    multiplicativeRemainderNatDecoder d padding Y s w.val = w := by
  simp only [multiplicativeRemainderNatDecoder, dif_pos w.isLt]

/-- Exact finite signed remainder coding and entropy transport on the genuine source. -/
theorem multiplicative_remainder_nat_decoder_encode {a : ℕ} (d : MStarDataDiv a) (padding : ℝ)
    (Y s n : ℕ) :
    multiplicativeRemainderNatDecoder d padding Y s
      ((multiplicativeProtocol d padding Y s).encode n).val =
        (multiplicativeProtocol d padding Y s).encode n :=
  multiplicative_remainder_nat_decoder_fin d padding Y s _

/-- Exact finite signed remainder coding and entropy transport on the genuine source. -/
def multiplicativeWNat {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d padding Y))) (omega : ℕ) : ℕ :=
  ((multiplicativeProtocol d padding Y s.val).encode
    (multiplicativeSourceNat d padding Y s omega)).val

/-- Exact finite signed remainder coding and entropy transport on the genuine source. -/
def multiplicativeRemainderAlphabet {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ) : Finset ℕ :=
  univ.biUnion fun s : Fin (frameworkModulus (multiplicativeD d padding Y)) =>
    range (multiplicativeProtocol d padding Y s.val).alphabet.card

/-- Exact finite signed remainder coding and entropy transport on the genuine source. -/
theorem multiplicative_w_nat_mem {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d padding Y))) (omega : ℕ) :
    multiplicativeWNat d padding Y s omega ∈ multiplicativeRemainderAlphabet d padding Y := by
  apply mem_biUnion.mpr
  exact ⟨s, mem_univ _, mem_range.mpr ((multiplicativeProtocol d padding Y s.val).encode
    (multiplicativeSourceNat d padding Y s omega)).isLt⟩

/-- Exact finite signed remainder coding and entropy transport on the genuine source. -/
theorem multiplicative_w_nat_decode {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d padding Y))) (omega : ℕ) :
    multiplicativeRemainderNatDecoder d padding Y s.val (multiplicativeWNat d padding Y s omega) =
      (multiplicativeProtocol d padding Y s.val).encode
        (multiplicativeSourceNat d padding Y s omega) :=
  multiplicative_remainder_nat_decoder_encode d padding Y s.val _

/-- Exact finite signed remainder coding and entropy transport on the genuine source. -/
theorem multiplicative_w_nat_entropy_eq {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d padding Y)))
    (hK : Nonempty (multiplicativeCoupling d padding Y s))
    (hN : 2 * frameworkModulus (multiplicativeD d padding Y) ≤ multiplicativeN d padding Y) :
    discreteEntropyBit (multiplicativeMassNat d padding Y s) (multiplicativeWNat d padding Y s) =
      (apSample (multiplicativeN d padding Y) (frameworkModulus (multiplicativeD d padding Y)) s.val
        (framework_modulus_pos _) hN).H
          (signedPaperRemainderField d (multiplicativeD d padding Y) (multiplicativePrimes d padding Y)
            (frameworkModulus (multiplicativeD d padding Y)) (multiplicativeShifts d padding Y) s.val) / log 2 := by
  let S := apSample (multiplicativeN d padding Y) (frameworkModulus (multiplicativeD d padding Y)) s.val
    (framework_modulus_pos _) hN
  let F := multiplicativeProtocol d padding Y s.val
  have hsource : imageMass (multiplicativeMassNat d padding Y s) (multiplicativeSourceNat d padding Y s) =
      samplesMass (entropySampleInBits S) := by
    rw [multiplicative_source_nat_uniform d padding Y s hK,
      ← LambertDigits.Examples.Poisson.sieve_sample_eq_framework_sample, ModelComparison.probe_eq_apClass]
    funext n
    simp only [samplesMass, entropySampleInBits, S, apSample, Sample.uniformOn, uniformMass, one_div]
  have hh := LambertDigits.Examples.Poisson.discrete_entropy_bit_source_law
    (multiplicative_mass_nat_has_sum d padding Y s).summable (multiplicativeSourceNat d padding Y s)
    (entropySampleInBits S) hsource (fun n => (F.encode n).val)
  change discreteEntropyBit (multiplicativeMassNat d padding Y s)
    (fun omega => (F.encode (multiplicativeSourceNat d padding Y s omega)).val) = _
  rw [hh, entropy_sample_in_bits_entropy, entropy_sample_entropy_fin_val S F.encode, F.H_encode S rfl]
  rfl

#print axioms multiplicative_w_nat_decode
#print axioms multiplicative_w_nat_entropy_eq

end LambertDigits.Rates.Pisot.Arithmetic
