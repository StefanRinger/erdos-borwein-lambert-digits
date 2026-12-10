import LambertDigits.MultiValue.Model.Exponential.Factorization
import LambertDigits.Normality.Divergence.Exponential.ReadingSites
import LambertDigits.MultiValue.Model.Exponential.ReadOffsets

/-! # Actual coefficient factorization at the shared read offsets

Adapted from `LambertDigits.Normality.Divergence.Exponential.ReadingSites` for `MultiValueData`. Prime valuations and the
full repeated-factor multiset are preserved under every allowed dilation.
-/

namespace LambertDigits.MultiValue.Model.Exponential

noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

variable {rank : ℕ} {a : Fin rank → ℕ}

open LambertDigits.Normality.Divergence.Exponential (large_valuation_mul valuation_mul_sub_left
  primeCountIn_mul_of_not_dvd)

/-- Exact shared-offset identity.
-/
theorem paperLargePrimes_mul {D r n : ℕ} (hr : 0 < r) (hrD : r ≤ D)
    (hn : 0 < n) : paperLargePrimes D (r * n) = paperLargePrimes D n := by
  ext p
  simp only [paperLargePrimes, Finset.mem_filter, Finsupp.mem_support_iff]
  by_cases hpD : D < p
  · rw [large_valuation_mul hr hrD hn hpD]
  · simp [hpD]

/-- Exact shared-offset identity.
-/
theorem paperRepeatedPrimes_mul {D r n : ℕ} (hr : 0 < r) (hrD : r ≤ D)
    (hn : 0 < n) : paperRepeatedPrimes D (r * n) = paperRepeatedPrimes D n := by
  unfold paperRepeatedPrimes
  rw [paperLargePrimes_mul hr hrD hn]
  apply Finset.filter_congr
  intro p hp
  rw [large_valuation_mul hr hrD hn (Finset.mem_filter.mp hp).2]

/-- Exact shared-offset identity.
-/
theorem paperOutsideClassPrimes_mul (d : MultiValueData a) (P : Fin rank → Finset ℕ) (b : Fin rank)
    {D r n : ℕ} (hr : 0 < r) (hrD : r ≤ D) (hn : 0 < n) :
    paperOutsideClassPrimes d D P b (r * n) = paperOutsideClassPrimes d D P b n := by
  unfold paperOutsideClassPrimes
  rw [paperLargePrimes_mul hr hrD hn]

/-- Exact shared-offset identity.
The whole repeated multiset is shared: valuations, class labels,
local values, and their multiplicities agree.
-/
theorem paperRestRecord_repeatedLarge_mul (d : MultiValueData a) (P : Fin rank → Finset ℕ)
    {D r n : ℕ} (hr : 0 < r) (hrD : r ≤ D) (hn : 0 < n) :
    (paperRestRecord d D P (r * n)).repeatedLarge =
      (paperRestRecord d D P n).repeatedLarge := by
  change (paperRepeatedPrimes D (r * n)).val.map
      (fun p => ((r * n).factorization p, paperClassLabel d p,
        d.G p ((r * n).factorization p))) =
    (paperRepeatedPrimes D n).val.map
      (fun p => (n.factorization p, paperClassLabel d p, d.G p (n.factorization p)))
  rw [paperRepeatedPrimes_mul hr hrD hn]
  apply Multiset.map_congr rfl
  intro p hp
  have hpL : p ∈ paperLargePrimes D n :=
    (Finset.mem_filter.mp (show p ∈ paperRepeatedPrimes D n from hp)).1
  rw [large_valuation_mul hr hrD hn (Finset.mem_filter.mp hpL).2]

/-- Exact shared-offset identity.
Evaluation at the common offset with dilation r is exactly evaluation
at the argument being read with dilation one.
-/
theorem paperRestRecord_value_mul (d : MultiValueData a) (P : Fin rank → Finset ℕ)
    {D r n : ℕ} (hr : 0 < r) (hrD : r ≤ D) (hn : 0 < n) :
    (paperRestRecord d D P (r * n)).value d r =
      (paperRestRecord d D P n).value d 1 := by
  have hV : (paperRestRecord d D P (r * n)).outsideClassCount =
      (paperRestRecord d D P n).outsideClassCount := by
    funext b
    change (paperOutsideClassPrimes d D P b (r * n)).card =
      (paperOutsideClassPrimes d D P b n).card
    rw [paperOutsideClassPrimes_mul d P b hr hrD hn]
  unfold PaperRestRecord.value
  rw [hV, paperRestRecord_repeatedLarge_mul d P hr hrD hn]
  congr 1
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  rw [paperRestRecord_smallValuation d D P (r * n) p (Nat.mem_primesLE.mp hp).1,
    paperRestRecord_smallValuation d D P n p (Nat.mem_primesLE.mp hp).1,
    valuation_mul_sub_left hr hn]
  simp

/-- Exact shared-offset identity.
The complete structure identity at the common arithmetic offset,
before any remainder encoding or probabilistic statement.
-/
theorem coeff_eq_offsetCount_mul_paperRest (d : MultiValueData a)
    (D : ℕ) (P : Fin rank → Finset ℕ) (r n : ℕ) (hr : 0 < r) (hrD : r ≤ D) (hn : 0 < n)
    (hS : ∀ p ∈ d.S₀, p ≤ D)
    (hP : ∀ b, ∀ p ∈ P b, p ∈ d.P b) (hPD : ∀ b, ∀ p ∈ P b, D < p) :
    (d.coeff n : ℝ) =
      (∏ b : Fin rank, (a b : ℝ) ^ ((P b).filter (fun p => p ∣ r * n)).card) *
        (paperRestRecord d D P (r * n)).value d r := by
  have hcount (b : Fin rank) :
      ((P b).filter (fun p => p ∣ r * n)).card = ((P b).filter (fun p => p ∣ n)).card :=
    primeCountIn_mul_of_not_dvd (P b) (fun p hp => d.P_prime b p (hP b p hp)) r n
      (fun p hp => Nat.not_dvd_of_pos_of_lt hr (lt_of_le_of_lt hrD (hPD b p hp)))
  simp_rw [hcount]
  rw [paperRestRecord_value_mul d P hr hrD hn]
  exact coeff_eq_class_counts_mul_paperRest d D P n hn hS hP hPD

namespace ModelData

variable {d : MultiValueData a} (C : ModelData d)

/-- Exact shared-offset identity.
The small valuations at the argument actually read are the valuations
recorded at the common offset minus the valuations of the dilation.
-/
theorem actual_read_valuation (Y s n p : ℕ)
    (r : C.Dilation Y) (j : ↥(Ioc 0 (C.J Y)))
    (hdQ : (r : ℕ) ∣ C.Q Y)
    (hn : n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s) :
    (ceilIndex (r : ℕ) n + (j : ℕ)).factorization p =
      (n + (C.site Y s r j : ℕ)).factorization p - (r : ℕ).factorization p := by
  rw [C.actual_read_numerator Y s n r j hdQ hn]
  symm
  apply valuation_mul_sub_left (C.dilation_pos r)
  have hj := (Finset.mem_Ioc.mp j.property).1
  omega

/-- Exact shared-offset identity.
The coefficient identity with a common offset record,
the same site, the same full active count, and the same actual
multi-value coefficient as in the exponential model.
-/
theorem coeff_eq_count_mul_paperRest (Y s n : ℕ)
    (r : C.Dilation Y) (j : ↥(Ioc 0 (C.J Y)))
    (hS : ∀ p ∈ d.S₀, p ≤ C.D Y)
    (hDw : C.D Y ≤ C.w Y) (hdQ : (r : ℕ) ∣ C.Q Y)
    (hn : n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s) :
    (d.coeff (ceilIndex (r : ℕ) n + (j : ℕ)) : ℝ) =
      (∏ b : Fin rank, (a b : ℝ) ^ C.counts Y n (C.site Y s r j, b)) *
        (paperRestRecord d (C.D Y) (C.primes Y)
          (n + (C.site Y s r j : ℕ))).value d (r : ℕ) := by
  change (d.coeff (ceilIndex (r : ℕ) n + (j : ℕ)) : ℝ) =
    (∏ b : Fin rank, (a b : ℝ) ^
      ((C.primes Y b).filter (fun p => p ∣ n + (C.site Y s r j : ℕ))).card) *
      (paperRestRecord d (C.D Y) (C.primes Y)
        (n + (C.site Y s r j : ℕ))).value d (r : ℕ)
  rw [C.actual_read_numerator Y s n r j hdQ hn]
  apply coeff_eq_offsetCount_mul_paperRest d (C.D Y) (C.primes Y) (r : ℕ)
    (ceilIndex (r : ℕ) n + (j : ℕ)) (C.dilation_pos r) (Finset.mem_Ioc.mp r.property).2
  · have hj := (Finset.mem_Ioc.mp j.property).1
    omega
  · exact hS
  · intro b p hp
    exact ((mem_activePrimeWindow (d.P b) (C.w Y) p (C.z Y)).mp hp).2.1
  · intro b p hp
    exact hDw.trans_lt ((mem_activePrimeWindow (d.P b) (C.w Y) p (C.z Y)).mp hp).2.2.1

/-- Exact shared-offset identity.
If a finite remainder code decodes the actual common records at the
offsets actually read, the coefficient identity follows.
Decoding depends on the offset and is shared by all dilations.
No assumption is made at offsets that are not read.
-/
theorem coefficient_identity_of_paperRecord_encoding {B : ℕ}
    (hframe : C.FrameConditions B)
    (hS : ∀ᶠ Y in atTop, ∀ p ∈ d.S₀, p ≤ C.D Y)
    (decode : ∀ Y s, C.Remainder Y s → C.ReadOffset Y → PaperRestRecord rank (C.D Y))
    (hrecord : ∀ᶠ Y in atTop, ∀ s ∈ range (C.Q Y),
      ∀ n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s,
      ∀ r : C.Dilation Y, ∀ j : ↥(Ioc 0 (C.J Y)),
        paperRestRecord d (C.D Y) (C.primes Y) (n + (C.site Y s r j : ℕ)) =
          decode Y s (C.remainder Y s n) (C.site Y s r j))
    (hcoefficient : ∀ Y s w r j,
      C.coefficient Y s w r j = (decode Y s w (C.site Y s r j)).value d (r : ℕ)) :
    C.CoefficientIdentity := by
  filter_upwards [hframe.dilation_dvd_modulus, hframe.small_dilations, hS, hrecord]
    with Y hQ hw hS hdecode
  intro s hs n hn r j
  rw [C.coeff_eq_count_mul_paperRest Y s n r j hS hw (hQ r) hn,
    hdecode s hs n hn r j, hcoefficient]

end ModelData

end

end LambertDigits.MultiValue.Model.Exponential
