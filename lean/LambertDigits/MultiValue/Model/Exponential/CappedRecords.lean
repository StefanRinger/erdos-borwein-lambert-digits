import LambertDigits.MultiValue.Model.Exponential.ReadingSites
import LambertDigits.Normality.Divergence.Exponential.CappedRecords

/-! # Exact capped records with one outside count per prime class

The class-free small-prime codec is reused from the existing theorem.
Only the actual outside vector and repeated labels are enlarged.
-/

namespace LambertDigits.MultiValue.Model.Exponential
noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Normality.Divergence.Exponential (paperEcap decodePaperSmall decodePaperSmall_correct)
open scoped Classical
variable {rank : ℕ} {a : Fin rank → ℕ}

/-- Exact capped local-valuation record.
Now exactly V, Q, and Ecap; the full small valuations are no longer
a field of this record.
-/
structure PaperEcapRestRecord (rank D : ℕ) where
  outsideClassCount : Fin rank → ℕ
  repeatedLarge : Multiset (ℕ × Option (Fin rank) × ℕ)
  ecap : Finset (ℕ × ℕ)
  deriving DecidableEq

def paperEcapRestRecord (d : MultiValueData a) (D : ℕ) (P : Fin rank → Finset ℕ)
    (Q s t n : ℕ) : PaperEcapRestRecord rank D where
  outsideClassCount := (paperRestRecord d D P (n + t)).outsideClassCount
  repeatedLarge := (paperRestRecord d D P (n + t)).repeatedLarge
  ecap := paperEcap D Q s t n

def PaperEcapRestRecord.expand {D : ℕ} (w : PaperEcapRestRecord rank D)
    (Q s t : ℕ) : PaperRestRecord rank D where
  outsideClassCount := w.outsideClassCount
  repeatedLarge := w.repeatedLarge
  smallValuations := decodePaperSmall D Q s t w.ecap

/-- Exact capped local-valuation record.
On the actual AP sample, the compressed literal paper record
reconstructs the entire record used for F:structure.
-/
theorem paperEcapRestRecord_expand (d : MultiValueData a)
    {N Q D s t n : ℕ} (P : Fin rank → Finset ℕ)
    (hQ : 0 < Q) (hn : n ∈ LambertDigits.Digits.Foundation.Resonant.apClass N Q s) :
    (paperEcapRestRecord d D P Q s t n).expand Q s t =
      paperRestRecord d D P (n + t) := by
  unfold PaperEcapRestRecord.expand paperEcapRestRecord paperRestRecord
  congr 1
  funext p
  exact decodePaperSmall_correct hQ hn p

namespace ModelData

variable {d : MultiValueData a} (C : ModelData d)

/-- Exact capped local-valuation record.
F:structure at the actual reading site, with exactly V, Q, and Ecap
at the common offset. The small valuation is reconstructed from s+t and Ecap.
-/
theorem coeff_eq_count_mul_paperEcap (Y s n : ℕ)
    (r : C.Dilation Y) (j : ↥(Ioc 0 (C.J Y)))
    (hS : ∀ p ∈ d.S₀, p ≤ C.D Y)
    (hDw : C.D Y ≤ C.w Y) (hdQ : (r : ℕ) ∣ C.Q Y) (hQ : 0 < C.Q Y)
    (hn : n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s) :
    (d.coeff (ceilIndex (r : ℕ) n + (j : ℕ)) : ℝ) =
      (∏ b : Fin rank, (a b : ℝ) ^ C.counts Y n (C.site Y s r j, b)) *
        ((paperEcapRestRecord d (C.D Y) (C.primes Y) (C.Q Y) s
          (C.site Y s r j : ℕ) n).expand (C.Q Y) s
            (C.site Y s r j : ℕ)).value d (r : ℕ) := by
  rw [paperEcapRestRecord_expand d (C.primes Y) hQ hn]
  exact C.coeff_eq_count_mul_paperRest Y s n r j hS hDw hdQ hn

/-- Exact capped local-valuation record.
The finite code need reconstruct the literal record V, Q, and Ecap only
at the offsets actually read; evaluation then gives the full coefficient
identity at every site.
-/
theorem coefficient_identity_of_ecapRecord_encoding {B : ℕ}
    (hframe : C.FrameConditions B)
    (hS : ∀ᶠ Y in atTop, ∀ p ∈ d.S₀, p ≤ C.D Y)
    (decode : ∀ Y s, C.Remainder Y s → C.ReadOffset Y → PaperEcapRestRecord rank (C.D Y))
    (hrecord : ∀ᶠ Y in atTop, ∀ s ∈ range (C.Q Y),
      ∀ n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s,
      ∀ r : C.Dilation Y, ∀ j : ↥(Ioc 0 (C.J Y)),
        paperEcapRestRecord d (C.D Y) (C.primes Y) (C.Q Y) s
          (C.site Y s r j : ℕ) n =
          decode Y s (C.remainder Y s n) (C.site Y s r j))
    (hcoefficient : ∀ Y s w r j,
      C.coefficient Y s w r j =
        ((decode Y s w (C.site Y s r j)).expand (C.Q Y) s
          (C.site Y s r j : ℕ)).value d (r : ℕ)) :
    C.CoefficientIdentity := by
  filter_upwards [hframe.dilation_dvd_modulus, hframe.small_dilations,
      hframe.Q_pos, hS, hrecord] with Y hdiv hw hQ hS hdecode
  intro s hs n hn r j
  rw [C.coeff_eq_count_mul_paperEcap Y s n r j hS hw (hdiv r) hQ hn,
    hdecode s hs n hn r j, hcoefficient]

end ModelData

end

end LambertDigits.MultiValue.Model.Exponential
