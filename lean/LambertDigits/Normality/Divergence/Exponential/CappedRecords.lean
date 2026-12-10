import LambertDigits.Normality.Divergence.Exponential.ReadingSites
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.APKnownSmallPrimeRecord

/-!
# Actual capped small-prime records and exact reconstruction

The capped remainder is constructed for the divergent active-prime data.
The record stores precisely V, the repeated-prime multiset, and Ecap.
-/

namespace LambertDigits.Normality.Divergence.Exponential

noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

variable {a : ℕ}

/-- Paper: F:structure, capped local-valuation record.
Literally the paper set Ecap, as an injective image of the existing
actual capped small-prime sites.
-/
def paperEcap (D Q s t n : ℕ) : Finset (ℕ × ℕ) :=
  (actualCappedSmallPrimes D Q s t).image
    (fun p : ActualSmallPrimeIndex D => ((p : ℕ), (n + t).factorization (p : ℕ)))

def ecapLookup (E : Finset (ℕ × ℕ)) (p : ℕ) : ℕ :=
  ∑ x ∈ E, if x.1 = p then x.2 else 0

/-- Paper: F:structure, capped local-valuation record.
-/
theorem mem_paperEcap (D Q s t n p v : ℕ) :
    (p, v) ∈ paperEcap D Q s t n ↔
      p.Prime ∧ p ≤ D ∧ p ^ (Q.factorization p) ∣ s + t ∧
        v = (n + t).factorization p := by
  simp only [paperEcap, Finset.mem_image, actualCappedSmallPrimes,
    Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨q, ⟨hprime, hdiv⟩, hqp, hqv⟩
    refine ⟨hqp ▸ hprime, hqp ▸ (Finset.mem_Icc.mp q.property).2,
      hqp ▸ hdiv, ?_⟩
    simpa only [hqp] using hqv.symm
  · rintro ⟨hprime, hpD, hdiv, hv⟩
    exact ⟨⟨p, Finset.mem_Icc.mpr ⟨hprime.two_le, hpD⟩⟩,
      ⟨hprime, hdiv⟩, rfl, hv.symm⟩

/-- Paper: F:structure, capped local-valuation record.
-/
theorem paperEcap_lookup (D Q s t n : ℕ) (p : ActualSmallPrimeIndex D)
    (hp : p ∈ actualCappedSmallPrimes D Q s t) :
    ecapLookup (paperEcap D Q s t n) (p : ℕ) = (n + t).factorization (p : ℕ) := by
  unfold ecapLookup paperEcap
  rw [Finset.sum_image (by
    intro q hq q' hq' heq
    exact Subtype.ext (congrArg Prod.fst heq))]
  calc
    _ = if (p : ℕ) = (p : ℕ) then (n + t).factorization (p : ℕ) else 0 := by
      apply Finset.sum_eq_single p
      · intro q hq hqp
        have hne : (q : ℕ) ≠ (p : ℕ) := fun h => hqp (Subtype.ext h)
        simp [hne]
      · intro hnot
        exact False.elim (hnot hp)
    _ = _ := by simp

/-- Paper: F:structure, capped local-valuation record.
Outside the Ecap key set, the value is determined solely by the known
residue class. Nonprime coordinates are zero.
-/
def decodePaperSmall (D Q s t : ℕ) (E : Finset (ℕ × ℕ))
    (p : Fin (D + 1)) : ℕ :=
  if hp : 2 ≤ (p : ℕ) then
    let q : ActualSmallPrimeIndex D :=
      ⟨p, Finset.mem_Icc.mpr ⟨hp, Nat.lt_succ_iff.mp p.isLt⟩⟩
    if q ∈ actualCappedSmallPrimes D Q s t then ecapLookup E p
    else actualKnownSmallValuation D Q s t q
  else 0

/-- Paper: F:structure, capped local-valuation record.
The two previously established cap cases give the actual small-valuation
vector at the common offset.
-/
theorem decodePaperSmall_correct {N Q D s t n : ℕ}
    (hQ : 0 < Q) (hn : n ∈ LambertDigits.Digits.Foundation.Resonant.apClass N Q s)
    (p : Fin (D + 1)) :
    decodePaperSmall D Q s t (paperEcap D Q s t n) p =
      (n + t).factorization (p : ℕ) := by
  by_cases hp : 2 ≤ (p : ℕ)
  · let q : ActualSmallPrimeIndex D :=
      ⟨p, Finset.mem_Icc.mpr ⟨hp, Nat.lt_succ_iff.mp p.isLt⟩⟩
    unfold decodePaperSmall
    rw [dif_pos hp]
    change (if q ∈ actualCappedSmallPrimes D Q s t then
      ecapLookup (paperEcap D Q s t n) (p : ℕ)
      else actualKnownSmallValuation D Q s t q) = _
    by_cases hcap : q ∈ actualCappedSmallPrimes D Q s t
    · rw [if_pos hcap]
      exact paperEcap_lookup D Q s t n q hcap
    · rw [if_neg hcap]
      exact (actual_smallValuation_known hQ hn q hcap).symm
  · rw [decodePaperSmall, dif_neg hp]
    have hnotprime : ¬Nat.Prime (p : ℕ) := fun hprime => hp hprime.two_le
    exact (Nat.factorization_eq_zero_of_not_prime (n + t) hnotprime).symm

/-- Paper: F:structure, capped local-valuation record.
The full stored value is the known modulus cap plus exactly the actual
natural-number excess of the existing AP model.
-/
theorem paperEcap_lookup_eq_cap_add_residual {N Q D s t n : ℕ}
    (hQ : 0 < Q) (hn : n ∈ LambertDigits.Digits.Foundation.Resonant.apClass N Q s)
    (p : ActualSmallPrimeIndex D) (hp : p ∈ actualCappedSmallPrimes D Q s t) :
    ecapLookup (paperEcap D Q s t n) (p : ℕ) =
      Q.factorization (p : ℕ) + actualSmallValuationResidual D Q t n p := by
  rw [paperEcap_lookup D Q s t n p hp]
  exact actual_smallValuation_capped hQ hn p hp

/-- Paper: F:structure, capped local-valuation record.
Now exactly V, Q, and Ecap; the full small valuations are no longer
a field of this record.
-/
structure PaperEcapRestRecord (D : ℕ) where
  outsideActiveCount : ℕ
  repeatedLarge : Multiset (ℕ × Bool × ℕ)
  ecap : Finset (ℕ × ℕ)
  deriving DecidableEq

def paperEcapRestRecord (d : MStarDataDiv a) (D : ℕ) (P : Finset ℕ)
    (Q s t n : ℕ) : PaperEcapRestRecord D where
  outsideActiveCount := (paperRestRecord d D P (n + t)).outsideActiveCount
  repeatedLarge := (paperRestRecord d D P (n + t)).repeatedLarge
  ecap := paperEcap D Q s t n

def PaperEcapRestRecord.expand {D : ℕ} (w : PaperEcapRestRecord D)
    (Q s t : ℕ) : PaperRestRecord D where
  outsideActiveCount := w.outsideActiveCount
  repeatedLarge := w.repeatedLarge
  smallValuations := decodePaperSmall D Q s t w.ecap

/-- Paper: F:structure, capped local-valuation record.
On the actual AP sample, the compressed literal paper record
reconstructs the entire record used for F:structure.
-/
theorem paperEcapRestRecord_expand (d : MStarDataDiv a)
    {N Q D s t n : ℕ} (P : Finset ℕ)
    (hQ : 0 < Q) (hn : n ∈ LambertDigits.Digits.Foundation.Resonant.apClass N Q s) :
    (paperEcapRestRecord d D P Q s t n).expand Q s t =
      paperRestRecord d D P (n + t) := by
  unfold PaperEcapRestRecord.expand paperEcapRestRecord paperRestRecord
  congr 1
  funext p
  exact decodePaperSmall_correct hQ hn p

namespace ModelData

variable {d : MStarDataDiv a} (C : ModelData d)

/-- Paper: F:structure, capped local-valuation record.
F:structure at the actual reading site, with exactly V, Q, and Ecap
at the common offset. The small valuation is reconstructed from s+t and Ecap.
-/
theorem coeff_eq_count_mul_paperEcap (Y s n : ℕ)
    (r : C.Dilation Y) (j : ↥(Ioc 0 (C.J Y)))
    (hS : ∀ p ∈ d.S₀, p ≤ C.D Y)
    (hDw : C.D Y ≤ C.w Y) (hdQ : (r : ℕ) ∣ C.Q Y) (hQ : 0 < C.Q Y)
    (hn : n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s) :
    (d.coeff (ceilIndex (r : ℕ) n + (j : ℕ)) : ℝ) =
      (a : ℝ) ^ C.counts Y n (C.site Y s r j) *
        ((paperEcapRestRecord d (C.D Y) (C.primes Y) (C.Q Y) s
          (C.site Y s r j : ℕ) n).expand (C.Q Y) s
            (C.site Y s r j : ℕ)).value d (r : ℕ) := by
  rw [paperEcapRestRecord_expand d (C.primes Y) hQ hn]
  exact C.coeff_eq_count_mul_paperRest Y s n r j hS hDw hdQ hn

/-- Paper: F:structure, capped local-valuation record.
The finite code need reconstruct the literal record V, Q, and Ecap only
at the offsets actually read; evaluation then gives the full coefficient
identity at every site.
-/
theorem coefficient_identity_of_ecapRecord_encoding {B : ℕ}
    (hframe : C.FrameConditions B)
    (hS : ∀ᶠ Y in atTop, ∀ p ∈ d.S₀, p ≤ C.D Y)
    (decode : ∀ Y s, C.Remainder Y s → C.ReadOffset Y → PaperEcapRestRecord (C.D Y))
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

end LambertDigits.Normality.Divergence.Exponential
