import LambertDigits.Normality.Divergence.Exponential.APRemainderBudget
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RemainderEncoding

/-!
# Actual finite common remainder for the divergence class

The data-specific layer uses the remainder-encoding construction. The class-free
finite image, encoding and entropy lemmas are reused without a second copy.
The local coefficients are computed from the actual decoded (V,Q,Ecap) record.
-/

namespace LambertDigits.Normality.Divergence.Exponential

noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Resonance.Geometry.Converse (FiniteProtocol)
open scoped Classical

namespace ModelData

variable {a : ℕ} {d : MStarDataDiv a} (C : ModelData d)

abbrev PaperReadMask (Y s : ℕ) :=
  ↥(arithmeticReadMask (C.D Y) (C.D Y * (C.J Y + 1)) s)

abbrev PaperProtocolValue (Y s : ℕ) :=
  C.PaperReadMask Y s → PaperEcapRestRecord (C.D Y)

def paperProtocol (Y s : ℕ) : FiniteProtocol ℕ (C.PaperProtocolValue Y s) where
  domain := LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s
  observe := APMoments.paperReadRemainder d (C.D Y) (C.primes Y)
    (C.Q Y) (C.D Y * (C.J Y + 1)) s
  fallback := fun _ => ⟨0, 0, ∅⟩

/-- Paper: F:structure, exact finite encoding of the shared actual remainder.
-/
theorem site_mem_paperReadMask (Y s : ℕ) (r : C.Dilation Y) (j : ↥(Ioc 0 (C.J Y))) :
    (C.site Y s r j : ℕ) ∈ arithmeticReadMask (C.D Y) (C.D Y * (C.J Y + 1)) s := by
  rw [C.site_eq_ceilingSourceOffset]
  apply ceilingSourceOffset_mem_arithmeticReadMask r.property
  rw [← C.site_eq_ceilingSourceOffset]
  exact Nat.lt_succ_iff.mp (C.site Y s r j).isLt

def paperDecodeSite (Y s : ℕ) (w : Fin (C.paperProtocol Y s).alphabet.card)
    (t : C.ReadOffset Y) : PaperEcapRestRecord (C.D Y) :=
  if ht : (t : ℕ) ∈ arithmeticReadMask (C.D Y) (C.D Y * (C.J Y + 1)) s then
    (C.paperProtocol Y s).decode w ⟨t, ht⟩ else ⟨0, 0, ∅⟩

/-- Paper: F:structure, exact finite encoding of the shared actual remainder.
-/
theorem paperDecodeSite_encode (Y s n : ℕ)
    (hn : n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s)
    (r : C.Dilation Y) (j : ↥(Ioc 0 (C.J Y))) :
    C.paperDecodeSite Y s ((C.paperProtocol Y s).encode n) (C.site Y s r j) =
      paperEcapRestRecord d (C.D Y) (C.primes Y) (C.Q Y) s
        (C.site Y s r j : ℕ) n := by
  unfold paperDecodeSite
  rw [dif_pos (C.site_mem_paperReadMask Y s r j)]
  rw [(C.paperProtocol Y s).decode_encode hn]
  rfl

/-- Paper: F:structure, exact finite encoding of the shared actual remainder.
-/
theorem paperProtocol_apLaw (Y s : ℕ)
    (hQ : 0 < C.Q Y) (hN : 2 * C.Q Y ≤ C.scale Y)
    (w : Fin (C.paperProtocol Y s).alphabet.card) :
    apLaw (C.paperProtocol Y s).encode (C.scale Y) (C.Q Y) s w =
      apLaw (APMoments.paperReadRemainder d (C.D Y) (C.primes Y)
        (C.Q Y) (C.D Y * (C.J Y + 1)) s)
          (C.scale Y) (C.Q Y) s ((C.paperProtocol Y s).decode w) := by
  rw [← apSample_law _ s hQ hN, ← apSample_law _ s hQ hN]
  exact (C.paperProtocol Y s).law_encode (apSample (C.scale Y) (C.Q Y) s hQ hN) rfl w

/-- Paper: F:structure, exact finite encoding of the shared actual remainder.
-/
theorem paperProtocol_apEntropy (Y s : ℕ)
    (hQ : 0 < C.Q Y) (hN : 2 * C.Q Y ≤ C.scale Y) :
    apEntropy (C.paperProtocol Y s).encode (C.scale Y) (C.Q Y) s =
      (apSample (C.scale Y) (C.Q Y) s hQ hN).H
        (APMoments.paperReadRemainder d (C.D Y) (C.primes Y)
          (C.Q Y) (C.D Y * (C.J Y + 1)) s) := by
  rw [← apSample_H _ s hQ hN]
  exact (C.paperProtocol Y s).H_encode (apSample (C.scale Y) (C.Q Y) s hQ hN) rfl

def withPaperRemainder
    (pivot : ∀ Y s, C.PaperProtocolValue Y s → C.Source Y → C.PivotRecord Y) :
    ModelData d where
  D := C.D
  L := C.L
  J := C.J
  Q := C.Q
  w := C.w
  z := C.z
  remainderSize := fun Y s => (C.paperProtocol Y s).alphabet.card
  remainder := fun Y s => (C.paperProtocol Y s).encode
  coefficient := fun Y s w r j =>
    ((C.paperDecodeSite Y s w (C.site Y s r j)).expand (C.Q Y) s
      (C.site Y s r j : ℕ)).value d (r : ℕ)
  site := C.site
  site_eq := C.site_eq
  pivotCounts := fun Y s w x => pivot Y s ((C.paperProtocol Y s).decode w) x
  theta := C.theta
  tailEvent := C.tailEvent

/-- Paper: F:structure, exact finite encoding of the shared actual remainder.
-/
theorem withPaperRemainder_frame {B : ℕ}
    (pivot : ∀ Y s, C.PaperProtocolValue Y s → C.Source Y → C.PivotRecord Y)
    (hframe : C.FrameConditions B) :
    (C.withPaperRemainder pivot).FrameConditions B where
  D_pos := hframe.D_pos
  Q_pos := hframe.Q_pos
  dilation_dvd_modulus := hframe.dilation_dvd_modulus
  small_dilations := hframe.small_dilations
  theta_range := hframe.theta_range
  L_large := hframe.L_large
  short_words := hframe.short_words
  small_modulus := hframe.small_modulus
  tail_small := hframe.tail_small
  tail_rare := hframe.tail_rare

/-- Paper: F:structure, exact finite encoding of the shared actual remainder.
-/
theorem withPaperRemainder_coefficient_identity {B : ℕ}
    (pivot : ∀ Y s, C.PaperProtocolValue Y s → C.Source Y → C.PivotRecord Y)
    (hframe : C.FrameConditions B)
    (hS : ∀ᶠ Y in atTop, ∀ p ∈ d.S₀, p ≤ C.D Y) :
    (C.withPaperRemainder pivot).CoefficientIdentity := by
  filter_upwards [hframe.dilation_dvd_modulus, hframe.small_dilations,
    hframe.Q_pos, hS] with Y hdiv hw hQ hS
  intro s hs n hn r j
  change (d.coeff (ceilIndex (r : ℕ) n + (j : ℕ)) : ℝ) =
    (a : ℝ) ^ C.counts Y n (C.site Y s r j) *
      ((C.paperDecodeSite Y s ((C.paperProtocol Y s).encode n)
        (C.site Y s r j)).expand (C.Q Y) s
          (C.site Y s r j : ℕ)).value d (r : ℕ)
  rw [C.paperDecodeSite_encode Y s n hn r j]
  exact C.coeff_eq_count_mul_paperEcap Y s n r j hS hw (hdiv r) hQ hn

/-- Paper: lem:Frest (Lemma F.3), the literal finite code preserves and bounds the actual AP remainder entropy. -/
theorem withPaperRemainder_remainderCost
    (pivot : ∀ Y s, C.PaperProtocolValue Y s → C.Source Y → C.PivotRecord Y)
    (B Y : ℕ) (hQ : 0 < C.Q Y) (hN : 2 * C.Q Y ≤ C.scale Y) :
    (C.withPaperRemainder pivot).remainderCost B Y =
      (((∑ s ∈ range (C.Q Y), (apSample (C.scale Y) (C.Q Y) s hQ hN).H
        (APMoments.paperReadRemainder d (C.D Y) (C.primes Y)
          (C.Q Y) (C.D Y * (C.J Y + 1)) s)) / C.Q Y) / C.capacity B Y) := by
  change (((∑ s ∈ range (C.Q Y), apEntropy (C.paperProtocol Y s).encode
    (C.scale Y) (C.Q Y) s) / C.Q Y) / C.capacity B Y) = _
  simp_rw [C.paperProtocol_apEntropy Y _ hQ hN]

def paperRestFiniteBudget (Y X : ℕ) : ℝ :=
  ((C.D Y * (C.J Y + 1) + 1 : ℕ) : ℝ) *
      octaveDivisorDensity (C.D Y) (C.Q Y) *
        APMoments.largeRecordEntropyBudget d (C.scale Y) (C.Q Y) (C.D Y) X
          (C.w Y) (C.z Y) +
    (((C.D Y * (C.J Y + 1) + 1 : ℕ) : ℝ) *
      ((smallPrimeWindow (C.D Y)).card : ℝ) / C.D Y) *
        natMeanEntropyBound (APMoments.smallResidualMomentBound (C.scale Y) (C.Q Y) X)

/-- Paper: lem:Frest (Lemma F.3), the literal finite code preserves and bounds the actual AP remainder entropy. -/
theorem withPaperRemainder_meanEntropy_le
    (pivot : ∀ Y s, C.PaperProtocolValue Y s → C.Source Y → C.PivotRecord Y)
    (Y X : ℕ) (hQ : 0 < C.Q Y) (hN : 2 * C.Q Y ≤ C.scale Y)
    (hD : 0 < C.D Y)
    (hmodulus : ∀ p ∈ (C.Q Y).factorization.support, p ≤ C.D Y)
    (hS : ∀ p ∈ d.S₀, p ≤ C.D Y)
    (hread : ∀ r ∈ Ioc (C.D Y / 2) (C.D Y), r ∣ C.Q Y)
    (hcut : ∀ p ∈ smallPrimeWindow (C.D Y), C.D Y ≤ p ^ (C.Q Y).factorization p)
    (hX : ∀ s ∈ range (C.Q Y), ∀ t ∈ range (C.D Y * (C.J Y + 1) + 1),
      ∀ n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s, n + t ≤ X) :
    (∑ s ∈ range (C.Q Y), apEntropy ((C.withPaperRemainder pivot).remainder Y s)
      (C.scale Y) (C.Q Y) s) / C.Q Y ≤ C.paperRestFiniteBudget Y X := by
  change (∑ s ∈ range (C.Q Y), apEntropy (C.paperProtocol Y s).encode
    (C.scale Y) (C.Q Y) s) / C.Q Y ≤ _
  simp_rw [C.paperProtocol_apEntropy Y _ hQ hN]
  exact APMoments.mean_ap_paperReadRemainder_entropy_le d hQ hN hD
    hmodulus hS hread hcut (C.w Y) (C.z Y) hX

/-- Paper: lem:Frest (Lemma F.3), the literal finite code preserves and bounds the actual AP remainder entropy. -/
theorem withPaperRemainder_remainderCost_le
    (pivot : ∀ Y s, C.PaperProtocolValue Y s → C.Source Y → C.PivotRecord Y)
    (B Y X : ℕ) (hQ : 0 < C.Q Y) (hN : 2 * C.Q Y ≤ C.scale Y)
    (hD : 0 < C.D Y)
    (hmodulus : ∀ p ∈ (C.Q Y).factorization.support, p ≤ C.D Y)
    (hS : ∀ p ∈ d.S₀, p ≤ C.D Y)
    (hread : ∀ r ∈ Ioc (C.D Y / 2) (C.D Y), r ∣ C.Q Y)
    (hcut : ∀ p ∈ smallPrimeWindow (C.D Y), C.D Y ≤ p ^ (C.Q Y).factorization p)
    (hX : ∀ s ∈ range (C.Q Y), ∀ t ∈ range (C.D Y * (C.J Y + 1) + 1),
      ∀ n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s, n + t ≤ X)
    (hcap : 0 ≤ C.capacity B Y) :
    (C.withPaperRemainder pivot).remainderCost B Y ≤
      C.paperRestFiniteBudget Y X / C.capacity B Y := by
  exact div_le_div_of_nonneg_right
    (C.withPaperRemainder_meanEntropy_le pivot Y X hQ hN hD hmodulus hS hread hcut hX) hcap

end ModelData
end
end LambertDigits.Normality.Divergence.Exponential
