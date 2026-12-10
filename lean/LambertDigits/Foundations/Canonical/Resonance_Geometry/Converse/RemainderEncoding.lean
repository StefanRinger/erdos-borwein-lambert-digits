import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.APRemainderBudget

/-!
# Finite encoding of the actual common remainder transcript

The alphabet is the image of (V,Q,Ecap) on the original finite AP sample,
indexed by the known arithmetic reading mask. A code contains neither
the original point n nor prime identities. A zero transcript is used
only for an empty AP to make the definition total. On every nonempty AP,
each code word is an actually occurring record. The law, entropy, and
coefficients being read remain identical.
-/

namespace LambertDigits.Resonance.Geometry.Converse

noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open scoped Classical

/-- A finite support and an arbitrary observable, with a fallback only for
the empty support. The observable itself may have an infinite range type. -/
structure FiniteProtocol (Ω β : Type*) where
  domain : Finset Ω
  observe : Ω → β
  fallback : β

namespace FiniteProtocol

variable {Ω β : Type*} [DecidableEq β] (F : FiniteProtocol Ω β)

def alphabet : Finset β :=
  if F.domain.Nonempty then F.domain.image F.observe else {F.fallback}

theorem alphabet_nonempty : F.alphabet.Nonempty := by
  unfold alphabet
  split_ifs with h
  · exact h.image F.observe
  · exact singleton_nonempty _

theorem observe_mem {i : Ω} (hi : i ∈ F.domain) : F.observe i ∈ F.alphabet := by
  rw [alphabet, if_pos ⟨i, hi⟩]
  exact mem_image_of_mem F.observe hi

def encode (i : Ω) : Fin F.alphabet.card :=
  F.alphabet.equivFin (if hi : i ∈ F.domain then ⟨F.observe i, F.observe_mem hi⟩
    else ⟨F.alphabet_nonempty.choose, F.alphabet_nonempty.choose_spec⟩)

def decode (w : Fin F.alphabet.card) : β := (F.alphabet.equivFin.symm w).val

theorem decode_injective : Function.Injective F.decode := by
  intro w w' h
  apply F.alphabet.equivFin.symm.injective
  exact Subtype.ext h

theorem decode_encode {i : Ω} (hi : i ∈ F.domain) :
    F.decode (F.encode i) = F.observe i := by
  simp only [decode, encode, Equiv.symm_apply_apply, dif_pos hi]

theorem encode_eq_iff {i : Ω} (hi : i ∈ F.domain) (w : Fin F.alphabet.card) :
    F.encode i = w ↔ F.observe i = F.decode w := by
  constructor
  · intro h
    rw [← h, F.decode_encode hi]
  · intro h
    apply F.decode_injective
    rw [F.decode_encode hi]
    exact h

theorem encode_eq_encode_iff {i j : Ω} (hi : i ∈ F.domain) (hj : j ∈ F.domain) :
    F.encode i = F.encode j ↔ F.observe i = F.observe j := by
  rw [F.encode_eq_iff hi, F.decode_encode hj]

/-- At every nonempty scale, every finite letter is a genuine observable
value at one of the original arithmetic sample points. -/
theorem decode_has_original (hne : F.domain.Nonempty) (w : Fin F.alphabet.card) :
    ∃ i ∈ F.domain, F.observe i = F.decode w := by
  have hm := (F.alphabet.equivFin.symm w).property
  change F.decode w ∈ F.alphabet at hm
  rw [alphabet, if_pos hne] at hm
  exact mem_image.mp hm

theorem law_encode (S : Sample Ω) (hdom : S.s = F.domain) (w : Fin F.alphabet.card) :
    S.law F.encode w = S.law F.observe (F.decode w) := by
  unfold Sample.law
  congr 1
  apply filter_congr
  intro i hi
  exact F.encode_eq_iff (hdom ▸ hi) w

/-- Finite reindexing preserves Shannon entropy exactly; no entropy of
the original integer is introduced. -/
theorem H_encode (S : Sample Ω) (hdom : S.s = F.domain) :
    S.H F.encode = S.H F.observe := by
  apply le_antisymm
  · apply S.H_le_of_determined
    intro i hi j hj h
    exact (F.encode_eq_encode_iff (hdom ▸ hj) (hdom ▸ hi)).mpr h
  · apply S.H_le_of_determined
    intro i hi j hj h
    exact (F.encode_eq_encode_iff (hdom ▸ hj) (hdom ▸ hi)).mp h

end FiniteProtocol

namespace ExponentialData

variable {a : ℕ} {d : MStarData a} (C : ExponentialData d)

abbrev PaperReadMask (Y s : ℕ) :=
  ↥(arithmeticReadMask (C.D Y) (C.D Y * (C.J Y + 1)) s)

abbrev PaperProtocolValue (Y s : ℕ) :=
  C.PaperReadMask Y s → PaperEcapRestRecord (C.D Y)

def paperProtocol (Y s : ℕ) : FiniteProtocol ℕ (C.PaperProtocolValue Y s) where
  domain := LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s
  observe := APMoments.paperReadRemainder d (C.D Y) (C.primes Y)
    (C.Q Y) (C.D Y * (C.J Y + 1)) s
  fallback := fun _ => ⟨0, 0, ∅⟩

/-- Every actual read site belongs to the common known divisor mask. -/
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

theorem paperProtocol_apLaw (Y s : ℕ)
    (hQ : 0 < C.Q Y) (hN : 2 * C.Q Y ≤ C.scale Y)
    (w : Fin (C.paperProtocol Y s).alphabet.card) :
    apLaw (C.paperProtocol Y s).encode (C.scale Y) (C.Q Y) s w =
      apLaw (APMoments.paperReadRemainder d (C.D Y) (C.primes Y)
        (C.Q Y) (C.D Y * (C.J Y + 1)) s)
          (C.scale Y) (C.Q Y) s ((C.paperProtocol Y s).decode w) := by
  rw [← apSample_law _ s hQ hN, ← apSample_law _ s hQ hN]
  exact (C.paperProtocol Y s).law_encode (apSample (C.scale Y) (C.Q Y) s hQ hN) rfl w

theorem paperProtocol_apEntropy (Y s : ℕ)
    (hQ : 0 < C.Q Y) (hN : 2 * C.Q Y ≤ C.scale Y) :
    apEntropy (C.paperProtocol Y s).encode (C.scale Y) (C.Q Y) s =
      (apSample (C.scale Y) (C.Q Y) s hQ hN).H
        (APMoments.paperReadRemainder d (C.D Y) (C.primes Y)
          (C.Q Y) (C.D Y * (C.J Y + 1)) s) := by
  rw [← apSample_H _ s hQ hN]
  exact (C.paperProtocol Y s).H_encode (apSample (C.scale Y) (C.Q Y) s hQ hN) rfl

/-- The pivot algorithm is an ordinary function of the decoded genuine
protocol and the full count source. Its local-atom and coverage estimates
remain separate mathematical obligations. -/
def withPaperRemainder
    (pivot : ∀ Y s, C.PaperProtocolValue Y s → C.Source Y → C.PivotRecord Y) :
    ExponentialData d where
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

theorem withPaperRemainder_frame {B : ℕ}
    (pivot : ∀ Y s, C.PaperProtocolValue Y s → C.Source Y → C.PivotRecord Y)
    (hframe : C.FrameworkConditions B) :
    (C.withPaperRemainder pivot).FrameworkConditions B where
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

/-- The actual finite image, its decoder, and the arithmetic factorization
discharge the coefficient identity. There is no record-determination oracle. -/
theorem withPaperRemainder_coefficient_identity {B : ℕ}
    (pivot : ∀ Y s, C.PaperProtocolValue Y s → C.Source Y → C.PivotRecord Y)
    (hframe : C.FrameworkConditions B)
    (hS : ∀ᶠ Y in atTop, ∀ p ∈ d.S₀, p ≤ C.D Y) :
    (C.withPaperRemainder pivot).coefficientsIdentity := by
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

/-- The explicit finite right-hand side already proved for the literal
read-mask protocol, before division by the joint word capacity. -/
def paperRestFiniteBudget (Y X : ℕ) : ℝ :=
  ((C.D Y * (C.J Y + 1) + 1 : ℕ) : ℝ) *
      octaveDivisorDensity (C.D Y) (C.Q Y) *
        APMoments.largeRecordEntropyBudget d (C.scale Y) (C.Q Y) (C.D Y) X
          (C.w Y) (C.z Y) +
    (((C.D Y * (C.J Y + 1) + 1 : ℕ) : ℝ) *
      ((smallPrimeWindow (C.D Y)).card : ℝ) / C.D Y) *
        natMeanEntropyBound (APMoments.smallResidualMomentBound (C.scale Y) (C.Q Y) X)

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

#print axioms site_mem_paperReadMask
#print axioms paperDecodeSite_encode
#print axioms paperProtocol_apLaw
#print axioms paperProtocol_apEntropy
#print axioms withPaperRemainder_coefficient_identity
#print axioms withPaperRemainder_remainderCost
#print axioms withPaperRemainder_meanEntropy_le
#print axioms withPaperRemainder_remainderCost_le

end ExponentialData

#print axioms FiniteProtocol.decode_has_original
#print axioms FiniteProtocol.law_encode
#print axioms FiniteProtocol.H_encode

end
end LambertDigits.Resonance.Geometry.Converse
