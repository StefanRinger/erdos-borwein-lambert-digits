import LambertDigits.Foundations.Canonical.Resonance_ZeroBlocks.SupplementEndpoints
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ReadPositions

/-! # The actual active window count in Section

The count `primeCountIn P n` includes every prime divisor from `P`, even
when its valuation is at least two. The decomposition, in contrast,
extracts only active prime divisors with valuation exactly one. The remainder
defined here consists of the existing explicit unit, the simple active prime
divisors outside the window, and exactly one division by `a` per repeated
window prime divisor. It is not defined by dividing the coefficient.
-/

namespace LambertDigits.Resonance.Geometry.Converse

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks
open scoped Classical

variable {a : ℕ}

/-- Simple active prime divisors outside the selected window. -/
def outsideSimplePrimes (d : MStarData a) (P : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (d.simpleActivePrimes n).filter fun p => p ∉ P

/-- Repeated prime divisors in the selected window. For `P ⊆ P₀`
they are active; their actual local factors remain in the unit. -/
def repeatedWindowPrimes (P : Finset ℕ) (n : ℕ) : Finset ℕ :=
  P.filter fun p => 2 ≤ n.factorization p

/-- Explicit correction factor for the full window count. -/
def windowCorrection (d : MStarData a) (P : Finset ℕ) (n : ℕ) : ℝ :=
  (d.coefficientUnit n : ℝ) * (a : ℝ) ^ (outsideSimplePrimes d P n).card /
    (a : ℝ) ^ (repeatedWindowPrimes P n).card

/-- The active prime divisors of a window split exactly into simple
and repeated prime divisors. No regularity assumption is imposed. -/
theorem primeCountIn_split_simple_repeated (d : MStarData a)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p ∈ d.P₀) {n : ℕ} (hn : 0 < n) :
    LambertDigits.Digits.Foundation.Resonant.primeCountIn P n =
      ((d.simpleActivePrimes n).filter fun p => p ∈ P).card +
        (repeatedWindowPrimes P n).card := by
  let T := P.filter fun p => p ∣ n
  have hsimple : T.filter (fun p => n.factorization p = 1) =
      (d.simpleActivePrimes n).filter (fun p => p ∈ P) := by
    ext p
    simp only [T, Finset.mem_filter, MStarData.mem_simpleActivePrimes]
    constructor
    · rintro ⟨⟨hpP, hpdvd⟩, hv⟩
      exact ⟨⟨Finsupp.mem_support_iff.mpr (by omega), hP p hpP, hv⟩, hpP⟩
    · rintro ⟨⟨hsupp, hpactive, hv⟩, hpP⟩
      exact ⟨⟨hpP, Nat.dvd_of_factorization_pos (Finsupp.mem_support_iff.mp hsupp)⟩, hv⟩
  have hrepeated : T.filter (fun p => ¬n.factorization p = 1) =
      repeatedWindowPrimes P n := by
    ext p
    simp only [T, repeatedWindowPrimes, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hpP, hpdvd⟩, hv⟩
      have hvpos := (d.P₀_prime p (hP p hpP)).factorization_pos_of_dvd hn.ne' hpdvd
      exact ⟨hpP, by omega⟩
    · rintro ⟨hpP, hv⟩
      exact ⟨⟨hpP, Nat.dvd_of_factorization_pos (by omega)⟩, by omega⟩
  have h := Finset.card_filter_add_card_filter_not (s := T)
    (fun p => n.factorization p = 1)
  rw [hsimple, hrepeated] at h
  exact h.symm

/-- The exact counting identity compensating for the difference
from simple counting. All exponents are actual finite cardinalities.
-/
theorem window_count_balance (d : MStarData a)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p ∈ d.P₀) {n : ℕ} (hn : 0 < n) :
    LambertDigits.Digits.Foundation.Resonant.primeCountIn P n + (outsideSimplePrimes d P n).card =
      d.activeExponent n + (repeatedWindowPrimes P n).card := by
  have hinside := primeCountIn_split_simple_repeated d P hP hn
  have houtside := Finset.card_filter_add_card_filter_not (s := d.simpleActivePrimes n)
    (fun p => p ∈ P)
  change _ + (outsideSimplePrimes d P n).card = d.activeExponent n at houtside
  omega

/-- The actual MStar coefficient with the full count of all active
window prime divisors. Higher valuations and vanishing local factors
are allowed. -/
theorem coeff_eq_windowCount_mul_correction (d : MStarData a)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p ∈ d.P₀) {n : ℕ} (hn : 0 < n) :
    (d.coeff n : ℝ) = (a : ℝ) ^ LambertDigits.Digits.Foundation.Resonant.primeCountIn P n *
      windowCorrection d P n := by
  have ha : (a : ℝ) ≠ 0 := by
    exact_mod_cast (show a ≠ 0 by have := d.two_le_a; omega)
  have hbalance := window_count_balance d P hP hn
  rw [d.coeff_eq_unit_mul_pow]
  push_cast
  unfold windowCorrection
  rw [← mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero _ ha)).mpr
  rw [mul_assoc, ← pow_add, ← hbalance, pow_add]
  ring

/-- Complete expansion of the correction factor: every H-factor,
including H(0), and every actual repeated G-factor. -/
theorem windowCorrection_eq_explicit (d : MStarData a) (P : Finset ℕ) (n : ℕ) :
    windowCorrection d P n =
      ((∏ p ∈ d.S₀, (d.H p (n.factorization p) : ℝ)) *
        ∏ p ∈ (n.factorization.support \ d.S₀).filter
          (fun p => 2 ≤ n.factorization p), (d.G p (n.factorization p) : ℝ)) *
        (a : ℝ) ^ (outsideSimplePrimes d P n).card /
          (a : ℝ) ^ (repeatedWindowPrimes P n).card := by
  simp only [windowCorrection, MStarData.coefficientUnit, Int.cast_mul,
    Int.cast_prod, Int.cast_natCast]

/-- At the common offset, the full prime-divisor count is unchanged
by multiplication by a dilation coprime to every window prime. -/
theorem primeCountIn_mul_of_not_dvd (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (r n : ℕ)
    (hr : ∀ p ∈ P, ¬p ∣ r) :
    LambertDigits.Digits.Foundation.Resonant.primeCountIn P (r * n) =
      LambertDigits.Digits.Foundation.Resonant.primeCountIn P n := by
  unfold LambertDigits.Digits.Foundation.Resonant.primeCountIn
  congr 1
  apply Finset.filter_congr
  intro p hp
  exact (hP p hp).dvd_mul.trans (or_iff_right (hr p hp))

/-- An explicit actual remainder record. Prime identities and the
number of simple active window prime divisors are not stored. The repeated
local data retain their valuations and values. -/
structure WindowRestRecord where
  exceptionalValues : Multiset ℤ
  repeatedValues : Multiset (ℕ × ℕ)
  outsideSimpleCount : ℕ
  repeatedWindowCount : ℕ
  deriving DecidableEq

/-- The record is formed solely from the actual local valuations
and factors, including every H_p(0). -/
def windowRestRecord (d : MStarData a) (P : Finset ℕ) (n : ℕ) : WindowRestRecord where
  exceptionalValues := d.S₀.val.map (fun p => d.H p (n.factorization p))
  repeatedValues := (((n.factorization.support \ d.S₀).filter
    (fun p => 2 ≤ n.factorization p)).val).map
      (fun p => (n.factorization p, d.G p (n.factorization p)))
  outsideSimpleCount := (outsideSimplePrimes d P n).card
  repeatedWindowCount := (repeatedWindowPrimes P n).card

/-- Evaluation of the remainder record through its explicit products
and powers. The original coefficient is not invoked. -/
def WindowRestRecord.value (w : WindowRestRecord) (a : ℕ) : ℝ :=
  ((w.exceptionalValues.map (fun x : ℤ => (x : ℝ))).prod *
    (w.repeatedValues.map (fun v : ℕ × ℕ => (v.2 : ℝ))).prod) *
      (a : ℝ) ^ w.outsideSimpleCount / (a : ℝ) ^ w.repeatedWindowCount

/-- Every recorded ordinary local datum actually has valuation
at least two. -/
theorem windowRestRecord_repeated_ge_two (d : MStarData a)
    (P : Finset ℕ) (n : ℕ) {v h : ℕ}
    (hmem : (v, h) ∈ (windowRestRecord d P n).repeatedValues) : 2 ≤ v := by
  obtain ⟨p, hp, heq⟩ := Multiset.mem_map.mp hmem
  have hv : 2 ≤ n.factorization p :=
    (Finset.mem_filter.mp (show p ∈ (n.factorization.support \ d.S₀).filter
      (fun p => 2 ≤ n.factorization p) from hp)).2
  have hv' : n.factorization p = v := congrArg Prod.fst heq
  exact hv' ▸ hv

/-- The growth bound holds for every actually recorded repeated
local datum, even when its local value is zero. -/
theorem windowRestRecord_repeated_value_le (d : MStarData a)
    (P : Finset ℕ) (n : ℕ) {v h : ℕ}
    (hmem : (v, h) ∈ (windowRestRecord d P n).repeatedValues) :
    (h : ℝ) ≤ d.K ^ v := by
  obtain ⟨p, hp, heq⟩ := Multiset.mem_map.mp hmem
  have hp' : p ∈ n.factorization.support \ d.S₀ :=
    (Finset.mem_filter.mp (show p ∈ (n.factorization.support \ d.S₀).filter
      (fun p => 2 ≤ n.factorization p) from hp)).1
  have hpprime : Nat.Prime p := by
    apply Nat.prime_of_mem_primeFactors
    simpa only [Nat.support_factorization] using (Finset.mem_sdiff.mp hp').1
  have hg := d.G_growth p hpprime (Finset.mem_sdiff.mp hp').2 (n.factorization p)
  have hv' : n.factorization p = v := congrArg Prod.fst heq
  have hh' : d.G p (n.factorization p) = h := congrArg Prod.snd heq
  rw [hh', hv'] at hg
  exact hg

/-- The number of repeated window prime divisors is bounded by
the length of the actual repetition record. -/
theorem windowRestRecord_repeatedWindow_le_length (d : MStarData a)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p ∈ d.P₀) (n : ℕ) :
    (windowRestRecord d P n).repeatedWindowCount ≤
      (windowRestRecord d P n).repeatedValues.card := by
  simp only [windowRestRecord, Multiset.card_map]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hpP, hv⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
    ⟨Finsupp.mem_support_iff.mpr (by omega), d.P₀_disjoint p (hP p hpP)⟩, hv⟩

/-- The actual record determines the explicit remainder exactly. -/
theorem windowRestRecord_value (d : MStarData a) (P : Finset ℕ) (n : ℕ) :
    (windowRestRecord d P n).value a = windowCorrection d P n := by
  rw [windowCorrection_eq_explicit]
  simp only [WindowRestRecord.value, windowRestRecord, Multiset.map_map,
    Function.comp_def, Finset.prod_map_val]

/-- The same remainder record gives the same multiplier; the
extracted active window counts may differ. -/
theorem windowCorrection_eq_of_record (d : MStarData a) (P : Finset ℕ)
    (n n' : ℕ) (hrecord : windowRestRecord d P n = windowRestRecord d P n') :
    windowCorrection d P n = windowCorrection d P n' := by
  rw [← windowRestRecord_value d P n, ← windowRestRecord_value d P n', hrecord]

/-- Factorization at the actual, explicitly computed remainder record. -/
theorem coeff_eq_windowCount_mul_record (d : MStarData a)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p ∈ d.P₀) {n : ℕ} (hn : 0 < n) :
    (d.coeff n : ℝ) = (a : ℝ) ^ LambertDigits.Digits.Foundation.Resonant.primeCountIn P n *
      (windowRestRecord d P n).value a := by
  rw [windowRestRecord_value]
  exact coeff_eq_windowCount_mul_correction d P hP hn

/-- After an actual remainder record is fixed, the remaining
coefficient multiplier is completely determined. -/
theorem coeff_eq_windowCount_mul_record_of_eq (d : MStarData a)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p ∈ d.P₀) {n : ℕ} (hn : 0 < n)
    (w : WindowRestRecord) (hrecord : windowRestRecord d P n = w) :
    (d.coeff n : ℝ) = (a : ℝ) ^ LambertDigits.Digits.Foundation.Resonant.primeCountIn P n * w.value a := by
  rw [← hrecord]
  exact coeff_eq_windowCount_mul_record d P hP hn

namespace ExponentialData

open Filter LambertDigits.Digits.Foundation.EntropyTransfer

variable {d : MStarData a} (C : ExponentialData d)

/-- At the actual coefficient being read, the common offset count
is exactly the full window count. The remainder function is the concrete record. -/
theorem coeff_eq_count_mul_actual_record (Y s n : ℕ)
    (r : C.Dilation Y) (j : ↥(Ioc 0 (C.J Y)))
    (hDw : C.D Y ≤ C.w Y) (hdQ : (r : ℕ) ∣ C.Q Y)
    (hn : n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s) :
    (d.coeff (ceilIndex (r : ℕ) n + (j : ℕ)) : ℝ) =
      (a : ℝ) ^ C.counts Y n (C.site Y s r j) *
        (windowRestRecord d (C.primes Y)
          (ceilIndex (r : ℕ) n + (j : ℕ))).value a := by
  rw [C.counts_eq_actual_read Y s n r j hDw hdQ hn]
  apply coeff_eq_windowCount_mul_record d (C.primes Y)
  · intro p hp
    exact ((mem_activePrimeWindow d.P₀ (C.w Y) p (C.z Y)).mp hp).2.1
  · have hj := (Finset.mem_Ioc.mp j.property).1
    omega

/-- The identity at each site eventually holds in every residue-class
window actually used in the framework conditions. -/
theorem coeff_eq_count_mul_actual_record_eventually {B : ℕ}
    (hframe : C.FrameworkConditions B) :
    ∀ᶠ Y in atTop, ∀ s ∈ range (C.Q Y),
      ∀ n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s,
      ∀ r : C.Dilation Y, ∀ j : ↥(Ioc 0 (C.J Y)),
        (d.coeff (ceilIndex (r : ℕ) n + (j : ℕ)) : ℝ) =
          (a : ℝ) ^ C.counts Y n (C.site Y s r j) *
            (windowRestRecord d (C.primes Y)
              (ceilIndex (r : ℕ) n + (j : ℕ))).value a := by
  filter_upwards [hframe.dilation_dvd_modulus, hframe.small_dilations] with Y hQ hw
  intro s _ n hn r j
  exact C.coeff_eq_count_mul_actual_record Y s n r j hw (hQ r) hn

/-- A finite remainder code that reconstructs the actual record
discharges the coefficient identity. The remaining hypotheses concern
only encoding the concrete record and its defined evaluation. -/
theorem coefficient_identity_of_record_encoding {B : ℕ}
    (hframe : C.FrameworkConditions B)
    (decode : ∀ Y s, C.Remainder Y s → C.Dilation Y →
      ↥(Ioc 0 (C.J Y)) → WindowRestRecord)
    (hrecord : ∀ᶠ Y in atTop, ∀ s ∈ range (C.Q Y),
      ∀ n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s,
      ∀ r : C.Dilation Y, ∀ j : ↥(Ioc 0 (C.J Y)),
        windowRestRecord d (C.primes Y) (ceilIndex (r : ℕ) n + (j : ℕ)) =
          decode Y s (C.remainder Y s n) r j)
    (hcoefficient : ∀ Y s w r j,
      C.coefficient Y s w r j = (decode Y s w r j).value a) :
    C.coefficientsIdentity := by
  filter_upwards [C.coeff_eq_count_mul_actual_record_eventually hframe, hrecord]
    with Y hfactor hdecode
  intro s hs n hn r j
  rw [hfactor s hs n hn r j, hdecode s hs n hn r j, hcoefficient]

#print axioms coeff_eq_count_mul_actual_record
#print axioms coeff_eq_count_mul_actual_record_eventually
#print axioms coefficient_identity_of_record_encoding

end ExponentialData

#print axioms primeCountIn_split_simple_repeated
#print axioms coeff_eq_windowCount_mul_correction
#print axioms windowCorrection_eq_explicit
#print axioms primeCountIn_mul_of_not_dvd
#print axioms windowRestRecord_value
#print axioms coeff_eq_windowCount_mul_record
#print axioms coeff_eq_windowCount_mul_record_of_eq
#print axioms windowRestRecord_repeated_value_le
#print axioms windowRestRecord_repeatedWindow_le_length

end

end LambertDigits.Resonance.Geometry.Converse
