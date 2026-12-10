/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PhasedTupleProfiles
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.GraphProgression
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ComplexNumericalEdges
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.CenteredBinIdentity

/-! # A phased raw bin as a complex graph expression without a cutoff

A finite specialization of
`LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.CenteredBinIdentity`
from the same library (Apache-2.0). All identities test only positive origins.
-/

namespace LambertDigits.Correlation.Construction

open LambertDigits.Correlation.Interface LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset
open scoped Classical

noncomputable def phasedRawBin {J : ℕ} (P : Fin J → Finset ℕ)
    (R : Finset ℕ) (eligible : ℕ → ℕ → Prop) (f g : ℕ → ℂ)
    (l : ℕ) [NeZero l] (b : ZMod l) (h : ℕ) (T : ℝ) : ℂ :=
  ∑ q ∈ R, (actualPaddingCoefficient q : ℂ) *
    (positivePrefix (tuplePhasedCenteredProfile P q eligible f g l b h) ⌊T⌋₊ /
      (T : ℂ))

/-- Liouville untwisting is only an algebraic change of test functions.
It cancels exactly at the two positive endpoints of this directed edge. -/
lemma phased_uncut_atom (R : Finset ℕ) (eligible : ℕ → ℕ → Prop)
    (f g : ℕ → ℂ) (l : ℕ) [NeZero l] (b : ZMod l)
    (h d q n : ℕ) (hn : 0 < n) (hq : q ∈ R) :
    dilationPhase f g (q * d) *
      (if (n : ZMod l) = b * ((q * d : ℕ) : ZMod l) then
        liouvilleUntwist (fun z => f z.toNat) (fun z => g z.toNat)
            n ((n : ℤ) + (h * q * d : ℕ)) *
          uncutNumericalEdge R eligible h (fun _ _ _ => True) d q
            n ((n : ℤ) + (h * q * d : ℕ))
      else 0) =
      if eligible d q then
        (actualPaddingCoefficient q : ℂ) * natDivisibilityIndicator q n *
          (centeredTuple d.primeFactors (n : ℤ) : ℂ) *
          phasedProgressionPair f g l b (q * d) h n
      else 0 := by
  rw [uncutNumericalEdge_untwist R eligible h (fun _ _ _ => True)
    (fun z => f z.toNat) (fun z => g z.toNat) d q n _
    (by exact_mod_cast hn) (by omega)]
  have hm : (n : ℤ) + (h * q * d : ℕ) = ((n + h * (q * d) : ℕ) : ℤ) := by
    push_cast
    ring
  simp only [hm, Int.toNat_natCast]
  by_cases he : eligible d q <;> by_cases hdv : q ∣ n <;>
    by_cases hb : (n : ZMod l) = b * ((q * d : ℕ) : ZMod l) <;>
    simp [he, hdv, hb, hq, hm, Int.natCast_dvd_natCast, natDivisibilityIndicator,
      phasedProgressionPair, progressionSequence, Complex.ofReal_mul] <;> ring

/-- The tuple reindexing keeps the phase attached to the numerical pair
(d,q), so no origin or word expectation enters its choice. -/
lemma phased_uncut_row {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (R : Finset ℕ) (eligible : ℕ → ℕ → Prop) (f g : ℕ → ℂ)
    (l : ℕ) [NeZero l] (b : ZMod l) (h n : ℕ) (hn : 0 < n) :
    (∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
      dilationPhase f g (q * d) *
        (if (n : ZMod l) = b * ((q * d : ℕ) : ZMod l) then
          liouvilleUntwist (fun z => f z.toNat) (fun z => g z.toNat)
              n ((n : ℤ) + (h * q * d : ℕ)) *
            uncutNumericalEdge R eligible h (fun _ _ _ => True) d q
              n ((n : ℤ) + (h * q * d : ℕ))
        else 0)) =
      ∑ q ∈ R, (actualPaddingCoefficient q : ℂ) *
        tuplePhasedCenteredProfile P q eligible f g l b h n := by
  rw [primeTupleDivisors, sum_image]
  · rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    simp only [tuplePhasedCenteredProfile, mul_sum]
    apply sum_congr rfl
    intro x _
    rw [phased_uncut_atom R eligible f g l b h _ q n hn hq]
    split_ifs <;> ring
  · intro x _ y _ hxy
    exact primeTuple_injective hprime hdisjoint hxy

/-- This expression is directly compatible with a graph masked pair atom
at N=floor(T), multiplied by N/T. No positivity assumption on T or N is
needed for the finite identity; the positive-prefix convention handles
the empty prefix. -/
theorem phasedRawBin_uncut {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (R : Finset ℕ) (eligible : ℕ → ℕ → Prop) (f g : ℕ → ℂ)
    (l : ℕ) [NeZero l] (b : ZMod l) (h : ℕ) (T : ℝ) :
    phasedRawBin P R eligible f g l b h T =
      ∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
        dilationPhase f g (q * d) *
          (positivePrefix (fun n =>
            if (n : ZMod l) = b * ((q * d : ℕ) : ZMod l) then
              liouvilleUntwist (fun z => f z.toNat) (fun z => g z.toNat)
                  n ((n : ℤ) + (h * q * d : ℕ)) *
                uncutNumericalEdge R eligible h (fun _ _ _ => True) d q
                  n ((n : ℤ) + (h * q * d : ℕ))
            else 0) ⌊T⌋₊ / (T : ℂ)) := by
  have hprefix :
      positivePrefix (fun n => ∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
        dilationPhase f g (q * d) *
          (if (n : ZMod l) = b * ((q * d : ℕ) : ZMod l) then
            liouvilleUntwist (fun z => f z.toNat) (fun z => g z.toNat)
                n ((n : ℤ) + (h * q * d : ℕ)) *
              uncutNumericalEdge R eligible h (fun _ _ _ => True) d q
                n ((n : ℤ) + (h * q * d : ℕ))
          else 0)) ⌊T⌋₊ =
        positivePrefix (fun n => ∑ q ∈ R, (actualPaddingCoefficient q : ℂ) *
          tuplePhasedCenteredProfile P q eligible f g l b h n) ⌊T⌋₊ := by
    unfold positivePrefix
    apply sum_congr rfl
    intro n hn
    exact phased_uncut_row P hprime hdisjoint R eligible f g l b h (n + 1) (by omega)
  have he := congrArg (fun z : ℂ => z / (T : ℂ)) hprefix.symm
  simpa only [phasedRawBin, positivePrefix_sum_finite, positivePrefix_const_mul,
    sum_div, mul_div_assoc] using he

lemma phasedRawBin_graphMaskedPairAtom {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (R : Finset ℕ) (eligible : ℕ → ℕ → Prop) (f g : ℕ → ℂ)
    (l : ℕ) [NeZero l] (b : ZMod l) (h : ℕ) (T : ℝ) :
    phasedRawBin P R eligible f g l b h T =
      ∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
        dilationPhase f g (q * d) *
          (((⌊T⌋₊ : ℕ) : ℂ) / (T : ℂ) *
            graphMaskedPairAtom R eligible h (fun _ _ _ => True)
              (fun z => f z.toNat) (fun z => g z.toNat) ⌊T⌋₊ l
              (fun d q => b * ((q * d : ℕ) : ZMod l)) d q) := by
  rw [phasedRawBin_uncut P hprime hdisjoint]
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro q hq
  rw [graphMaskedPairAtom, prefix_scalar_real_denominator]

/-- Exact finite bridge to the uniformly phased and masked graph theorem.
The only bin weight is floor(T_j)/T_j, and the only numerical phase is
conj(f(q*d)g(q*d)). -/
theorem phasedRawBins_graphMaskedPhaseAtom {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (bins : Finset ℤ) (R : Finset ℕ) (eligible : ℤ → ℕ → ℕ → Prop)
    (f g : ℕ → ℂ) (l : ℕ) [NeZero l] (b : ZMod l)
    (h : ℕ) (T : ℤ → ℝ) :
    (∑ j ∈ bins, phasedRawBin P R (eligible j) f g l b h (T j)) =
      ∑ i ∈ graphPhaseIndices bins P R,
        dilationPhase f g (i.2.2 * i.2.1) *
          graphMaskedPhaseAtom R eligible h (fun _ _ _ => True)
            (fun z => f z.toNat) (fun z => g z.toNat)
            (fun j => ⌊T j⌋₊) (fun j => ((⌊T j⌋₊ : ℕ) : ℂ) / (T j : ℂ)) l
            (fun _ d q => b * ((q * d : ℕ) : ZMod l)) i := by
  simp only [phasedRawBin_graphMaskedPairAtom P hprime hdisjoint,
    graphPhaseIndices, sum_product, graphMaskedPhaseAtom]

end LambertDigits.Correlation.Construction
