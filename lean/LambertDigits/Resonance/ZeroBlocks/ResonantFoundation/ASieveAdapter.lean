import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AFiniteAP
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.FixedTupleSieve

/-!
# A consumes literal classical sieve counts

The reference main mass is `N/Q`, with the nontrivial Euler comparison
included in the explicit relative error.  The actual AP class size and
the cardinality/product cutoffs are discharged by proved finite adapters.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem fixedTupleSieve_to_a_raw {N Q J T z cap R : ℕ} {cut : ℝ}
    {relative absolute : ℕ → ℝ}
    (H : FixedTupleSieve N Q (Ioc 0 J) (middleWindow T z) cap R cut relative absolute)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hJT : J ≤ T)
    (a : ℕ) (ha : a ∈ range Q) (s : ℕ) (hs : s ≤ R)
    (hε : 0 ≤ relative s) (hA : 0 ≤ absolute s) :
    (aAPData N Q a hQ hN J T z cap cut hJT).RawExactPatternEstimate s
      (relative s + (relative s + 1) * (2 * (Q : ℝ) / N))
      ((2 * (Q : ℝ) / N) * absolute s) := by
  apply H.to_raw hQ hN a ha (Ioc 0 J)
    (fun _ => aCoreFamily (middleWindow T z) cap cut) (Subset.refl _)
    (fun _p hp => middleWindow_prime hp)
    (fun _j _hj _d hd => (mem_aCoreFamily.mp hd).1)
    _ (fun _j _hj _d hd => (mem_aCoreFamily.mp hd).2) s hs hε hA

theorem fixedTupleSieve_to_a_raw_uniform {N Q J T z cap R : ℕ} {cut ε rem : ℝ}
    {relative absolute : ℕ → ℝ}
    (H : FixedTupleSieve N Q (Ioc 0 J) (middleWindow T z) cap R cut relative absolute)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hJT : J ≤ T)
    (hε : ∀ s ≤ R, 0 ≤ relative s) (hA : ∀ s ≤ R, 0 ≤ absolute s)
    (hrel : ∀ s ≤ R, relative s + (relative s + 1) * (2 * (Q : ℝ) / N) ≤ ε)
    (habs : ∀ s ≤ R, (2 * (Q : ℝ) / N) * absolute s ≤ rem) :
    ∀ a ∈ range Q, ∀ s ≤ R,
      (aAPData N Q a hQ hN J T z cap cut hJT).RawExactPatternEstimate s ε rem := by
  intro a ha s hs
  exact ArithmeticSieveData.rawExactPatternEstimate_mono _
    (fixedTupleSieve_to_a_raw H hQ hN hJT a ha s hs (hε s hs) (hA s hs))
    (hrel s hs) (habs s hs)

end LambertDigits.Digits.Foundation.Resonant
