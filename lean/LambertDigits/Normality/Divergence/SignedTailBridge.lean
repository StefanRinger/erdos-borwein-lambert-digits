import LambertDigits.Normality.Divergence.ForwardTail
import LambertDigits.Normality.Divergence.MomentGrowth
import LambertDigits.Normality.Divergence.Growth
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.SignedSeriesWords

noncomputable section
open Finset LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical BigOperators

namespace LambertDigits.Normality.Divergence

/-- Paper: lem:tail (Lemma F.5), the scalar tail kernel is the
    pre-existing actual signed coefficient-series remainder. -/
theorem natTail_signed_eq_far {g : ℕ → ℤ} {B : ℕ} (hB : 2 ≤ B)
    (hs : Summable (fun n : ℕ => (g n : ℝ) / (B : ℝ) ^ n)) (m J : ℕ) :
    natTail (fun j : ℕ => (g (m + j + 1) : ℝ) / (B : ℝ) ^ (j + 1)) J =
      signedSeriesFarTail g B m J := by
  rw [natTail_eq_shift (summable_signedSeriesTail_terms hB hs m)]
  unfold signedSeriesFarTail
  apply tsum_congr
  intro q
  simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/-- Paper: lem:tail (Lemma F.5), the complement of the scaled-tail
    event implies the required strict bound for the actual signed remainder. -/
theorem signedFarTail_good {a B : ℕ} (d : MStarDataDiv a) (hB : 2 ≤ B)
    {g : ℕ → ℤ} (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (m ell H : ℕ)
    (hgood : scaledForwardTail g (B : ℝ) m (ell + H) 0 < (B : ℝ) ^ H) :
    |signedSeriesFarTail g B m (ell + H)| < 1 / (B : ℝ) ^ ell := by
  obtain ⟨C, _hC, hbound⟩ := activeMomentPointwiseBound d hg
  have hBr : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have h := signedForwardTail_lt_wordScale hBr d.tailExponent_pos
    d.tailExponent_le_one g hbound m ell H hgood
  rw [natTail_signed_eq_far hB (summableSignedSeries hB ⟨d, hg⟩)] at h
  simpa only [one_div] using h

/-- Paper: lem:tail (Lemma F.5), a bad signed remainder is contained
    in the actual scaled absolute-tail event on the same integer. -/
theorem signedFarTail_bad_implies_scaledTail_bad {a B : ℕ}
    (d : MStarDataDiv a) (hB : 2 ≤ B)
    {g : ℕ → ℤ} (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (m ell H : ℕ)
    (hbad : 1 / (B : ℝ) ^ ell ≤ |signedSeriesFarTail g B m (ell + H)|) :
    (B : ℝ) ^ H ≤ scaledForwardTail g (B : ℝ) m (ell + H) 0 := by
  by_contra h
  exact (not_lt_of_ge hbad)
    (signedFarTail_good d hB hg m ell H (lt_of_not_ge h))

end LambertDigits.Normality.Divergence

#check LambertDigits.Normality.Divergence.natTail_signed_eq_far
#print axioms LambertDigits.Normality.Divergence.natTail_signed_eq_far
#check LambertDigits.Normality.Divergence.signedFarTail_good
#print axioms LambertDigits.Normality.Divergence.signedFarTail_good
#check LambertDigits.Normality.Divergence.signedFarTail_bad_implies_scaledTail_bad
#print axioms LambertDigits.Normality.Divergence.signedFarTail_bad_implies_scaledTail_bad
