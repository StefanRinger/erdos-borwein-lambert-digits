import LambertDigits.Pairs.FixedGap.SquareExceptions
import LambertDigits.Pairs.FixedGap.OutsideOmega

/-! # The literal two-site good event of Lemma
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport

/-- Paper: lem:sg-progressions (Lemma C.2), the actual high-power
exception from condition (ii), for one shifted site. -/
def capException (u : ℝ) (W s h : ℕ) : Finset ℕ :=
  (initialClass u W s).filter
    (fun n => ∃ p ∈ smallPrimes u, p ^ valuationCap u p ∣ n + h)

/-- Paper: app:proof-single-gap (Appendix C.2), conditions (i)--(iii)
at an actual integer source. The third condition retains multiplicities. -/
def goodAtSite (u : ℝ) (n : ℕ) : Prop :=
  (¬∃ p : ℕ, p.Prime ∧ primeCutoff u < p ∧ p ^ 2 ∣ n) ∧
  (¬∃ p ∈ smallPrimes u, p ^ valuationCap u p ∣ n) ∧
  outsideOmega u n ≤ tailBudget u

/-- Paper: lem:sg-progressions (Lemma C.2), the same good event is
used simultaneously at exactly the two sites 0 and b. -/
def goodSource (u : ℝ) (b n : ℕ) : Prop := goodAtSite u n ∧ goodAtSite u (n + b)

/-- Paper: lem:sg-progressions (Lemma C.2), the actual bad subset
of one progression at one shifted site. -/
def badSite (u : ℝ) (W s h : ℕ) : Finset ℕ :=
  (initialClass u W s).filter (fun n => ¬goodAtSite u (n + h))

/-- Paper: lem:sg-progressions (Lemma C.2), the actual joint bad
subset before the Fourier or Poisson comparison. -/
def badSource (u : ℝ) (W s b : ℕ) : Finset ℕ :=
  (initialClass u W s).filter (fun n => ¬goodSource u b n)

/-- Paper: lem:sg-progressions (Lemma C.2), the cap exception is
bounded by the sum of its actual prime-power congruence classes. -/
theorem capExceptionMassLeSum {u : ℝ} (hu : 0 < u) (W s h : ℕ) :
    (W : ℝ) / u * ((capException u W s h).card : ℝ) ≤
      ∑ p ∈ smallPrimes u, (W : ℝ) / u *
        ((divisibilityProgression u W s (p ^ valuationCap u p) h).card : ℝ) := by
  have hs : capException u W s h ⊆ (smallPrimes u).biUnion
      (fun p => divisibilityProgression u W s (p ^ valuationCap u p) h) := by
    intro n hn
    obtain ⟨hnClass, p, hp, hdiv⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hnClass, hdiv⟩⟩
  have hc : ((capException u W s h).card : ℝ) ≤
      ∑ p ∈ smallPrimes u, ((divisibilityProgression u W s (p ^ valuationCap u p) h).card : ℝ) := by
    exact_mod_cast (card_le_card hs).trans (card_biUnion_le : _ ≤
      ∑ p ∈ smallPrimes u, (divisibilityProgression u W s (p ^ valuationCap u p) h).card)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

/-- Paper: lem:sg-progressions (Lemma C.2), the complete one-site
bad set is covered by the three literal exceptional events. -/
theorem badSiteCardLe (u : ℝ) (W s h : ℕ) :
    (badSite u W s h).card ≤ (squareException u W s h).card +
      (capException u W s h).card + (outsideOmegaException u W s h).card := by
  have hs : badSite u W s h ⊆
      (squareException u W s h ∪ capException u W s h) ∪ outsideOmegaException u W s h := by
    intro n hn
    obtain ⟨hnClass, hbad⟩ := mem_filter.mp hn
    by_cases hsq : ∃ p : ℕ, p.Prime ∧ primeCutoff u < p ∧ p ^ 2 ∣ n + h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hnClass, hsq⟩))
    by_cases hcap : ∃ p ∈ smallPrimes u, p ^ valuationCap u p ∣ n + h
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hnClass, hcap⟩))
    have htail : tailBudget u < outsideOmega u (n + h) := by
      by_contra ht
      exact hbad ⟨hsq, hcap, Nat.le_of_not_gt ht⟩
    exact mem_union_right _ (mem_filter.mpr ⟨hnClass, htail⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (le_refl _)))

/-- Paper: lem:sg-progressions (Lemma C.2), the two-site union is
formed before either analytic comparison and has only two site costs. -/
theorem badSourceCardLe (u : ℝ) (W s b : ℕ) :
    (badSource u W s b).card ≤ (badSite u W s 0).card + (badSite u W s b).card := by
  have hs : badSource u W s b ⊆ badSite u W s 0 ∪ badSite u W s b := by
    intro n hn
    obtain ⟨hnClass, hbad⟩ := mem_filter.mp hn
    by_cases hzero : goodAtSite u n
    · exact mem_union_right _ (mem_filter.mpr ⟨hnClass, fun hb => hbad ⟨hzero, hb⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hnClass, by simpa only [add_zero] using hzero⟩)
  exact (card_le_card hs).trans (card_union_le _ _)

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.badSourceCardLe
