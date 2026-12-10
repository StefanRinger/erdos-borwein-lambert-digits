import LambertDigits.NumberFields.Galois.ResonanceMarksApproximation
import LambertDigits.Collision.SourcesMean
import LambertDigits.Partial.WeightedKernel

/-!
# Original mark and phase weights on the unchanged real source

The pair predicate explicitly accepts both marks. In particular a common
discarded label cannot accidentally be counted as an accepted pair.
Only bounded averages are compared here; no unbounded pair moment is
transported by a one-point exceptional-set estimate.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped BigOperators Classical
namespace LambertDigits.Partial

/-- Paper: prop:res-collision-upper (Proposition 3.4), the bounded
two-site test of one joint mark/phase label. -/
def labelPairIndicator {α : Type*} (label : ℕ → α)
    (accept : α → α → Prop) (b n : ℕ) : ℂ :=
  if accept (label n) (label (n + b)) then 1 else 0

/-- Paper: prop:res-collision-upper (Proposition 3.4), the original
two-site indicator has norm at most one. -/
theorem labelPairIndicatorNormLe {α : Type*} (label : ℕ → α)
    (accept : α → α → Prop) (b n : ℕ) :
    ‖labelPairIndicator label accept b n‖ ≤ 1 := by
  unfold labelPairIndicator
  split_ifs <;> norm_num

/-- Paper: prop:res-collision-upper (Proposition 3.4), a periodic
joint label gives the required periodic two-site test at every gap. -/
theorem labelPairIndicatorPeriodic {α : Type*} {label : ℕ → α}
    {Q : ℕ} (hlabel : Function.Periodic label Q)
    (accept : α → α → Prop) (b : ℕ) :
    Function.Periodic (labelPairIndicator label accept b) Q := by
  intro n
  unfold labelPairIndicator
  rw [hlabel n, show n + Q + b = n + b + Q by omega, hlabel (n + b)]

/-- Paper: prop:res-collision-upper (Proposition 3.4), a shifted
exception on the exact real dyadic source is bounded using a positive
prefix, without rounding the source or its normalization. -/
theorem sourceShiftedBadCardLe (P k b : ℕ) {u : ℝ}
    (hu : 0 < u) (hb : (b : ℝ) ≤ u) :
    (((sample u).filter (fun n => LambertDigits.Binary.badType P k (n + b))).card : ℝ) ≤
      3 * u * LambertDigits.Binary.badTypeError P k := by
  have hmap : Set.MapsTo (fun n : ℕ => n + b)
      ((sample u).filter (fun n => LambertDigits.Binary.badType P k (n + b)))
      ((Ioc 0 ⌊3 * u⌋₊).filter (LambertDigits.Binary.badType P k)) := by
    intro n hn
    obtain ⟨hn, hbad⟩ := mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hn
    have hn0 : 0 < n := by omega
    have hnR : (n : ℝ) ≤ 2 * u :=
      (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by positivity))
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨(show 0 < n + b by omega), ?_⟩, hbad⟩
    apply (Nat.le_floor_iff (by positivity : 0 ≤ 3 * u)).mpr
    push_cast
    linarith
  have hc := Finset.card_le_card_of_injOn (fun n : ℕ => n + b) hmap
    (fun n hn m hm heq => Nat.add_right_cancel heq)
  have hcR : (((sample u).filter
      (fun n => LambertDigits.Binary.badType P k (n + b))).card : ℝ) ≤
      (((Ioc 0 ⌊3 * u⌋₊).filter (LambertDigits.Binary.badType P k)).card : ℝ) := by
    exact_mod_cast hc
  exact hcR.trans ((LambertDigits.Binary.badType_prefix_count_le P k ⌊3 * u⌋₊).trans
    (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity))
      (LambertDigits.Binary.badTypeError_nonneg P k)))

/-- Paper: prop:res-collision-upper (Proposition 3.4), the two-site
exception costs at most six times the one-point prefix error. -/
theorem sourcePairBadCardLe (P k b : ℕ) {u : ℝ}
    (hu : 0 < u) (hb : (b : ℝ) ≤ u) :
    (((sample u).filter (fun n => LambertDigits.Binary.badType P k n ∨
      LambertDigits.Binary.badType P k (n + b))).card : ℝ) ≤
      6 * u * LambertDigits.Binary.badTypeError P k := by
  have heq : (sample u).filter (fun n => LambertDigits.Binary.badType P k n ∨
      LambertDigits.Binary.badType P k (n + b)) =
      (sample u).filter (LambertDigits.Binary.badType P k) ∪
      (sample u).filter (fun n => LambertDigits.Binary.badType P k (n + b)) := by
    ext n
    simp only [mem_filter, mem_union]
    tauto
  have hzero := sourceShiftedBadCardLe P k 0 hu (by simpa using hu.le)
  simp only [Nat.add_zero] at hzero
  have hshift := sourceShiftedBadCardLe P k b hu hb
  rw [heq]
  have hc : (((sample u).filter (LambertDigits.Binary.badType P k) ∪
      (sample u).filter (fun n => LambertDigits.Binary.badType P k (n + b))).card : ℝ) ≤
      (((sample u).filter (LambertDigits.Binary.badType P k)).card : ℝ) +
      (((sample u).filter (fun n => LambertDigits.Binary.badType P k (n + b))).card : ℝ) := by
    exact_mod_cast card_union_le ((sample u).filter (LambertDigits.Binary.badType P k))
      ((sample u).filter (fun n => LambertDigits.Binary.badType P k (n + b)))
  linarith

/-- Paper: prop:res-collision-upper (Proposition 3.4), comparison of
bounded original and recorded tests, retaining the actual real source. -/
theorem sourceLabelPairMismatchLe {α : Type*} (label record : ℕ → α)
    (accept : α → α → Prop) (P k b : ℕ) {u M : ℝ}
    (hu : 0 < u) (hb : (b : ℝ) ≤ u) (hM : 0 ≤ M)
    (hagree : ∀ n : ℕ, 0 < n → ¬LambertDigits.Binary.badType P k n → label n = record n)
    (K : ℕ → ℂ) (hK : ∀ n, ‖K n‖ ≤ M) :
    ‖sourcesMean u (fun n => labelPairIndicator label accept b n * K n) -
      sourcesMean u (fun n => labelPairIndicator record accept b n * K n)‖ ≤
      6 * M * LambertDigits.Binary.badTypeError P k := by
  let bad : ℕ → Prop := fun n => LambertDigits.Binary.badType P k n ∨
    LambertDigits.Binary.badType P k (n + b)
  have hpoint (n : ℕ) (hn : n ∈ sample u) :
      ‖labelPairIndicator label accept b n * K n -
        labelPairIndicator record accept b n * K n‖ ≤ if bad n then M else 0 := by
    have hn0 : 0 < n := by have := (mem_Ioc.mp hn).1; omega
    by_cases hbad : bad n
    · rw [if_pos hbad, ← sub_mul, norm_mul]
      have hdiff : ‖labelPairIndicator label accept b n -
          labelPairIndicator record accept b n‖ ≤ 1 := by
        unfold labelPairIndicator
        split_ifs <;> norm_num
      exact (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)).trans (by simpa using hK n)
    · have hnot := not_or.mp hbad
      simp only [if_neg hbad]
      have heq : labelPairIndicator label accept b n =
          labelPairIndicator record accept b n := by
        unfold labelPairIndicator
        rw [hagree n hn0 hnot.1, hagree (n + b) (by omega) hnot.2]
      rw [heq, sub_self, norm_zero]
  have hsum : (∑ n ∈ sample u, if bad n then M else 0) =
      (((sample u).filter bad).card : ℝ) * M := by
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul]
  calc
    _ ≤ (∑ n ∈ sample u,
        ‖labelPairIndicator label accept b n * K n -
          labelPairIndicator record accept b n * K n‖) / u :=
      sources_mean_difference_norm_le hu _ _
    _ ≤ (∑ n ∈ sample u, if bad n then M else 0) / u :=
      div_le_div_of_nonneg_right (sum_le_sum hpoint) hu.le
    _ = (((sample u).filter bad).card : ℝ) * M / u := by rw [hsum]
    _ ≤ (6 * u * LambertDigits.Binary.badTypeError P k) * M / u :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sourcePairBadCardLe P k b hu hb) hM) hu.le
    _ = _ := by field_simp

/-- Paper: prop:res-collision-upper (Proposition 3.4), the literal
original unit class and common phase; both support tests are explicit. -/
def acceptedOriginalLabels (c t r R γ : ℕ) (a b : ℤ × ℤ) : Prop :=
  a.1 ≠ 0 ∧ a.1 % ((c ^ r) ^ R : ℕ) = γ ∧
  b.1 ≠ 0 ∧ b.1 % ((c ^ r) ^ R : ℕ) = γ ∧ a.2 = b.2

variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the actual joint
mark/phase test under one periodic record, with its quantified error.
-/
theorem originalLabelPairMismatchLe (r R γ P k b : ℕ) {u M : ℝ}
    (hu : 0 < u) (hb : (b : ℝ) ≤ u) (hM : 0 ≤ M)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P)
    (K : ℕ → ℂ) (hK : ∀ n, ‖K n‖ ≤ M) :
    ‖sourcesMean u (fun n =>
        labelPairIndicator (d.literalMarkLabel r) (acceptedOriginalLabels c t r R γ) b n * K n) -
      sourcesMean u (fun n =>
        labelPairIndicator (d.periodicMarkLabel r P k) (acceptedOriginalLabels c t r R γ) b n * K n)‖ ≤
      6 * M * LambertDigits.Binary.badTypeError P k :=
  sourceLabelPairMismatchLe _ _ _ P k b hu hb hM
    (fun n hn hgood => (d.periodicMarkLabel_eq_actual hn hS hgood).symm) K hK

end LambertDigits.Partial
