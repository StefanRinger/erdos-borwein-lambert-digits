import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite independent-sum small-interval bound

The probability of an interval is defined by actual finite convolution of
the coordinate masses.  The local hypotheses are precisely support range,
maximum single atom, and a support counting bound.  In particular, no
small-interval conclusion about the sum is assumed as an input.

The general formula retains the full interval width.  It therefore also
covers the large-interval edge case omitted by the shortened formula in
the original note.
-/

open Finset

namespace LambertDigits.Digits.Foundation.Pivot

structure FiniteSummand where
  support : Finset ℝ
  mass : ℝ → ℝ
  mass_nonneg : ∀ x ∈ support, 0 ≤ mass x
  mass_sum : (∑ x ∈ support, mass x) = 1
  lower : ℝ
  upper : ℝ
  lower_le_upper : lower ≤ upper
  support_bounds : ∀ x ∈ support, lower ≤ x ∧ x ≤ upper
  cap : ℝ
  cap_nonneg : 0 ≤ cap
  mass_le_cap : ∀ x ∈ support, mass x ≤ cap
  separation : ℝ
  separation_pos : 0 < separation
  interval_count : ∀ a b : ℝ, a ≤ b →
    (((support.filter (fun x => a ≤ x ∧ x ≤ b)).card : ℕ) : ℝ) ≤
      (b - a) / separation + 1

noncomputable def intervalMass : List FiniteSummand → ℝ → ℝ → ℝ
  | [], a, b => if a ≤ 0 ∧ 0 ≤ b then 1 else 0
  | X :: rest, a, b =>
      ∑ x ∈ X.support, X.mass x * intervalMass rest (a - x) (b - x)

def lowerSum (L : List FiniteSummand) : ℝ := (L.map FiniteSummand.lower).sum
def upperSum (L : List FiniteSummand) : ℝ := (L.map FiniteSummand.upper).sum
def widthSum (L : List FiniteSummand) : ℝ :=
  (L.map (fun X => X.upper - X.lower)).sum

lemma widthSum_eq (L : List FiniteSummand) : widthSum L = upperSum L - lowerSum L := by
  induction L with
  | nil => simp [widthSum, upperSum, lowerSum]
  | cons X rest ih =>
      simp only [widthSum, upperSum, lowerSum, List.map_cons, List.sum_cons] at *
      linarith

lemma widthSum_nonneg (L : List FiniteSummand) : 0 ≤ widthSum L := by
  induction L with
  | nil => simp [widthSum]
  | cons X rest ih =>
      change 0 ≤ (X.upper - X.lower) + widthSum rest
      exact add_nonneg (sub_nonneg.mpr X.lower_le_upper) ih

lemma lowerSum_le_upperSum (L : List FiniteSummand) : lowerSum L ≤ upperSum L := by
  have h := widthSum_nonneg L
  rw [widthSum_eq] at h
  linarith

lemma intervalMass_nonneg (L : List FiniteSummand) (a b : ℝ) :
    0 ≤ intervalMass L a b := by
  induction L generalizing a b with
  | nil => simp only [intervalMass]; split <;> norm_num
  | cons X rest ih =>
      exact Finset.sum_nonneg fun x hx => mul_nonneg (X.mass_nonneg x hx) (ih _ _)

lemma intervalMass_le_one (L : List FiniteSummand) (a b : ℝ) :
    intervalMass L a b ≤ 1 := by
  induction L generalizing a b with
  | nil => simp only [intervalMass]; split <;> norm_num
  | cons X rest ih =>
      calc
        intervalMass (X :: rest) a b ≤ ∑ x ∈ X.support, X.mass x * 1 := by
          apply Finset.sum_le_sum
          intro x hx
          exact mul_le_mul_of_nonneg_left (ih _ _) (X.mass_nonneg x hx)
        _ = 1 := by simpa only [mul_one] using X.mass_sum

lemma intervalMass_eq_zero_of_disjoint (L : List FiniteSummand) (a b : ℝ)
    (hdisjoint : b < lowerSum L ∨ upperSum L < a) : intervalMass L a b = 0 := by
  induction L generalizing a b with
  | nil =>
      simp only [lowerSum, upperSum, List.map_nil, List.sum_nil] at hdisjoint
      simp only [intervalMass]
      split
      · rename_i hmem
        rcases hdisjoint with h | h <;> linarith [hmem.1, hmem.2]
      · rfl
  | cons X rest ih =>
      change (∑ x ∈ X.support, X.mass x * intervalMass rest (a - x) (b - x)) = 0
      apply Finset.sum_eq_zero
      intro x hx
      have hbounds := X.support_bounds x hx
      have hrest : b - x < lowerSum rest ∨ upperSum rest < a - x := by
        change b < X.lower + lowerSum rest ∨ X.upper + upperSum rest < a at hdisjoint
        rcases hdisjoint with h | h
        · exact Or.inl (by linarith [hbounds.1])
        · exact Or.inr (by linarith [hbounds.2])
      rw [ih _ _ hrest, mul_zero]

noncomputable def intervalBound : List FiniteSummand → ℝ → ℝ
  | [], _ => 1
  | X :: rest, δ =>
      X.cap * ((δ + widthSum rest) / X.separation + 1) * intervalBound rest δ

lemma intervalBound_nonneg (L : List FiniteSummand) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ intervalBound L δ := by
  induction L with
  | nil => norm_num [intervalBound]
  | cons X rest ih =>
      exact mul_nonneg
        (mul_nonneg X.cap_nonneg
          (add_nonneg (div_nonneg (add_nonneg hδ (widthSum_nonneg rest))
            X.separation_pos.le) (by norm_num))) ih

/-- General finite form of Lemma, with no restriction on the interval width.
-/
theorem intervalMass_le_general_bound (L : List FiniteSummand) {δ : ℝ}
    (hδ : 0 ≤ δ) (a : ℝ) :
    intervalMass L a (a + δ) ≤ intervalBound L δ := by
  classical
  induction L generalizing a with
  | nil => simp only [intervalMass, intervalBound]; split <;> norm_num
  | cons X rest ih =>
      let lo := a - upperSum rest
      let hi := a + δ - lowerSum rest
      let S := X.support.filter (fun x => lo ≤ x ∧ x ≤ hi)
      have hQ : 0 ≤ intervalBound rest δ := intervalBound_nonneg rest hδ
      have hwidth : hi - lo = δ + widthSum rest := by
        dsimp [lo, hi]
        rw [widthSum_eq]
        ring
      have hlohi : lo ≤ hi := by
        have hw := widthSum_nonneg rest
        linarith
      have hcard : (S.card : ℝ) ≤ (δ + widthSum rest) / X.separation + 1 := by
        simpa only [S, hwidth] using X.interval_count lo hi hlohi
      have hrestrict : intervalMass (X :: rest) a (a + δ) =
          ∑ x ∈ S, X.mass x * intervalMass rest (a - x) (a + δ - x) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x hx hnot
        have hout : ¬(lo ≤ x ∧ x ≤ hi) := by
          simpa only [S, Finset.mem_filter, hx, true_and] using hnot
        have hzero : intervalMass rest (a - x) (a + δ - x) = 0 := by
          apply intervalMass_eq_zero_of_disjoint
          dsimp [lo, hi] at hout
          by_cases hleft : a - upperSum rest ≤ x
          · have hright : a + δ - lowerSum rest < x :=
              lt_of_not_ge (fun h => hout ⟨hleft, h⟩)
            exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        rw [hzero, mul_zero]
      rw [hrestrict]
      calc
        (∑ x ∈ S, X.mass x * intervalMass rest (a - x) (a + δ - x))
            ≤ ∑ x ∈ S, X.cap * intervalBound rest δ := by
          apply Finset.sum_le_sum
          intro x hx
          have hxS : x ∈ X.support := (Finset.mem_filter.mp hx).1
          have htail : intervalMass rest (a - x) (a + δ - x) ≤ intervalBound rest δ := by
            convert ih (a - x) using 1
            congr 1
            ring
          exact mul_le_mul (X.mass_le_cap x hxS) htail
            (intervalMass_nonneg rest _ _) X.cap_nonneg
        _ = (S.card : ℝ) * (X.cap * intervalBound rest δ) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((δ + widthSum rest) / X.separation + 1) *
            (X.cap * intervalBound rest δ) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg X.cap_nonneg hQ)
        _ = intervalBound (X :: rest) δ := by simp only [intervalBound]; ring

def SmallForProperPrefix : List FiniteSummand → ℝ → Prop
  | [], _ => True
  | [_], _ => True
  | X :: Y :: rest, δ => δ ≤ X.separation ∧ SmallForProperPrefix (Y :: rest) δ

noncomputable def shortIntervalBound : List FiniteSummand → ℝ → ℝ
  | [], _ => 1
  | [X], δ => X.cap * (δ / X.separation + 1)
  | X :: Y :: rest, δ =>
      X.cap * (widthSum (Y :: rest) / X.separation + 2) *
        shortIntervalBound (Y :: rest) δ

lemma shortIntervalBound_nonneg (L : List FiniteSummand) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ shortIntervalBound L δ := by
  induction L with
  | nil => norm_num [shortIntervalBound]
  | cons X rest ih =>
      cases rest with
      | nil =>
          exact mul_nonneg X.cap_nonneg
            (add_nonneg (div_nonneg hδ X.separation_pos.le) (by norm_num))
      | cons Y rest =>
          exact mul_nonneg
            (mul_nonneg X.cap_nonneg
              (add_nonneg (div_nonneg (widthSum_nonneg _) X.separation_pos.le)
                (by norm_num))) ih

lemma intervalBound_le_short (L : List FiniteSummand) {δ : ℝ}
    (hδ : 0 ≤ δ) (hsmall : SmallForProperPrefix L δ) :
    intervalBound L δ ≤ shortIntervalBound L δ := by
  induction L with
  | nil => simp [intervalBound, shortIntervalBound]
  | cons X rest ih =>
      cases rest with
      | nil => simp [intervalBound, shortIntervalBound, widthSum]
      | cons Y rest =>
          have hhead : δ ≤ X.separation := hsmall.1
          have hrest := ih hsmall.2
          have hdiv : δ / X.separation ≤ 1 :=
            (div_le_one X.separation_pos).2 hhead
          have hfactor : (δ + widthSum (Y :: rest)) / X.separation + 1 ≤
              widthSum (Y :: rest) / X.separation + 2 := by
            rw [add_div]
            linarith
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left hfactor X.cap_nonneg) hrest
            (intervalBound_nonneg _ hδ)
            (mul_nonneg X.cap_nonneg
              (add_nonneg (div_nonneg (widthSum_nonneg _) X.separation_pos.le)
                (by norm_num)))

/-- The shortened `+2` formula, with precisely its proper-prefix width condition. -/
theorem intervalMass_le_short_bound (L : List FiniteSummand) {δ : ℝ}
    (hδ : 0 ≤ δ) (hsmall : SmallForProperPrefix L δ) (a : ℝ) :
    intervalMass L a (a + δ) ≤ shortIntervalBound L δ :=
  (intervalMass_le_general_bound L hδ a).trans (intervalBound_le_short L hδ hsmall)

end LambertDigits.Digits.Foundation.Pivot
