import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-! # A bounded number of small circle steps meets an open arc

The ceiling bound applies also when
the reciprocal of the step is an integer. The arc is the quotient image
of its open real interval, so arcs crossing zero require no convention.
-/

noncomputable section
open Set MeasureTheory
open scoped Topology

namespace LambertDigits.Foundations.Analytic

/-- Paper  lem:res-full-support (Lemma 3.7), the open arc represented by
the interval `(s,s+L)`. For `0 < L ≤ 1` this is the arc of length `L`.
-/
def openCircleArc (s L : ℝ) : Set UnitAddCircle :=
  ((↑) : ℝ → UnitAddCircle) '' Ioo s (s + L)

/-- Paper  lem:res-full-support (Lemma 3.7), the literal open arc is open.
-/
theorem openCircleArcIsOpen (s L : ℝ) : IsOpen (openCircleArc s L) := by
  exact QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

/-- Paper  lem:res-full-support (Lemma 3.7), positive steps cover an arc
using an integer between zero and `ceil (1/v)`.
-/
theorem existsBoundedPositiveCircleStep {v L : ℝ} (hv : 0 < v) (hvL : v < L)
    (s : ℝ) (y : UnitAddCircle) :
    ∃ k : ℕ, k ≤ ⌈1 / v⌉₊ ∧
      (((k : ℝ) * v : ℝ) : UnitAddCircle) + y ∈ openCircleArc s L := by
  let y₀ : ℝ := (AddCircle.equivIoc (1 : ℝ) (s - 1) y : ℝ)
  have hy : s - 1 < y₀ ∧ y₀ ≤ s := by
    simpa only [Set.mem_Ioc, sub_add_cancel, y₀] using (AddCircle.equivIoc (1 : ℝ) (s - 1) y).property
  have hycoe : (y₀ : UnitAddCircle) = y := AddCircle.coe_equivIoc
  let n : ℕ := ⌊(s - y₀) / v⌋₊
  have hnlo : (n : ℝ) ≤ (s - y₀) / v :=
    Nat.floor_le (div_nonneg (sub_nonneg.mpr hy.2) hv.le)
  have hnhi : (s - y₀) / v < (n : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hnupper : n < ⌈1 / v⌉₊ := by
    apply Nat.lt_ceil.mpr
    exact hnlo.trans_lt (div_lt_div_of_pos_right (by linarith : s - y₀ < 1) hv)
  refine ⟨n + 1, by omega, ?_⟩
  have hlo : (n : ℝ) * v ≤ s - y₀ := (le_div_iff₀ hv).mp hnlo
  have hhi : s - y₀ < ((n : ℝ) + 1) * v := (div_lt_iff₀ hv).mp hnhi
  refine ⟨y₀ + ((n + 1 : ℕ) : ℝ) * v, ?_, ?_⟩
  · constructor <;> push_cast <;> nlinarith
  · rw [AddCircle.coe_add, hycoe]
    exact add_comm _ _

/-- Paper  lem:res-full-support (Lemma 3.7), the same ceiling bound
works for either sign of the nonzero real jump.
-/
theorem existsBoundedCircleStep {v L : ℝ} (hv : v ≠ 0) (hvL : |v| < L)
    (s : ℝ) (y : UnitAddCircle) :
    ∃ k : ℕ, k ≤ ⌈1 / |v|⌉₊ ∧
      (((k : ℝ) * v : ℝ) : UnitAddCircle) + y ∈ openCircleArc s L := by
  by_cases hvpos : 0 < v
  · simpa only [abs_of_pos hvpos] using
      existsBoundedPositiveCircleStep hvpos (by simpa only [abs_of_pos hvpos] using hvL) s y
  · have hvneg : v < 0 := lt_of_le_of_ne (le_of_not_gt hvpos) hv
    obtain ⟨k, hk, x, hx, hxy⟩ :=
      existsBoundedPositiveCircleStep (neg_pos.mpr hvneg)
        (by simpa only [abs_of_neg hvneg] using hvL) (-(s + L)) (-y)
    refine ⟨k, by simpa only [abs_of_neg hvneg] using hk, -x, ?_, ?_⟩
    · constructor <;> linarith [hx.1, hx.2]
    · rw [AddCircle.coe_neg, hxy]
      simp only [mul_neg, AddCircle.coe_neg, neg_add, neg_neg]

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.openCircleArcIsOpen
#print axioms LambertDigits.Foundations.Analytic.existsBoundedPositiveCircleStep
#print axioms LambertDigits.Foundations.Analytic.existsBoundedCircleStep
