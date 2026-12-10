import LambertDigits.MultiValue.Model.Exponential.FullCards
import LambertDigits.Resonance.Geometry.Converse.MantissasIntervals

/-! # Exact real size and site mantissa for full cards

The construction uses a real logarithmic size, rather than the integer
pivot height. The identity below is exact at every site and permits an
arbitrary choice of pivot class. The site mantissa contains all outside
class counts; the size contains all nonpivot Poisson counts.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential

open Finset LambertDigits.Resonance.Geometry.Converse
open scoped BigOperators Classical

variable {rank : ℕ}

/-- The class logarithms in the current pivot base. -/
def logCoordinate (values : Fin rank → ℝ) (pivot b : Fin rank) : ℝ :=
  Real.log (values b) / Real.log (values pivot)

/-- The expansion-base logarithm in the current pivot base. -/
def baseLogCoordinate (values : Fin rank → ℝ) (pivot : Fin rank) (base : ℝ) : ℝ :=
  Real.log base / Real.log (values pivot)

/-- The pivot logarithmic coordinate is exactly one. -/
theorem logCoordinate_pivot {values : Fin rank → ℝ} (pivot : Fin rank)
    (hpivot : 1 < values pivot) : logCoordinate values pivot pivot = 1 :=
  div_self (Real.log_pos hpivot).ne'

/-- Exact change of logarithmic base for the class values. -/
theorem log_mul_logCoordinate {values : Fin rank → ℝ} (pivot : Fin rank)
    (hpivot : 1 < values pivot) (b : Fin rank) :
    Real.log (values pivot) * logCoordinate values pivot b = Real.log (values b) := by
  unfold logCoordinate
  exact mul_div_cancel₀ _ (Real.log_pos hpivot).ne'

/-- Exact change of logarithmic base for the expansion base. -/
theorem log_mul_baseLogCoordinate {values : Fin rank → ℝ} (pivot : Fin rank)
    (hpivot : 1 < values pivot) (base : ℝ) :
    Real.log (values pivot) * baseLogCoordinate values pivot base = Real.log base := by
  unfold baseLogCoordinate
  exact mul_div_cancel₀ _ (Real.log_pos hpivot).ne'

/-- the full site factor.
-/
def multiSiteMantissa (pivotValue alpha : ℝ) (theta : Fin rank → ℝ)
    (outside center : Fin rank → ℤ) (j : ℕ) : ℝ :=
  pivotValue ^ (xi alpha (j : ℤ) +
    ∑ b : Fin rank, theta b * ((outside b : ℝ) - (center b : ℝ)))

/-- All class powers combine into one real power in the pivot base. -/
theorem product_powers_eq_pivot_rpow {values theta : Fin rank → ℝ} {pivotValue : ℝ}
    (hvalue : ∀ b, 0 < values b) (hpivot : 0 < pivotValue)
    (hlog : ∀ b, Real.log pivotValue * theta b = Real.log (values b))
    (counts : Fin rank → ℕ) (outside : Fin rank → ℤ) :
    (∏ b : Fin rank, values b ^ counts b) * (∏ b : Fin rank, values b ^ outside b) =
      pivotValue ^ (∑ b : Fin rank, theta b * ((counts b : ℝ) + (outside b : ℝ))) := by
  rw [← Finset.prod_mul_distrib, Real.rpow_sum_of_pos hpivot]
  apply Finset.prod_congr rfl
  intro b _
  rw [← Real.rpow_natCast (values b) (counts b),
    ← Real.rpow_intCast (values b) (outside b)]
  simp only [Real.rpow_def_of_pos (hvalue b), Real.rpow_def_of_pos hpivot]
  rw [← Real.exp_add]
  congr 1
  rw [← hlog b]
  ring

/-- the exact coefficient term is a site mantissa
times the real size of the full card. This is the algebraic form before
specializing the logarithmic coordinates to ratios of logarithms.
-/
theorem full_term_eq_card_size_mul_site_mantissa
    {values theta : Fin rank → ℝ} {base alpha : ℝ} (pivot : Fin rank)
    (hvalue : ∀ b, 0 < values b) (hbase : 0 < base)
    (htheta : theta pivot = 1)
    (hlog : ∀ b, Real.log (values pivot) * theta b = Real.log (values b))
    (hbaseLog : Real.log (values pivot) * alpha = Real.log base)
    (counts : Fin rank → ℕ) (outside center : Fin rank → ℤ) (j : ℕ) :
    ((∏ b : Fin rank, values b ^ counts b) *
        (∏ b : Fin rank, values b ^ outside b)) / base ^ j =
      multiSiteMantissa (values pivot) alpha theta outside center j *
        (values pivot) ^ cardSize theta center
          (cardOfCounts pivot (siteOffset alpha (center pivot) (j : ℤ)) counts) := by
  have hbasePower : base ^ j = (values pivot) ^ (alpha * (j : ℝ)) := by
    rw [← Real.rpow_natCast base j]
    simp only [Real.rpow_def_of_pos hbase, Real.rpow_def_of_pos (hvalue pivot)]
    congr 1
    rw [← hbaseLog]
    ring
  rw [product_powers_eq_pivot_rpow hvalue (hvalue pivot) hlog, hbasePower,
    ← Real.rpow_sub (hvalue pivot)]
  unfold multiSiteMantissa
  rw [← Real.rpow_add (hvalue pivot)]
  congr 1
  unfold cardSize cardOfCounts siteOffset xi
  simp only [Int.cast_sub, Int.cast_natCast]
  rw [sum_eq_pivot_add_other pivot
      (fun b => theta b * ((counts b : ℝ) + (outside b : ℝ))),
    sum_eq_pivot_add_other pivot
      (fun b => theta b * ((outside b : ℝ) - (center b : ℝ))), htheta]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- literal logarithmic coordinates, for any
positive real expansion base and any pivot value greater than one.
-/
theorem full_term_eq_card_size_mul_site_mantissa_log
    {values : Fin rank → ℝ} {base : ℝ} (pivot : Fin rank)
    (hvalue : ∀ b, 0 < values b) (hpivot : 1 < values pivot) (hbase : 0 < base)
    (counts : Fin rank → ℕ) (outside center : Fin rank → ℤ) (j : ℕ) :
    ((∏ b : Fin rank, values b ^ counts b) *
        (∏ b : Fin rank, values b ^ outside b)) / base ^ j =
      multiSiteMantissa (values pivot) (baseLogCoordinate values pivot base)
          (logCoordinate values pivot) outside center j *
        (values pivot) ^ cardSize (logCoordinate values pivot) center
          (cardOfCounts pivot
            (siteOffset (baseLogCoordinate values pivot base) (center pivot) (j : ℤ)) counts) :=
  full_term_eq_card_size_mul_site_mantissa pivot hvalue hbase
    (logCoordinate_pivot pivot hpivot) (log_mul_logCoordinate pivot hpivot)
    (log_mul_baseLogCoordinate pivot hpivot base) counts outside center j

/-- the full site mantissa has the uniform positive
range required by the tower argument.
-/
theorem multiSiteMantissa_bounds {pivotValue alpha radius : ℝ}
    {theta : Fin rank → ℝ} (hpivot : 1 < pivotValue)
    (htheta : ∀ b, 0 ≤ theta b) (outside center : Fin rank → ℤ) (j : ℕ)
    (hdev : ∀ b, |(outside b : ℝ) - (center b : ℝ)| ≤ radius) :
    pivotValue ^ (-(∑ b : Fin rank, theta b) * radius) ≤
        multiSiteMantissa pivotValue alpha theta outside center j ∧
      multiSiteMantissa pivotValue alpha theta outside center j <
        pivotValue ^ ((∑ b : Fin rank, theta b) * radius + 1) := by
  have hlo : -(∑ b : Fin rank, theta b) * radius ≤
      ∑ b : Fin rank, theta b * ((outside b : ℝ) - (center b : ℝ)) := by
    calc
      -(∑ b : Fin rank, theta b) * radius =
          ∑ b : Fin rank, theta b * (-radius) := by rw [← Finset.sum_mul]; ring
      _ ≤ _ := Finset.sum_le_sum (fun b _ =>
        mul_le_mul_of_nonneg_left (abs_le.mp (hdev b)).1 (htheta b))
  have hhi : (∑ b : Fin rank, theta b * ((outside b : ℝ) - (center b : ℝ))) ≤
      (∑ b : Fin rank, theta b) * radius := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun b _ =>
      mul_le_mul_of_nonneg_left (abs_le.mp (hdev b)).2 (htheta b))
  constructor
  · apply Real.rpow_le_rpow_of_exponent_le hpivot.le
    exact hlo.trans (le_add_of_nonneg_left (xi_nonneg alpha (j : ℤ)))
  · apply Real.rpow_lt_rpow_of_exponent_lt hpivot
    exact add_lt_add_of_lt_of_le (xi_lt_one alpha (j : ℤ)) hhi |>.trans_eq (add_comm _ _)

#print axioms product_powers_eq_pivot_rpow
#print axioms full_term_eq_card_size_mul_site_mantissa_log
#print axioms multiSiteMantissa_bounds

end LambertDigits.MultiValue.Model.Exponential
