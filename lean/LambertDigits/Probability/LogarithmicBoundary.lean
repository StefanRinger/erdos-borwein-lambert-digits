import LambertDigits.Probability.LogarithmicTransfer

/-!
# The bounded boundary error in logarithmic transfer

The full harmonically weighted sum additionally contains the initial
term m=1. The upper boundary is exactly X<m≤2X. Together these cost
at most three times a uniform summand bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical Topology
open MeasureTheory Finset
namespace LambertDigits.Probability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def scalesLogSum (a : ℕ → E) (X : ℝ) : E :=
  ∑ m ∈ Ioc 0 ⌊X⌋₊, (m : ℝ)⁻¹ • a m

def scalesLogBoundary (a : ℕ → E) (X : ℝ) : E :=
  ∑ m ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, scalesLogKernel m X • a m

/-- The exact identity before any boundary estimate. -/
theorem scales_log_transfer_identity (a : ℕ → E) {X : ℝ} (hX : 1 ≤ X) :
    (∫ u in Set.Ioc (1 : ℝ) X, u⁻¹ • scalesMean a u) + a 1 =
      scalesLogSum a X + scalesLogBoundary a X := by
  have hX0 : 0 ≤ X := by linarith
  have hfloor : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX)
  have hfloor2 : ⌊X⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_mono (by linarith)
  have hin : (∑ m ∈ Ioc 1 ⌊X⌋₊, scalesLogKernel m X • a m) =
      ∑ m ∈ Ioc 1 ⌊X⌋₊, (m : ℝ)⁻¹ • a m := by
    apply sum_congr rfl
    intro m hm
    have hm' := mem_Ioc.mp hm
    rw [scales_log_kernel_inner (by omega : 2 ≤ m)
      ((Nat.le_floor_iff hX0).mp hm'.2), one_div]
  have hk : (∑ m ∈ Ioc 0 ⌊X⌋₊, scalesLogKernel m X • a m) =
      ∑ m ∈ Ioc 1 ⌊X⌋₊, (m : ℝ)⁻¹ • a m := by
    calc
      _ = scalesLogKernel 1 X • a 1 + ∑ m ∈ Ioc 1 ⌊X⌋₊, scalesLogKernel m X • a m := by
        symm
        simpa using sum_Ioc_consecutive (fun m => scalesLogKernel m X • a m)
          (show 0 ≤ 1 by omega) hfloor
      _ = _ := by rw [scales_log_kernel_small (m := 1) (by omega), zero_smul, zero_add, hin]
  have hl : scalesLogSum a X = a 1 + ∑ m ∈ Ioc 1 ⌊X⌋₊, (m : ℝ)⁻¹ • a m := by
    unfold scalesLogSum
    symm
    simpa using sum_Ioc_consecutive (fun m => (m : ℝ)⁻¹ • a m)
      (show 0 ≤ 1 by omega) hfloor
  rw [scales_log_integral_sum a hX,
    ← sum_Ioc_consecutive (fun m => scalesLogKernel m X • a m) (Nat.zero_le _) hfloor2,
    hk, hl]
  unfold scalesLogBoundary
  abel

/-- At most X+1 integers lie between X and 2X. -/
theorem scales_log_boundary_card {X : ℝ} (hX : 0 ≤ X) :
    ((Ioc ⌊X⌋₊ ⌊2 * X⌋₊).card : ℝ) ≤ X + 1 := by
  rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (show X ≤ 2 * X by linarith))]
  have hu := Nat.floor_le (show 0 ≤ 2 * X by positivity)
  have hl := Nat.lt_floor_add_one X
  linarith

/-- The upper boundary costs at most twice the summand bound. -/
theorem scales_log_boundary_norm (a : ℕ → E) {B X : ℝ} (hB : 0 ≤ B)
    (ha : ∀ m, ‖a m‖ ≤ B) (hX : 1 ≤ X) : ‖scalesLogBoundary a X‖ ≤ 2 * B := by
  have hX0 : 0 < X := by linarith
  have hlocal : ∀ m ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, ‖scalesLogKernel m X • a m‖ ≤ B / X := by
    intro m hm
    have hm' := mem_Ioc.mp hm
    have hXm : X < m := (Nat.floor_lt hX0.le).mp hm'.1
    have hmX : (m : ℝ) ≤ 2 * X := (Nat.le_floor_iff (by positivity)).mp hm'.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (scales_log_kernel_nonneg m X)]
    calc
      _ ≤ scalesLogKernel m X * B :=
        mul_le_mul_of_nonneg_left (ha m) (scales_log_kernel_nonneg m X)
      _ ≤ (1 / X) * B := mul_le_mul_of_nonneg_right (scales_log_kernel_boundary_le hX hXm hmX) hB
      _ = _ := by ring
  calc
    _ ≤ ∑ m ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, ‖scalesLogKernel m X • a m‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, B / X := sum_le_sum hlocal
    _ = ((Ioc ⌊X⌋₊ ⌊2 * X⌋₊).card : ℝ) * (B / X) := by simp
    _ ≤ (X + 1) * (B / X) :=
      mul_le_mul_of_nonneg_right (scales_log_boundary_card hX0.le) (div_nonneg hB hX0.le)
    _ ≤ 2 * B := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hX0).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hX) hB]

/-- Corollary: an explicit finite error without another normalization factor.
-/
theorem scales_log_transfer_error (a : ℕ → E) {B X : ℝ} (hB : 0 ≤ B)
    (ha : ∀ m, ‖a m‖ ≤ B) (hX : 1 ≤ X) :
    ‖(∫ u in Set.Ioc (1 : ℝ) X, u⁻¹ • scalesMean a u) - scalesLogSum a X‖ ≤ 3 * B := by
  have he : (∫ u in Set.Ioc (1 : ℝ) X, u⁻¹ • scalesMean a u) - scalesLogSum a X =
      scalesLogBoundary a X - a 1 := by
    have h := scales_log_transfer_identity a hX
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using h)
  rw [he]
  have h := norm_sub_le (scalesLogBoundary a X) (a 1)
  linarith [scales_log_boundary_norm a hB ha hX, ha 1]

#print axioms scales_log_transfer_identity
#print axioms scales_log_transfer_error

end LambertDigits.Probability
