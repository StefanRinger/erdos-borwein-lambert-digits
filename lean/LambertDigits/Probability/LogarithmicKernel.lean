import LambertDigits.Probability.DilationFinite
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The exact integration kernel of logarithmic scale transfer

The factor 1/m comes from integrating u⁻² over [m/2,m].
No additional factor log2 appears.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical Topology
open MeasureTheory Set
namespace LambertDigits.Probability

/-- The weight of a single positive integer summand when integrating
length-normalized scale averages. -/
def scalesLogKernel (m : ℕ) (X : ℝ) : ℝ :=
  ∫ u in Ioc (1 : ℝ) X, if u < (m : ℝ) ∧ (m : ℝ) ≤ 2 * u then u⁻¹ ^ 2 else 0

/-- The elementary integral of the double normalization factor. -/
theorem integral_inv_square {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ u in a..b, u⁻¹ ^ 2) = a⁻¹ - b⁻¹ := by
  have h := integral_zpow (a := a) (b := b) (n := (-2 : ℤ))
    (Or.inr ⟨by norm_num, notMem_uIcc_of_lt ha hb⟩)
  norm_num at h
  calc
    _ = (b⁻¹ - a⁻¹) / (-1) := by simpa [inv_pow] using h
    _ = _ := by ring

/-- The hit condition is exactly the half-open interval [m/2,m). -/
theorem scales_log_kernel_interval (m : ℕ) (X : ℝ) :
    scalesLogKernel m X =
      ∫ u in Icc (1 : ℝ) X ∩ Ico ((m : ℝ) / 2) m, u⁻¹ ^ 2 := by
  have he : (fun u : ℝ => if u < (m : ℝ) ∧ (m : ℝ) ≤ 2 * u then u⁻¹ ^ 2 else 0) =
      (Ico ((m : ℝ) / 2) m).indicator (fun u : ℝ => u⁻¹ ^ 2) := by
    funext u
    simp only [Set.indicator_apply, mem_Ico]
    congr 1
    apply propext
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [scalesLogKernel, he, ← integral_Icc_eq_integral_Ioc,
    integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico]
  rw [Set.inter_comm]

/-- For 2≤m≤X, the weight is exactly 1/m. -/
theorem scales_log_kernel_inner {m : ℕ} {X : ℝ} (hm : 2 ≤ m) (hmX : (m : ℝ) ≤ X) :
    scalesLogKernel m X = 1 / (m : ℝ) := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have he : Icc (1 : ℝ) X ∩ Ico ((m : ℝ) / 2) m = Ico ((m : ℝ) / 2) m := by
    apply Set.inter_eq_right.mpr
    intro u hu
    exact ⟨by linarith [hu.1], hu.2.le.trans hmX⟩
  rw [scales_log_kernel_interval, he, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (m : ℝ) / 2 ≤ m by linarith),
    integral_inv_square (by positivity) hm0]
  field_simp
  <;> ring

/-- Initial summands m=0,1 contribute nothing to the scale integral. -/
theorem scales_log_kernel_small {m : ℕ} (hm : m ≤ 1) (X : ℝ) :
    scalesLogKernel m X = 0 := by
  rw [scales_log_kernel_interval]
  have he : Icc (1 : ℝ) X ∩ Ico ((m : ℝ) / 2) m = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have hmR : (m : ℝ) ≤ 1 := by exact_mod_cast hm
    linarith [hu.1.1, hu.2.2]
  rw [he]
  simp

/-- On the upper boundary X<m≤2X, the weight is exactly 2/m−1/X. -/
theorem scales_log_kernel_boundary {m : ℕ} {X : ℝ} (hX : 1 ≤ X)
    (hXm : X < m) (hmX : (m : ℝ) ≤ 2 * X) :
    scalesLogKernel m X = 2 / (m : ℝ) - 1 / X := by
  have hm : 2 ≤ m := by
    have h : (1 : ℝ) < m := hX.trans_lt hXm
    exact_mod_cast h
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hX0 : 0 < X := by linarith
  have he : Icc (1 : ℝ) X ∩ Ico ((m : ℝ) / 2) m = Icc ((m : ℝ) / 2) X := by
    ext u
    simp only [mem_inter_iff, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨⟨_, huX⟩, ⟨hmu, _⟩⟩
      exact ⟨hmu, huX⟩
    · rintro ⟨hmu, huX⟩
      exact ⟨⟨by linarith, huX⟩, ⟨hmu, huX.trans_lt hXm⟩⟩
  rw [scales_log_kernel_interval, he, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (m : ℝ) / 2 ≤ X by linarith),
    integral_inv_square (by positivity) hX0]
  field_simp
  <;> ring

theorem scales_log_kernel_nonneg (m : ℕ) (X : ℝ) : 0 ≤ scalesLogKernel m X := by
  unfold scalesLogKernel
  apply integral_nonneg
  intro u
  change 0 ≤ if u < (m : ℝ) ∧ (m : ℝ) ≤ 2 * u then u⁻¹ ^ 2 else 0
  split_ifs <;> positivity

theorem scales_log_kernel_boundary_le {m : ℕ} {X : ℝ} (hX : 1 ≤ X)
    (hXm : X < m) (hmX : (m : ℝ) ≤ 2 * X) :
    scalesLogKernel m X ≤ 1 / X := by
  rw [scales_log_kernel_boundary hX hXm hmX]
  have hX0 : 0 < X := by linarith
  have hdiv : 1 / (m : ℝ) ≤ 1 / X := one_div_le_one_div_of_le hX0 hXm.le
  simp only [div_eq_mul_inv, one_mul] at hdiv ⊢
  linarith

theorem scales_log_kernel_indicator (m : ℕ) :
    (fun u : ℝ => if u < (m : ℝ) ∧ (m : ℝ) ≤ 2 * u then u⁻¹ ^ 2 else 0) =
      (Ico ((m : ℝ) / 2) m).indicator (fun u : ℝ => u⁻¹ ^ 2) := by
  funext u
  simp only [Set.indicator_apply, mem_Ico]
  congr 1
  apply propext
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Every individual kernel is integrable on [1,X]. -/
theorem scales_log_kernel_integrable (m : ℕ) (X : ℝ) :
    IntegrableOn (fun u : ℝ => if u < (m : ℝ) ∧ (m : ℝ) ≤ 2 * u then u⁻¹ ^ 2 else 0)
      (Ioc (1 : ℝ) X) := by
  rw [scales_log_kernel_indicator]
  have hc : ContinuousOn (fun u : ℝ => u⁻¹ ^ 2) (Icc (1 : ℝ) X) := by
    apply ContinuousOn.pow
    apply continuousOn_id.inv₀
    intro u hu
    change u ≠ 0
    linarith [hu.1]
  exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator measurableSet_Ico

#print axioms scales_log_kernel_inner
#print axioms scales_log_kernel_boundary

end LambertDigits.Probability
