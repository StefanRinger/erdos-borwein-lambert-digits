import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # A uniform Abel bound with an actual head and tail cutoff -/
noncomputable section
open Finset Filter MeasureTheory Asymptotics Set
open scoped Topology
namespace LambertDigits.NumberFields.Binary.TwistedIdeals

/-- The head uses a linear summatory bound, while the tail uses a genuinely
smaller power. All constants and the cutoff remain explicit. -/
theorem LSeries_norm_le_cutoff (a : ℕ → ℂ) {D C Q R r X s : ℝ}
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (hr : 0 ≤ r) (hr1 : r < 1) (hX : 1 ≤ X) (hs : 1 < s) (hs2 : s ≤ 2)
    (hlin : ∀ N : ℕ, 0 < N → ‖∑ n ∈ Icc 1 N, a n‖ ≤ D * N)
    (htail : ∀ N : ℕ, 0 < N → ‖∑ n ∈ Icc 1 N, a n‖ ≤ C * (Q + R * (N : ℝ) ^ r))
    (hsum : LSeriesSummable a s) :
    ‖LSeries a s‖ ≤ 2 * (D * Real.log X + C * (Q / X + R * X ^ (r - 1) / (1 - r))) := by
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  let A : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n
  let f : ℝ → ℂ := (Set.Ioi 1).indicator (fun t => A t * (t : ℂ) ^ (-((s : ℂ) + 1)))
  let g₁ : ℝ → ℝ := (Set.Ioc 1 X).indicator (fun t => D * t⁻¹)
  let g₂ : ℝ → ℝ := (Set.Ioi X).indicator (fun t => C * (Q * t ^ (-2 : ℝ) + R * t ^ (r - 2)))
  have hi : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc 1 X) := by
    have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc 1 X) :=
      continuousOn_id.inv₀ (fun t ht => (zero_lt_one.trans_le ht.1).ne')
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h₂ : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioi X) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hX0
  have hᵣ : IntegrableOn (fun t : ℝ => t ^ (r - 2)) (Set.Ioi X) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hX0
  have hg₁ : Integrable g₁ := IntegrableOn.integrable_indicator (hi.const_mul D) measurableSet_Ioc
  have hg₂ : Integrable g₂ := IntegrableOn.integrable_indicator
    (((h₂.const_mul Q).add (hᵣ.const_mul R)).const_mul C) measurableSet_Ioi
  have hgi₁ : ∫ t, g₁ t = D * Real.log X := by
    rw [show g₁ = (Set.Ioc 1 X).indicator (fun t => D * t⁻¹) from rfl,
      integral_indicator measurableSet_Ioc, integral_const_mul,
      ← intervalIntegral.integral_of_le hX, integral_inv_of_pos zero_lt_one hX0, div_one]
  have hgi₂ : ∫ t, g₂ t = C * (Q / X + R * X ^ (r - 1) / (1 - r)) := by
    rw [show g₂ = (Set.Ioi X).indicator (fun t => C * (Q * t ^ (-2 : ℝ) + R * t ^ (r - 2))) from rfl,
      integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_add (h₂.const_mul Q) (hᵣ.const_mul R), integral_const_mul, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hX0,
      integral_Ioi_rpow_of_lt (by linarith : r - 2 < -1) hX0]
    norm_num only
    rw [Real.rpow_neg_one, show r - 2 + 1 = r - 1 by ring]
    field_simp [sub_ne_zero.mpr hr1.ne, sub_ne_zero.mpr hr1.ne']
    <;> ring
  have hpoint : ∀ t : ℝ, ‖f t‖ ≤ g₁ t + g₂ t := by
    intro t
    by_cases ht : 1 < t
    · have ht0 : 0 < t := zero_lt_one.trans ht
      have hN : 0 < ⌊t⌋₊ := (Nat.one_le_floor_iff t).mpr ht.le
      have hfloor : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0.le
      have hpow : ‖(t : ℂ) ^ (-((s : ℂ) + 1))‖ ≤ t ^ (-2 : ℝ) := by
        rw [show -((s : ℂ) + 1) = ((-(s + 1) : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow ht0.le, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
        exact Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
      have hf : ‖f t‖ ≤ ‖A t‖ * t ^ (-2 : ℝ) := by
        rw [show f t = A t * (t : ℂ) ^ (-((s : ℂ) + 1)) by simp [f, ht], norm_mul]
        exact mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      by_cases htx : t ≤ X
      · have hb : ‖A t‖ ≤ D * t := (hlin ⌊t⌋₊ hN).trans (mul_le_mul_of_nonneg_left hfloor hD)
        have heq : t * t ^ (-2 : ℝ) = t⁻¹ := by
          rw [show (-2 : ℝ) = (-1 : ℝ) + (-1 : ℝ) by norm_num,
            Real.rpow_add ht0, Real.rpow_neg_one]
          field_simp
        simp only [g₁, g₂, Set.indicator_of_mem (show t ∈ Set.Ioc 1 X from ⟨ht, htx⟩),
          Set.indicator_of_notMem (show t ∉ Set.Ioi X from not_lt.mpr htx), add_zero]
        calc
          _ ≤ ‖A t‖ * t ^ (-2 : ℝ) := hf
          _ ≤ D * t * t ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg ht0.le _)
          _ = D * t⁻¹ := by rw [mul_assoc, heq]
      · have hxt : X < t := lt_of_not_ge htx
        have hb : ‖A t‖ ≤ C * (Q + R * t ^ r) := (htail ⌊t⌋₊ hN).trans (by
          gcongr)
        simp only [g₁, g₂, Set.indicator_of_notMem (show t ∉ Set.Ioc 1 X from fun h => htx h.2),
          Set.indicator_of_mem (show t ∈ Set.Ioi X from hxt), zero_add]
        calc
          _ ≤ ‖A t‖ * t ^ (-2 : ℝ) := hf
          _ ≤ C * (Q + R * t ^ r) * t ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg ht0.le _)
          _ = C * (Q * t ^ (-2 : ℝ) + R * t ^ (r - 2)) := by
            rw [show r - 2 = r + (-2 : ℝ) by ring, Real.rpow_add ht0]
            ring
    · have hnx : t ∉ Set.Ioi X := fun h => ht (hX.trans_lt h)
      simp [f, g₁, g₂, ht, hnx]
  have hmajor := norm_integral_le_of_norm_le (hg₁.add hg₂) (Filter.Eventually.of_forall hpoint)
  simp only [Pi.add_apply] at hmajor
  rw [integral_add hg₁ hg₂, hgi₁, hgi₂] at hmajor
  have hO : (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n) =O[atTop] (fun N : ℕ => (N : ℝ) ^ (1 : ℝ)) := by
    apply IsBigO.of_bound D
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    simpa only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)] using hlin N hN
  rw [LSeries_eq_mul_integral a zero_le_one hs hsum hO, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hs)]
  have hfint : (∫ t, f t) = ∫ t in Set.Ioi 1, A t * (t : ℂ) ^ (-((s : ℂ) + 1)) :=
    integral_indicator measurableSet_Ioi
  rw [← hfint]
  exact (mul_le_mul_of_nonneg_left hmajor (zero_lt_one.trans hs).le).trans
    (mul_le_mul_of_nonneg_right hs2 ((norm_nonneg _).trans hmajor))

end LambertDigits.NumberFields.Binary.TwistedIdeals
