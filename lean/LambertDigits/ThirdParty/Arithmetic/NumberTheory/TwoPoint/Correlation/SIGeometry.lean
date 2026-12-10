/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.SIScales

/-! # The cutoffs used by the short-interval estimate -/

namespace LambertDigits.Correlation.Construction

open Filter
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Topology

noncomputable section

/-- A small numerical set of conditions for all short-interval windows
at the same scale. -/
structure ShortIntervalRange (X L : ℝ) : Prop where
  X_nonneg : 0 ≤ X
  L_one : 1 ≤ L
  lower_two : 2 ≤ Real.sqrt X / 8
  lower_five : X ^ (2 : ℕ) ≤ (Real.sqrt X / 8) ^ (5 : ℕ)
  short_le_lower : Real.exp (2 * L) ≤ Real.sqrt X / 8
  upper_le_square : 3 * X * Real.exp (2 * L) + 1 ≤ X ^ (2 : ℕ)
  mrt_lower : Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) ≤ Real.sqrt X / 8
  short_ten : 10 ≤ Real.exp (L ^ (199 / 200 : ℝ)) / 2
  modulus_upper : (2 * L) ^ (5 : ℕ) ≤ (Real.log X) ^ (1 / 125 : ℝ)

/-- Every fixed positive correlation scale satisfies these conditions
beyond a threshold. -/
theorem shortIntervalRange_eventually {b : ℝ} (hb : 0 < b) :
    ∀ᶠ X : ℝ in atTop, ShortIntervalRange X (siScale b X) := by
  have hL := tendsto_siScale hb
  have hp := (tendsto_rpow_atTop
    (show (0 : ℝ) < 199 / 200 by norm_num)).comp hL
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop ((8 : ℝ) ^ 5)),
    hL.eventually (eventually_ge_atTop 1),
    hp.eventually (eventually_ge_atTop 20),
    siScale_power_le_log_power b 1 8 1 (by norm_num) (by norm_num),
    siScale_power_le_log_power b 1000 4 1 (by norm_num) (by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (8 * Real.log 8)),
    siScale_modulus_upper b]
    with X hX hsqrt hLone hpow hfirst hlong hlog8 hmod
  change 20 ≤ (siScale b X) ^ (199 / 200 : ℝ) at hpow
  rw [Real.rpow_one, Real.rpow_one] at hfirst
  rw [Real.rpow_one] at hlong
  have hX0 : 0 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hsqrt0 : 0 < Real.sqrt X := by positivity
  have hsmall0 : 0 < Real.sqrt X / 8 := by positivity
  have hlogsmall : Real.log (Real.sqrt X / 8) = Real.log X / 2 - Real.log 8 := by
    rw [Real.log_div hsqrt0.ne' (by norm_num), Real.log_sqrt hX0]
  have hshort : Real.exp (2 * siScale b X) ≤ Real.sqrt X / 8 := by
    apply (Real.exp_le_exp.mpr (show 2 * siScale b X ≤
      Real.log (Real.sqrt X / 8) by rw [hlogsmall]; linarith)).trans_eq
    exact Real.exp_log hsmall0
  have hlong' : Real.exp ((1 / 2 : ℝ) * (siScale b X) ^ (1000 : ℝ)) ≤
      Real.sqrt X / 8 := by
    apply (Real.exp_le_exp.mpr (show (1 / 2 : ℝ) * (siScale b X) ^ (1000 : ℝ) ≤
      Real.log (Real.sqrt X / 8) by rw [hlogsmall]; linarith)).trans_eq
    exact Real.exp_log hsmall0
  have hsqrtX : Real.sqrt X ≤ X := by
    exact Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  have hshortX : Real.exp (2 * siScale b X) ≤ X / 8 := by
    exact hshort.trans (div_le_div_of_nonneg_right hsqrtX (by norm_num))
  have hupper : 3 * X * Real.exp (2 * siScale b X) + 1 ≤ X ^ (2 : ℕ) := by
    have hh := mul_le_mul_of_nonneg_left hshortX (show 0 ≤ 3 * X by positivity)
    nlinarith [sq_nonneg (X - 2)]
  have hfive : X ^ (2 : ℕ) ≤ (Real.sqrt X / 8) ^ (5 : ℕ) := by
    rw [div_pow]
    apply (le_div_iff₀ (show (0 : ℝ) < 8 ^ (5 : ℕ) by norm_num)).mpr
    calc
      X ^ (2 : ℕ) * 8 ^ (5 : ℕ) =
          ((Real.sqrt X) ^ (2 : ℕ)) ^ (2 : ℕ) * 8 ^ (5 : ℕ) := by
        rw [Real.sq_sqrt hX0]
      _ = (Real.sqrt X) ^ (4 : ℕ) * 8 ^ (5 : ℕ) := by ring
      _ ≤ (Real.sqrt X) ^ (4 : ℕ) * Real.sqrt X :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = (Real.sqrt X) ^ (5 : ℕ) := by ring
  refine ⟨hX0, hLone, ?_, hfive, hshort, hupper, hlong', ?_, hmod⟩
  · norm_num at hsqrt
    linarith
  · linarith only [hpow, Real.add_one_le_exp ((siScale b X) ^ (199 / 200 : ℝ))]

/-- The condition η≤1 suffices for the conservative lower endpoint √X/8.
For η=exp(-J) with J≥1, the factor eight could be improved. -/
lemma si_origin_lower {X x η Y : ℝ} (hX : 0 ≤ X)
    (hx : Real.sqrt X / 2 ≤ x) (hη : η ≤ 1)
    (hY : x * Real.exp (-η) ≤ Y) : Real.sqrt X / 8 ≤ Y := by
  have hx0 : 0 ≤ x := (div_nonneg (Real.sqrt_nonneg X) (by norm_num)).trans hx
  have hexp : (1 / 4 : ℝ) ≤ Real.exp (-η) := by
    have hη' := Real.exp_le_exp.mpr (neg_le_neg hη)
    have he : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      linarith [Real.exp_neg_one_gt_d9]
    exact he.trans hη'
  calc
    Real.sqrt X / 8 = (Real.sqrt X / 2) * (1 / 4 : ℝ) := by ring
    _ ≤ x * Real.exp (-η) := mul_le_mul hx hexp (by norm_num) hx0
    _ ≤ Y := hY

/-- The natural-number endpoints supplied to the short-interval theorem
satisfy all range conditions, including the fixed power comparison. -/
theorem ShortIntervalRange.window {X L : ℝ} (h : ShortIntervalRange X L)
    {x η Y : ℝ} {D : ℕ}
    (hxlo : Real.sqrt X / 2 ≤ x) (hxhi : x ≤ 3 * X) (hη : η ≤ 1)
    (hDlo : Real.exp (L ^ (199 / 200 : ℝ)) / 2 ≤ (D : ℝ))
    (hDhi : (D : ℝ) ≤ Real.exp (2 * L))
    (hYlo : x * Real.exp (-η) ≤ Y) (hYhi : Y ≤ x * Real.exp (2 * L)) :
    1 ≤ Y ∧ 10 ≤ D ∧ D ≤ ⌊Y⌋₊ + 1 ∧ 2 ≤ ⌊Y⌋₊ + 1 ∧
      ⌊Y⌋₊ + 1 ≤ ⌊X ^ (2 : ℕ)⌋₊ ∧
      ⌊X ^ (2 : ℕ)⌋₊ ≤ (⌊Y⌋₊ + 1) ^ (5 : ℕ) ∧
      Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) ≤ ((⌊Y⌋₊ + 1 : ℕ) : ℝ) ∧
      mrtModulusCutoff (⌊Y⌋₊ + 1) D ≤ (Real.log X) ^ (1 / 125 : ℝ) := by
  have hYlower := si_origin_lower h.X_nonneg hxlo hη hYlo
  have hYtwo : 2 ≤ Y := h.lower_two.trans hYlower
  have hY0 : 0 ≤ Y := by linarith
  have hYZ : Y ≤ ((⌊Y⌋₊ + 1 : ℕ) : ℝ) := by
    have hh := (Nat.lt_floor_add_one Y).le
    simpa only [Nat.cast_add, Nat.cast_one] using hh
  have hZupper : ((⌊Y⌋₊ + 1 : ℕ) : ℝ) ≤ X ^ (2 : ℕ) := by
    have hfloor := Nat.floor_le hY0
    have hprod := mul_le_mul_of_nonneg_right hxhi (Real.exp_pos (2 * L)).le
    push_cast
    linarith [h.upper_le_square]
  have hZfive : X ^ (2 : ℕ) ≤ (((⌊Y⌋₊ + 1 : ℕ) : ℝ) ^ (5 : ℕ)) := by
    exact h.lower_five.trans
      (pow_le_pow_left₀ (by positivity) (hYlower.trans hYZ) 5)
  have hDten : 10 ≤ D := by exact_mod_cast h.short_ten.trans hDlo
  refine ⟨by linarith, hDten, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast hDhi.trans (h.short_le_lower.trans (hYlower.trans hYZ))
  · exact_mod_cast hYtwo.trans hYZ
  · exact (Nat.le_floor_iff (sq_nonneg X)).mpr hZupper
  · have hh := (Nat.floor_le (sq_nonneg X)).trans hZfive
    exact_mod_cast hh
  · exact h.mrt_lower.trans (hYlower.trans hYZ)
  · exact (mrtModulusCutoff_le_twice_scale (by linarith [h.L_one])
      (by omega) hDhi).trans h.modulus_upper

end
end LambertDigits.Correlation.Construction
