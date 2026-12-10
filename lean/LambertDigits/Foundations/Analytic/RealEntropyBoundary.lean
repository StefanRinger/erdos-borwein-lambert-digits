import LambertDigits.Foundations.Analytic.RealAPRecordEntropy
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RemainderBoundaryScales

/-! Genuine real-scale boundary estimates.
Only the finite auxiliary upper bound X=floor(3N) is an integer; N,
the interval, the normalization, and all limiting filters are unchanged.
The generic kernels also supply the square-defect estimate in F.9. -/
noncomputable section
open Filter Real LambertDigits.Normality.Divergence
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:Frest (Lemma F.3), the actual finite prime-power support has a real square-root bound. -/
theorem realBoundarySqrtLe {N : ℝ} (hN : 0 ≤ N) :
    (Nat.sqrt ⌊3 * N⌋₊ : ℝ) ≤ 2 * N ^ (1 / 2 : ℝ) := by
  have hsq : (Nat.sqrt ⌊3 * N⌋₊ : ℝ) ^ 2 ≤ (⌊3 * N⌋₊ : ℝ) := by
    exact_mod_cast (show (Nat.sqrt ⌊3 * N⌋₊) ^ 2 ≤ ⌊3 * N⌋₊ by
      simpa only [pow_two] using Nat.sqrt_le ⌊3 * N⌋₊)
  have hf : (⌊3 * N⌋₊ : ℝ) ≤ 3 * N := Nat.floor_le (by positivity)
  have hp : (N ^ (1 / 2 : ℝ)) ^ 2 = N := by
    rw [← rpow_natCast, ← rpow_mul hN]
    norm_num
  have hp0 := rpow_nonneg hN (1 / 2 : ℝ)
  have hs0 : (0 : ℝ) ≤ Nat.sqrt ⌊3 * N⌋₊ := Nat.cast_nonneg _
  nlinarith

/-- Paper: lem:Frest (Lemma F.3), the auxiliary prime-power exponent cap is bounded by the real logarithm. -/
theorem realBoundaryLogLe {N : ℝ} (hN : 3 ≤ N) :
    (Nat.log 2 ⌊3 * N⌋₊ : ℝ) ≤ (2 / log 2) * log N := by
  have hN0 : 0 < N := by linarith
  have hx : 0 < ⌊3 * N⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hxR : (0 : ℝ) < ⌊3 * N⌋₊ := by exact_mod_cast hx
  have h := LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.nat_log_two_le_log hx
  have hfloor := log_le_log hxR (Nat.floor_le (by positivity : 0 ≤ 3 * N))
  have hthree : log (3 : ℝ) ≤ log N := log_le_log (by norm_num) hN
  rw [log_mul (by norm_num : (3 : ℝ) ≠ 0) hN0.ne'] at hfloor
  have hbound : log (⌊3 * N⌋₊ : ℝ) ≤ 2 * log N := by linarith
  exact h.trans ((div_le_div_of_nonneg_right hbound
    (log_pos (by norm_num : (1 : ℝ) < 2)).le).trans_eq (by ring))

/-- Paper: lem:Frest (Lemma F.3), the genuine real AP prime-power boundary term tends to zero. -/
theorem realPrimePowerBoundaryTendstoZero {α : Type*} {l : Filter α}
    (N : α → ℝ) (Q : α → ℕ) (hN : Tendsto N l atTop)
    (hQ : ∀ᶠ x in l, (Q x : ℝ) ≤ N x ^ (1 / 4 : ℝ)) :
    Tendsto (fun x => 4 * (Q x : ℝ) * (Nat.sqrt ⌊3 * N x⌋₊ : ℝ) *
      (Nat.log 2 ⌊3 * N x⌋₊ : ℝ) / N x) l (𝓝 0) := by
  have hlim := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero.comp hN).const_mul (16 / log 2)
  simp only [mul_zero, Function.comp_def] at hlim
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hN.eventually_ge_atTop 0] with x hx
    positivity
  · filter_upwards [hQ, hN.eventually_ge_atTop 3] with x hQx hNx
    have hpos : 0 < N x := by linarith
    have hs := realBoundarySqrtLe hpos.le
    have hl := realBoundaryLogLe hNx
    have hp : N x ^ (1 / 4 : ℝ) * N x ^ (1 / 2 : ℝ) / N x =
        1 / N x ^ (1 / 4 : ℝ) := by
      calc
        _ = N x ^ ((1 / 4 : ℝ) + (1 / 2 : ℝ)) / N x ^ (1 : ℝ) := by
          rw [rpow_add hpos, rpow_one]
        _ = N x ^ ((1 / 4 : ℝ) + (1 / 2 : ℝ) - 1) := (rpow_sub hpos _ _).symm
        _ = N x ^ (-(1 / 4 : ℝ)) := by congr 1; norm_num
        _ = _ := by simp only [rpow_neg hpos.le, one_div]
    calc
      _ ≤ 4 * N x ^ (1 / 4 : ℝ) * (2 * N x ^ (1 / 2 : ℝ)) *
          ((2 / log 2) * log (N x)) / N x := by
        apply div_le_div_of_nonneg_right _ hpos.le
        gcongr
      _ = (16 / log 2) * (log (N x) / N x ^ (1 / 4 : ℝ)) := by
        calc
          _ = (16 / log 2) * log (N x) *
            (N x ^ (1 / 4 : ℝ) * N x ^ (1 / 2 : ℝ) / N x) := by ring
          _ = _ := by rw [hp]; ring

/-- Paper: lem:Frest (Lemma F.3), the actual capped-coordinate boundary term tends to zero. -/
theorem realSmallValuationBoundaryTendstoZero {α : Type*} {l : Filter α}
    (N : α → ℝ) (Q : α → ℕ) (hN : Tendsto N l atTop)
    (hQ : ∀ᶠ x in l, (Q x : ℝ) ≤ N x ^ (1 / 4 : ℝ)) :
    Tendsto (fun x => 4 * (Q x : ℝ) * (Nat.log 2 ⌊3 * N x⌋₊ : ℝ) / N x) l (𝓝 0) := by
  apply squeeze_zero' ?_ ?_ (realPrimePowerBoundaryTendstoZero N Q hN hQ)
  · filter_upwards [hN.eventually_ge_atTop 0] with x hx
    positivity
  · filter_upwards [hN.eventually_ge_atTop 1] with x hx
    have hfloor : 1 ≤ ⌊3 * N x⌋₊ := (Nat.one_le_floor_iff _).mpr (by linarith)
    have hs : 1 ≤ Nat.sqrt ⌊3 * N x⌋₊ := Nat.le_sqrt.mpr (by simpa using hfloor)
    have hsr : (1 : ℝ) ≤ Nat.sqrt ⌊3 * N x⌋₊ := by exact_mod_cast hs
    apply div_le_div_of_nonneg_right _ (by linarith : 0 ≤ N x)
    nlinarith [mul_nonneg (show 0 ≤ 4 * (Q x : ℝ) * (Nat.log 2 ⌊3 * N x⌋₊ : ℝ) by positivity)
      (sub_nonneg.mpr hsr)]

/-- Paper: lem:Frest (Lemma F.3), the literal real repeated-record mean budget tends to zero. -/
theorem realRepeatedMomentTendstoZero {α : Type*} {l : Filter α}
    (N : α → ℝ) (Q D : α → ℕ) (hN : Tendsto N l atTop)
    (hQ : ∀ᶠ x in l, (Q x : ℝ) ≤ N x ^ (1 / 4 : ℝ))
    (hD : Tendsto D l atTop) :
    Tendsto (fun x => realRepeatedMomentBound (N x) (Q x) (D x) ⌊3 * N x⌋₊) l (𝓝 0) := by
  have hd := (tendsto_natCast_atTop_atTop.comp hD :
    Tendsto (fun x => (D x : ℝ)) l atTop).inv_tendsto_atTop
  simpa only [realRepeatedMomentBound, one_div, Pi.inv_apply, Function.comp_def, zero_add]
    using hd.add (realPrimePowerBoundaryTendstoZero N Q hN hQ)

/-- Paper: lem:Frest (Lemma F.3), the literal real small-coordinate mean budget tends to one. -/
theorem realSmallMomentTendstoOne {α : Type*} {l : Filter α}
    (N : α → ℝ) (Q : α → ℕ) (hN : Tendsto N l atTop)
    (hQ : ∀ᶠ x in l, (Q x : ℝ) ≤ N x ^ (1 / 4 : ℝ)) :
    Tendsto (fun x => realSmallResidualMomentBound (N x) (Q x) ⌊3 * N x⌋₊) l (𝓝 1) := by
  simpa only [realSmallResidualMomentBound, add_zero] using
    (realSmallValuationBoundaryTendstoZero N Q hN hQ).const_add 1

/-- Paper: lem:Q (Lemma F.9), the actual dilation lies below the real square-root scale. -/
theorem realDilationLeSqrtEventually {α : Type*} {l : Filter α}
    (N : α → ℝ) (D : α → ℕ) (hN : Tendsto N l atTop)
    (hD : ∀ᶠ x in l, (D x : ℝ) ≤ N x ^ (1 / 8 : ℝ)) :
    ∀ᶠ x in l, (D x : ℝ) ≤ sqrt (N x) := by
  filter_upwards [hN.eventually_ge_atTop 1, hD] with x hx hDx
  rw [sqrt_eq_rpow]
  exact hDx.trans (rpow_le_rpow_of_exponent_le hx (by norm_num))

/-- Paper: lem:Q (Lemma F.9), the real conditional boundary term is negligible uniformly in the source residue. -/
theorem realDilationBoundaryTendstoZero {α : Type*} {l : Filter α}
    (N : α → ℝ) (Q D : α → ℕ) (hN : Tendsto N l atTop)
    (hQ : ∀ᶠ x in l, (Q x : ℝ) ≤ N x ^ (1 / 8 : ℝ))
    (hD : ∀ᶠ x in l, (D x : ℝ) ≤ N x ^ (1 / 8 : ℝ)) :
    Tendsto (fun x => 2 * (D x : ℝ) * (Q x : ℝ) * sqrt (N x) / N x) l (𝓝 0) := by
  have hlim := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hN).const_mul 2
  simp only [mul_zero, Function.comp_def] at hlim
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hN.eventually_ge_atTop 0] with x hx
    positivity
  · filter_upwards [hN.eventually_gt_atTop 0, hQ, hD] with x hx hQx hDx
    rw [sqrt_eq_rpow]
    calc
      _ ≤ 2 * N x ^ (1 / 8 : ℝ) * N x ^ (1 / 8 : ℝ) * N x ^ (1 / 2 : ℝ) / N x := by
        apply div_le_div_of_nonneg_right _ hx.le
        gcongr
      _ = 2 * N x ^ (-(1 / 4 : ℝ)) := by
        calc
          _ = 2 * (N x ^ ((1 / 8 : ℝ) + (1 / 8 : ℝ) + (1 / 2 : ℝ)) / N x ^ (1 : ℝ)) := by
            rw [rpow_add hx, rpow_add hx, rpow_one]
            ring
          _ = 2 * N x ^ ((1 / 8 : ℝ) + (1 / 8 : ℝ) + (1 / 2 : ℝ) - 1) := by rw [← rpow_sub hx]
          _ = _ := by congr 2; norm_num

end LambertDigits.Foundations.Analytic
