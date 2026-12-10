import LambertDigits.Digits.Laws.Assumptions
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # From dyadic scale averages to logarithmic averages

Corollary B.7 (`cor:inc-logfrequency`). The scale average is normalized
by `1 / Y`, so no factor `log 2` occurs in the transfer.
-/

open Finset Filter MeasureTheory
open scoped Topology Interval

namespace LambertDigits.Digits.Laws

noncomputable section

/-- A real prefix with first arithmetic index 1. -/
def scalePrefix (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, a n

/-- The integrand in the Abel identity. -/
def scalePrimitive (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  scalePrefix a x / x ^ 2

/-- The real scale average for the componentwise complex consequence. -/
def realScaleMean (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  (∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, a n) / x

theorem measurable_scalePrefix (a : ℕ → ℝ) : Measurable (scalePrefix a) := by
  exact (measurable_from_nat (f := fun N => ∑ n ∈ Icc 1 N, a n)).comp
    Nat.measurable_floor

theorem measurable_scalePrimitive (a : ℕ → ℝ) : Measurable (scalePrimitive a) :=
  (measurable_scalePrefix a).div (measurable_id.pow_const 2)

theorem scalePrefix_bound (a : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n, |a n| ≤ C) {x : ℝ} (hx : 0 ≤ x) :
    |scalePrefix a x| ≤ C * x := by
  calc
    |scalePrefix a x| ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, |a n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Icc 1 ⌊x⌋₊, C := sum_le_sum fun n _ => ha n
    _ = C * (⌊x⌋₊ : ℝ) := by simp [mul_comm]
    _ ≤ C * x := mul_le_mul_of_nonneg_left (Nat.floor_le hx) hC

theorem realScaleMean_eq_prefix (a : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    realScaleMean a x = (scalePrefix a (2 * x) - scalePrefix a x) / x := by
  have hf : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_mono (by linarith)
  have hsum := Finset.sum_Ioc_consecutive a (Nat.zero_le ⌊x⌋₊) hf
  have hIoc (n : ℕ) : Ioc 0 n = Icc 1 n := by
    ext k
    simp only [mem_Ioc, mem_Icc]
    omega
  rw [hIoc, hIoc] at hsum
  unfold realScaleMean scalePrefix
  congr 1
  linarith

theorem realScaleMean_bound (a : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n, |a n| ≤ C) {x : ℝ} (hx : 0 < x) :
    |realScaleMean a x| ≤ 2 * C := by
  rw [realScaleMean, abs_div, abs_of_pos hx]
  apply (div_le_iff₀ hx).2
  calc
    |∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, a n|
        ≤ ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, |a n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, C := sum_le_sum fun n _ => ha n
    _ ≤ C * (⌊2 * x⌋₊ : ℝ) := by
      simp only [sum_const, nsmul_eq_mul, Nat.card_Ioc]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le ⌊2 * x⌋₊ ⌊x⌋₊) hC
    _ ≤ C * (2 * x) := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hC
    _ = 2 * C * x := by ring

theorem scalePrimitive_integrable (a : ℕ → ℝ) {u v : ℝ} (hu : 0 < u)
    (huv : u ≤ v) : IntervalIntegrable (scalePrimitive a) volume u v := by
  have hg : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.Icc u v) := by
    apply ContinuousOn.inv₀ (continuousOn_id.pow 2)
    intro x hx
    exact pow_ne_zero _ (ne_of_gt (hu.trans_le hx.1))
  have hi := integrableOn_mul_sum_Icc a hu.le (m := 1) hg.integrableOn_Icc
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le huv]
  change IntegrableOn (fun x : ℝ => (∑ n ∈ Icc 1 ⌊x⌋₊, a n) / x ^ 2) (Set.Icc u v)
  simpa only [div_eq_mul_inv, mul_comm] using hi

/-- Abel summation with index 0 explicitly set to zero. -/
theorem logarithmic_sum_eq_prefix_add_integral (a : ℕ → ℝ) {X : ℝ} (hX : 1 ≤ X) :
    (∑ n ∈ Icc 1 ⌊X⌋₊, a n / (n : ℝ)) =
      scalePrefix a X / X + ∫ x in (1 : ℝ)..X, scalePrimitive a x := by
  let c : ℕ → ℝ := fun n => if n = 0 then 0 else a n
  have hc : c 0 = 0 := by simp [c]
  have hsum (x : ℝ) : (∑ n ∈ Icc 0 ⌊x⌋₊, c n) = scalePrefix a x := by
    rw [Icc_eq_cons_Ioc (Nat.zero_le _), sum_cons]
    simp only [hc, zero_add]
    have hI : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by
      ext n
      simp only [mem_Ioc, mem_Icc]
      omega
    rw [hI]
    apply sum_congr rfl
    intro n hn
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    simp [c, hn0]
  have hdiff : ∀ t ∈ Set.Icc (1 : ℝ) X,
      DifferentiableAt ℝ (fun t : ℝ => t⁻¹) t := by
    intro t ht
    exact (hasDerivAt_inv (by linarith [ht.1] : t ≠ 0)).differentiableAt
  have hint : IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc 1 X) := by
    rw [deriv_inv']
    apply ContinuousOn.integrableOn_Icc
    apply ContinuousOn.neg
    apply ContinuousOn.inv₀ (continuousOn_id.pow 2)
    intro t ht
    exact pow_ne_zero _ (by linarith [ht.1] : t ≠ 0)
  have h := sum_mul_eq_sub_integral_mul₀ c hc X hdiff hint
  have hlhs : (∑ n ∈ Icc 0 ⌊X⌋₊, (n : ℝ)⁻¹ * c n) =
      ∑ n ∈ Icc 1 ⌊X⌋₊, a n / (n : ℝ) := by
    rw [Icc_eq_cons_Ioc (Nat.zero_le _), sum_cons]
    simp only [Nat.cast_zero, inv_zero, zero_mul, zero_add]
    have hI : Ioc 0 ⌊X⌋₊ = Icc 1 ⌊X⌋₊ := by
      ext n
      simp only [mem_Ioc, mem_Icc]
      omega
    rw [hI]
    apply sum_congr rfl
    intro n hn
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    simp [c, hn0, div_eq_mul_inv, mul_comm]
  rw [hlhs, hsum] at h
  simp only [deriv_inv, hsum, neg_mul] at h
  rw [integral_neg, ← intervalIntegral.integral_of_le hX] at h
  simpa only [scalePrimitive, div_eq_mul_inv, mul_comm, sub_neg_eq_add] using h

theorem measurable_realScaleMean (a : ℕ → ℝ) : Measurable (realScaleMean a) := by
  have hnum : Measurable (fun x : ℝ => ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, a n) :=
    (measurable_of_countable (fun p : ℕ × ℕ => ∑ n ∈ Ioc p.1 p.2, a n)).comp
      (Nat.measurable_floor.prodMk ((measurable_const.mul measurable_id).nat_floor))
  exact hnum.div measurable_id

theorem realScaleMean_div_eq (a : ℕ → ℝ) {x : ℝ} (hx : 0 < x) :
    realScaleMean a x / x = 4 * scalePrimitive a (2 * x) - scalePrimitive a x := by
  rw [realScaleMean_eq_prefix a hx.le]
  unfold scalePrimitive
  field_simp [hx.ne']
  ring

/-- Exact integral identity underlying the bounded-error transfer. -/
theorem scaleIntegral_eq (a : ℕ → ℝ) {X : ℝ} (hX : 1 ≤ X) :
    (∫ x in (1 : ℝ)..X, realScaleMean a x / x) =
      (∫ x in (1 : ℝ)..X, scalePrimitive a x) +
        2 * (∫ x in X..(2 * X), scalePrimitive a x) -
        2 * (∫ x in (1 : ℝ)..2, scalePrimitive a x) := by
  have hX0 : 0 < X := by linarith
  have hA := scalePrimitive_integrable a (by norm_num : (0 : ℝ) < 1) hX
  have hB := scalePrimitive_integrable a hX0 (by linarith : X ≤ 2 * X)
  have hD := scalePrimitive_integrable a (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) ≤ 2)
  have hJ := scalePrimitive_integrable a (by norm_num : (0 : ℝ) < 2)
    (by linarith : (2 : ℝ) ≤ 2 * X)
  have hcomp : IntervalIntegrable (fun x => scalePrimitive a (2 * x)) volume 1 X := by
    convert hJ.comp_mul_left (c := 2) using 1 <;> norm_num
  have heq : (∫ x in (1 : ℝ)..X, realScaleMean a x / x) =
      2 * (∫ x in (2 : ℝ)..(2 * X), scalePrimitive a x) -
        ∫ x in (1 : ℝ)..X, scalePrimitive a x := by
    calc
      _ = ∫ x in (1 : ℝ)..X,
          4 * scalePrimitive a (2 * x) - scalePrimitive a x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le hX] at hx
        exact realScaleMean_div_eq a (by linarith [hx.1])
      _ = 4 * (∫ x in (1 : ℝ)..X, scalePrimitive a (2 * x)) -
          ∫ x in (1 : ℝ)..X, scalePrimitive a x := by
        rw [intervalIntegral.integral_sub (hcomp.const_mul 4) hA,
          intervalIntegral.integral_const_mul]
      _ = _ := by
        rw [intervalIntegral.integral_comp_mul_left _ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
        ring
  have hAB := intervalIntegral.integral_add_adjacent_intervals hA hB
  have hDJ := intervalIntegral.integral_add_adjacent_intervals hD hJ
  rw [heq]
  linarith

theorem scalePrimitive_dyadic_integral_bound (a : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n, |a n| ≤ C) {u : ℝ} (hu : 0 < u) :
    |∫ x in u..(2 * u), scalePrimitive a x| ≤ C := by
  have hb : ∀ x ∈ Set.uIoc u (2 * u), ‖scalePrimitive a x‖ ≤ C / u := by
    intro x hx
    rw [Set.uIoc_of_le (by linarith : u ≤ 2 * u)] at hx
    have hx0 : 0 < x := lt_trans hu hx.1
    rw [Real.norm_eq_abs, scalePrimitive, abs_div, abs_of_nonneg (sq_nonneg x)]
    calc
      |scalePrefix a x| / x ^ 2 ≤ (C * x) / x ^ 2 :=
        div_le_div_of_nonneg_right (scalePrefix_bound a hC ha hx0.le) (sq_nonneg x)
      _ = C / x := by field_simp [hx0.ne']
      _ ≤ C / u := div_le_div_of_nonneg_left hC hu hx.1.le
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, show 2 * u - u = u by ring, abs_of_pos hu] at h
  simpa only [div_mul_cancel₀ _ hu.ne'] using h

/-- Corollary: a uniform integral kernel error with explicit constant 5.
In particular, the logarithmic sum has exactly prefactor 1.
-/
theorem scaleIntegral_logSum_error (a : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n, |a n| ≤ C) {X : ℝ} (hX : 1 ≤ X) :
    |(∫ x in (1 : ℝ)..X, realScaleMean a x / x) -
      ∑ n ∈ Icc 1 ⌊X⌋₊, a n / (n : ℝ)| ≤ 5 * C := by
  rw [scaleIntegral_eq a hX, logarithmic_sum_eq_prefix_add_integral a hX]
  have hX0 : 0 < X := by linarith
  have hB := scalePrimitive_dyadic_integral_bound a hC ha hX0
  have hD := scalePrimitive_dyadic_integral_bound a hC ha (by norm_num : (0 : ℝ) < 1)
  have hS : |scalePrefix a X / X| ≤ C := by
    rw [abs_div, abs_of_pos hX0, div_le_iff₀ hX0]
    exact scalePrefix_bound a hC ha hX0.le
  have hbound := abs_sub
    (2 * (∫ x in X..(2 * X), scalePrimitive a x) -
      2 * (∫ x in (1 : ℝ)..2, scalePrimitive a x)) (scalePrefix a X / X)
  have hbound2 := abs_sub
    (2 * (∫ x in X..(2 * X), scalePrimitive a x))
    (2 * (∫ x in (1 : ℝ)..2, scalePrimitive a x))
  simp only [abs_mul, Nat.abs_ofNat, mul_one] at hbound2 hD
  have heq : (∫ x in (1 : ℝ)..X, scalePrimitive a x) +
      2 * (∫ x in X..(2 * X), scalePrimitive a x) -
      2 * (∫ x in (1 : ℝ)..2, scalePrimitive a x) -
      (scalePrefix a X / X + ∫ x in (1 : ℝ)..X, scalePrimitive a x) =
      2 * (∫ x in X..(2 * X), scalePrimitive a x) -
      2 * (∫ x in (1 : ℝ)..2, scalePrimitive a x) - scalePrefix a X / X := by ring
  rw [heq]
  linarith

theorem weighted_interval_integrable {g : ℝ → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, 1 ≤ x → |g x| ≤ C)
    {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (fun x => g x / x) volume u v := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le huv]
  change Integrable (fun x : ℝ => g x / x) (volume.restrict (Set.Icc u v))
  have hi : Integrable (fun _x : ℝ => C) (volume.restrict (Set.Icc u v)) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  refine hi.mono' (hg.div measurable_id).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hx1 : 1 ≤ x := hu.trans hx.1
  have hx0 : 0 < x := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
  exact (hb x hx1).trans (by nlinarith [mul_nonneg hC (sub_nonneg.mpr hx1)])

theorem one_div_interval_integrable {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    IntervalIntegrable (fun x : ℝ => 1 / x) volume u v := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le huv]
  exact continuousOn_const.div continuousOn_id (fun x hx => ne_of_gt (hu.trans_le hx.1))

/-- A bounded measurable scale average retains its limit under logarithmic
integration over a logarithmically full scale set. -/
theorem logIntegral_of_logFull {g : ℝ → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, 1 ≤ x → |g x| ≤ C)
    {𝒴 : Set ℝ} (hY : LogFullScaleSet 𝒴) {b : ℝ}
    (hl : Tendsto g (atTop ⊓ 𝓟 𝒴) (𝓝 b)) :
    Tendsto (fun X : ℝ => (∫ x in (1 : ℝ)..X, g x / x) / Real.log X)
      atTop (𝓝 b) := by
  rcases hY with ⟨hYm, hY2, hYlog⟩
  let K : ℝ := C + |b|
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hdiff (x : ℝ) (hx : 1 ≤ x) : |g x - b| ≤ K := by
    dsimp [K]
    linarith [abs_sub (g x) b, hb x hx]
  have hdiffint {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
      IntervalIntegrable (fun x => (g x - b) / x) volume u v :=
    weighted_interval_integrable (hg.sub_const b) hK hdiff hu huv
  rw [Metric.tendsto_atTop]
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  have hev : ∀ᶠ x in atTop, x ∈ 𝒴 → |g x - b| < ε / 3 := by
    have hh := hl.eventually (Metric.ball_mem_nhds b he)
    rw [eventually_inf_principal] at hh
    simpa only [Metric.mem_ball, Real.dist_eq] using hh
  obtain ⟨A, hA⟩ := eventually_atTop.1 hev
  let T : ℝ := max 2 A
  have hT2 : 2 ≤ T := le_max_left _ _
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hgood (x : ℝ) (hx : T ≤ x) (hxy : x ∈ 𝒴) : |g x - b| ≤ ε / 3 :=
    (hA x ((le_max_right _ _).trans hx) hxy).le
  let D : ℝ := |∫ x in (1 : ℝ)..T, (g x - b) / x|
  have hsmall : Tendsto (fun X : ℝ =>
      D / Real.log X + K *
        ((∫ x in Set.Icc 2 X \ 𝒴, (1 / x : ℝ)) / Real.log X))
      atTop (𝓝 0) := by
    have h1 := Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul D
    have h2 := hYlog.const_mul K
    simpa only [mul_zero, zero_add, div_eq_mul_inv, Pi.inv_apply] using h1.add h2
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1
    ((hsmall.eventually_lt_const (by linarith : (0 : ℝ) < ε / 2)).and
      (eventually_ge_atTop T))
  refine ⟨max X₀ 2, ?_⟩
  intro X hX
  obtain ⟨hsm, hTX⟩ := hX₀ X ((le_max_left _ _).trans hX)
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hinv := one_div_interval_integrable hT0 hTX
  have hind : IntervalIntegrable
      (𝒴ᶜ.indicator (fun x : ℝ => 1 / x)) volume T X := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hTX] at hinv ⊢
    exact hinv.indicator hYm.compl
  have hmajor : ∀ᵐ x : ℝ, x ∈ Set.Ioc T X →
      ‖(g x - b) / x‖ ≤ (ε / 3) * (1 / x) +
        K * 𝒴ᶜ.indicator (fun y : ℝ => 1 / y) x := by
    apply Eventually.of_forall
    intro x hx
    have hxT : T ≤ x := hx.1.le
    have hx0 : 0 < x := hT0.trans hx.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hx0]
    by_cases hxy : x ∈ 𝒴
    · simp only [Set.indicator_of_notMem (show x ∉ 𝒴ᶜ from by simpa using hxy), mul_zero, add_zero]
      simpa only [mul_one_div] using div_le_div_of_nonneg_right (hgood x hxT hxy) hx0.le
    · rw [Set.indicator_of_mem (show x ∈ 𝒴ᶜ from hxy)]
      have hh := div_le_div_of_nonneg_right (hdiff x (hT1.trans hxT)) hx0.le
      have hεx : 0 ≤ (ε / 3) * (1 / x) := by positivity
      simpa only [mul_one_div] using hh.trans (le_add_of_nonneg_left hεx)
  have hlbound := intervalIntegral.norm_integral_le_of_norm_le hTX hmajor
    ((hinv.const_mul (ε / 3)).add (hind.const_mul K))
  rw [Real.norm_eq_abs, intervalIntegral.integral_add (hinv.const_mul (ε / 3))
      (hind.const_mul K), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_one_div_of_pos hT0 hX0] at hlbound
  have hbad : (∫ x in T..X, 𝒴ᶜ.indicator (fun y : ℝ => 1 / y) x) ≤
      ∫ x in Set.Icc 2 X \ 𝒴, (1 / x : ℝ) := by
    rw [intervalIntegral.integral_of_le hTX, setIntegral_indicator hYm.compl]
    have hi : IntegrableOn (fun x : ℝ => 1 / x) (Set.Icc 2 X \ 𝒴) := by
      have hj := one_div_interval_integrable (by norm_num : (0 : ℝ) < 2) hX2
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hX2] at hj
      exact hj.mono_set (fun _ hx => hx.1)
    apply setIntegral_mono_set hi
    · filter_upwards [ae_restrict_mem (measurableSet_Icc.diff hYm)] with x hx
      have hx0 : 0 < x := by linarith [hx.1.1]
      positivity
    · apply Eventually.of_forall
      intro x hx
      exact ⟨⟨hT2.trans hx.1.1.le, hx.1.2⟩, hx.2⟩
  have hlogT : Real.log (X / T) ≤ Real.log X := by
    rw [Real.log_div hX0.ne' hT0.ne']
    have hh : 0 ≤ Real.log T := Real.log_nonneg hT1
    linarith
  have hlate : |∫ x in T..X, (g x - b) / x| ≤
      (ε / 3) * Real.log X + K * (∫ x in Set.Icc 2 X \ 𝒴, (1 / x : ℝ)) := by
    exact hlbound.trans (add_le_add
      (mul_le_mul_of_nonneg_left hlogT he.le)
      (mul_le_mul_of_nonneg_left hbad hK))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hdiffint (by norm_num) hT1) (hdiffint hT1 hTX)
  have htotal : |∫ x in (1 : ℝ)..X, (g x - b) / x| ≤
      D + (ε / 3) * Real.log X + K *
        (∫ x in Set.Icc 2 X \ 𝒴, (1 / x : ℝ)) := by
    rw [← hsplit]
    exact (abs_add_le _ _).trans (by dsimp [D]; linarith)
  have hbint := weighted_interval_integrable measurable_const (abs_nonneg b)
    (fun _ _ => le_rfl) (by norm_num : (1 : ℝ) ≤ 1) hX1
  have hgint := weighted_interval_integrable hg hC hb (by norm_num : (1 : ℝ) ≤ 1) hX1
  have hconst : (∫ x in (1 : ℝ)..X, b / x) = b * Real.log X := by
    have heq : (fun x : ℝ => b / x) = (fun x : ℝ => b * (1 / x)) := by
      funext x
      ring
    rw [heq, intervalIntegral.integral_const_mul,
      integral_one_div_of_pos (by norm_num) hX0]
    simp
  have hsub : (∫ x in (1 : ℝ)..X, (g x - b) / x) =
      (∫ x in (1 : ℝ)..X, g x / x) - b * Real.log X := by
    simp_rw [sub_div]
    rw [intervalIntegral.integral_sub hgint hbint, hconst]
  rw [Real.dist_eq]
  have heq : (∫ x in (1 : ℝ)..X, g x / x) / Real.log X - b =
      (∫ x in (1 : ℝ)..X, (g x - b) / x) / Real.log X := by
    rw [hsub]
    field_simp [hlog.ne']
  rw [heq, abs_div, abs_of_pos hlog, div_lt_iff₀ hlog]
  have hsm' : D + K * (∫ x in Set.Icc 2 X \ 𝒴, (1 / x : ℝ)) <
      (ε / 2) * Real.log X := by
    have heq' : D / Real.log X + K *
        ((∫ x in Set.Icc 2 X \ 𝒴, (1 / x : ℝ)) / Real.log X) =
        (D + K * (∫ x in Set.Icc 2 X \ 𝒴, (1 / x : ℝ))) / Real.log X := by ring
    rw [heq', div_lt_iff₀ hlog] at hsm
    exact hsm
  nlinarith [mul_pos hε hlog]

/-- The real version of Corollary.
-/
theorem scale_to_realLogMean (a : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n, |a n| ≤ C) {𝒴 : Set ℝ} (hY : LogFullScaleSet 𝒴) {b : ℝ}
    (hl : Tendsto (realScaleMean a) (atTop ⊓ 𝓟 𝒴) (𝓝 b)) :
    Tendsto (fun X : ℝ =>
      (∑ n ∈ Icc 1 ⌊X⌋₊, a n / (n : ℝ)) / Real.log X) atTop (𝓝 b) := by
  have hi := logIntegral_of_logFull (measurable_realScaleMean a)
    (by positivity : 0 ≤ 2 * C)
    (fun x hx => realScaleMean_bound a hC ha (by linarith : 0 < x)) hY hl
  have he : Tendsto (fun X : ℝ =>
      ((∫ x in (1 : ℝ)..X, realScaleMean a x / x) -
        ∑ n ∈ Icc 1 ⌊X⌋₊, a n / (n : ℝ)) / Real.log X) atTop (𝓝 0) := by
    have hz : Tendsto (fun X : ℝ => (5 * C) / Real.log X) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using
        Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul (5 * C)
    apply squeeze_zero_norm' _ hz
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
    have hp : 0 < Real.log X := Real.log_pos (by linarith)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (scaleIntegral_logSum_error a hC ha (by linarith)) hp.le
  have hout := hi.sub he
  rw [sub_zero] at hout
  refine hout.congr (fun X => ?_)
  ring

/-- Corollary in the complex interface form indexed by real scales.
-/
theorem scale_to_logMeanReal (a : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C) {𝒴 : Set ℝ} (hY : LogFullScaleSet 𝒴) {b : ℂ}
    (hl : Tendsto (scaleMean a) (atTop ⊓ 𝓟 𝒴) (𝓝 b)) :
    Tendsto (logMeanReal a) atTop (𝓝 b) := by
  have hre : Tendsto (realScaleMean (fun n => (a n).re)) (atTop ⊓ 𝓟 𝒴) (𝓝 b.re) := by
    unfold realScaleMean
    have h := Complex.continuous_re.tendsto b |>.comp hl
    simpa [realScaleMean, scaleMean, Function.comp_def] using h
  have him : Tendsto (realScaleMean (fun n => (a n).im)) (atTop ⊓ 𝓟 𝒴) (𝓝 b.im) := by
    unfold realScaleMean
    have h := Complex.continuous_im.tendsto b |>.comp hl
    simpa [realScaleMean, scaleMean, Function.comp_def] using h
  have hre' := scale_to_realLogMean (fun n => (a n).re) hC
    (fun n => (Complex.abs_re_le_norm (a n)).trans (ha n)) hY hre
  have him' := scale_to_realLogMean (fun n => (a n).im) hC
    (fun n => (Complex.abs_im_le_norm (a n)).trans (ha n)) hY him
  have hh := (Complex.continuous_ofReal.tendsto b.re |>.comp hre').add
    ((Complex.continuous_ofReal.tendsto b.im |>.comp him').mul_const Complex.I)
  rw [Complex.re_add_im] at hh
  convert hh using 1
  funext X
  apply Complex.ext <;> simp [logMeanReal]

/-- The unmarked scale assumption discharges the logarithmic assumption. -/
theorem hit_law_minus_scales_imp_log (h : hitLawMinusScales) :
    hitLawMinusLog := by
  rcases h with ⟨𝒴, hY, h⟩
  intro R hR θ
  apply scale_to_logMeanReal (testMinus R θ) (C := 1) (by norm_num) _ hY (h R hR θ)
  intro m
  simp [testMinus, expI, Complex.norm_exp]

/-- The marked scale assumption discharges the same logarithmic
assumption with the density family unchanged. -/
theorem hit_law_tau_scales_imp_log (π : MarkDensity)
    (h : hitLawTauScales π) : hitLawTauLog π := by
  rcases h with ⟨𝒴, hY, h⟩
  intro R hR θ
  apply scale_to_logMeanReal (testTau R θ) (C := 1) (by norm_num) _ hY (h R hR θ)
  intro m
  simp [testTau, expI, Complex.norm_exp]

end
end LambertDigits.Digits.Laws
