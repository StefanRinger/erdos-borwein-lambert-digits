import LambertDigits.Digits.Laws.ScalesLog
import Mathlib.Analysis.Normed.Group.Tannery

/-! # One common full scale set for countably many fixed tests

An extension of Lemma (`lem:inc-logscales`). The window hypothesis
is first transferred to every logarithmic initial interval. Bad sets
are then truncated beyond individually chosen bounds; a summable
geometric majorant permits the common diagonal selection.
-/

open Finset Filter MeasureTheory
open scoped Topology Interval ENNReal

namespace LambertDigits.Digits.Laws

noncomputable section

/-- A bounded function whose geometric difference vanishes must itself
vanish. This prevents restriction to shell endpoints. -/
theorem tendsto_zero_of_geometric_difference (a : ℝ → ℝ) {C c : ℝ}
    (_hC : 0 ≤ C) (hc : 0 < c) (hc1 : c < 1)
    (ha : ∀ᶠ x in atTop, |a x| ≤ C)
    (hd : Tendsto (fun x : ℝ => a x - c * a (c * x)) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  have hfinite (n : ℕ) :
      Tendsto (fun x : ℝ => a x - c ^ n * a (c ^ n * x)) atTop (𝓝 0) := by
    induction n with
    | zero =>
      simpa only [pow_zero, one_mul, sub_self] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0))
    | succ n ih =>
      have hscale : Tendsto (fun x : ℝ => c ^ n * x) atTop atTop :=
        tendsto_id.const_mul_atTop (pow_pos hc n)
      have hh := ih.add ((hd.comp hscale).const_mul (c ^ n))
      have harg (x : ℝ) : c * (c ^ n * x) = c ^ (n + 1) * x := by
        rw [pow_succ]
        ring
      convert hh using 1
      · funext x
        dsimp
        rw [harg, pow_succ]
        ring
      · simp
  have hpow : Tendsto (fun n : ℕ => C * c ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc1).const_mul C
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ : ∃ n : ℕ, C * c ^ n < ε / 2 :=
    ((tendsto_order.1 hpow).2 (ε / 2) (by positivity)).exists
  have hsmall := (Metric.tendsto_nhds.1 (hfinite n)) (ε / 2) (by positivity)
  have hscale : Tendsto (fun x : ℝ => c ^ n * x) atTop atTop :=
    tendsto_id.const_mul_atTop (pow_pos hc n)
  filter_upwards [hsmall, hscale.eventually ha] with x hx hax
  rw [Real.dist_eq, sub_zero]
  have hx' : |a x - c ^ n * a (c ^ n * x)| < ε / 2 := by
    simpa only [Real.dist_eq, sub_zero] using hx
  have htail : |c ^ n * a (c ^ n * x)| ≤ C * c ^ n := by
    rw [abs_mul, abs_of_pos (pow_pos hc n)]
    exact (mul_le_mul_of_nonneg_left hax (pow_nonneg hc.le n)).trans_eq (mul_comm _ _)
  calc
    |a x| = |(a x - c ^ n * a (c ^ n * x)) + c ^ n * a (c ^ n * x)| := by congr 1; ring
    _ ≤ |a x - c ^ n * a (c ^ n * x)| + |c ^ n * a (c ^ n * x)| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hx' (htail.trans_lt hn)
    _ = ε := by ring

/-- Positive logarithmic measure on the scales. -/
def logScaleMeasure : Measure ℝ :=
  volume.withDensity (fun y : ℝ => ENNReal.ofReal (1 / y))

/-- The real logarithmic proportion of a measurable scale set up to X. -/
def logSetDensity (s : Set ℝ) (X : ℝ) : ℝ :=
  (logScaleMeasure (s ∩ Set.Icc 2 X)).toReal / Real.log X

theorem logScaleMeasure_real_eq_integral {s : Set ℝ} (hs : MeasurableSet s)
    (hpos : s ⊆ Set.Ioi 0) :
    (logScaleMeasure s).toReal = ∫ y in s, (1 : ℝ) / y := by
  rw [logScaleMeasure, withDensity_apply _ hs]
  symm
  apply integral_eq_lintegral_of_nonneg_ae
  · filter_upwards [ae_restrict_mem hs] with y hy
    exact one_div_nonneg.mpr (le_of_lt (hpos hy))
  · exact (measurable_const.div measurable_id).aestronglyMeasurable

instance : NullSingletonClass logScaleMeasure := by
  unfold logScaleMeasure
  infer_instance

theorem logScaleMeasure_Icc {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    logScaleMeasure (Set.Icc u v) = ENNReal.ofReal (Real.log v - Real.log u) := by
  have hint : IntegrableOn (fun y : ℝ => 1 / y) (Set.Icc u v) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le huv).1
      (one_div_interval_integrable hu huv)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Icc u v)] (fun y : ℝ => 1 / y) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact one_div_nonneg.mpr (le_of_lt (hu.trans_le hy.1))
  rw [logScaleMeasure, withDensity_apply _ measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv,
    integral_one_div_of_pos hu (hu.trans_le huv),
    Real.log_div (ne_of_gt (hu.trans_le huv)) (ne_of_gt hu)]

theorem logScaleMeasure_Icc_ne_top (X : ℝ) :
    logScaleMeasure (Set.Icc 2 X) ≠ ∞ := by
  by_cases hX : 2 ≤ X
  · rw [logScaleMeasure_Icc (by norm_num) hX]
    exact ENNReal.ofReal_ne_top
  · rw [Set.Icc_eq_empty_of_lt (lt_of_not_ge hX), measure_empty]
    exact ENNReal.zero_ne_top

theorem logScaleMeasure_inter_Icc_ne_top (s : Set ℝ) (X : ℝ) :
    logScaleMeasure (s ∩ Set.Icc 2 X) ≠ ∞ :=
  measure_ne_top_of_subset Set.inter_subset_right (logScaleMeasure_Icc_ne_top X)

theorem logSetDensity_nonneg (s : Set ℝ) {X : ℝ} (hX : 2 ≤ X) :
    0 ≤ logSetDensity s X :=
  div_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by linarith))

theorem logSetDensity_mono {s t : Set ℝ} (hst : s ⊆ t) {X : ℝ} (hX : 2 ≤ X) :
    logSetDensity s X ≤ logSetDensity t X := by
  unfold logSetDensity
  exact div_le_div_of_nonneg_right
    (ENNReal.toReal_mono (logScaleMeasure_inter_Icc_ne_top t X)
      (measure_mono (Set.inter_subset_inter_left _ hst)))
    (Real.log_nonneg (by linarith))

theorem logSetDensity_le_one (s : Set ℝ) {X : ℝ} (hX : 2 ≤ X) :
    logSetDensity s X ≤ 1 := by
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  unfold logSetDensity
  apply (div_le_one hlog).2
  calc
    (logScaleMeasure (s ∩ Set.Icc 2 X)).toReal
      ≤ (logScaleMeasure (Set.Icc 2 X)).toReal :=
        ENNReal.toReal_mono (logScaleMeasure_Icc_ne_top X)
          (measure_mono Set.inter_subset_right)
    _ = Real.log X - Real.log 2 := by
      rw [logScaleMeasure_Icc (by norm_num) hX,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.log_le_log (by norm_num) hX))]
    _ ≤ Real.log X := sub_le_self _ (Real.log_nonneg (by norm_num))

/-- Exact decomposition of a logarithmic prefix at every real endpoint. -/
theorem logScaleMeasure_prefix_add {s : Set ℝ} (hs : MeasurableSet s)
    {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) :
    (logScaleMeasure (s ∩ Set.Icc 2 v)).toReal =
      (logScaleMeasure (s ∩ Set.Icc 2 u)).toReal +
        (logScaleMeasure (s ∩ Set.Ioc u v)).toReal := by
  have hset : s ∩ Set.Icc 2 v =
      (s ∩ Set.Icc 2 u) ∪ (s ∩ Set.Ioc u v) := by
    rw [← Set.inter_union_distrib_left, Set.Icc_union_Ioc_eq_Icc hu huv]
  rw [hset]
  apply measureReal_union
  · apply Set.disjoint_left.mpr
    intro y hy hz
    exact (not_lt_of_ge hy.2.2) hz.2.1
  · exact hs.inter measurableSet_Ioc
  · exact logScaleMeasure_inter_Icc_ne_top s u
  · apply measure_ne_top_of_subset _ (logScaleMeasure_Icc_ne_top v)
    intro y hy
    exact ⟨hu.trans (le_of_lt hy.2.1), hy.2.2⟩

/-- The logarithmic window from Lemma, with the same exponents.
-/
def logWindowDensity (s : Set ℝ) (X : ℝ) : ℝ :=
  (logScaleMeasure (s ∩ Set.Ioc (X ^ (3 / 5 : ℝ)) (X ^ (9 / 10 : ℝ)))).toReal /
    Real.log X

/-- Zero density in the paper windows gives zero density at **all**
real endpoints. -/
theorem logSetDensity_tendsto_of_window {s : Set ℝ} (hs : MeasurableSet s)
    (hwindow : Tendsto (logWindowDensity s) atTop (𝓝 0)) :
    Tendsto (logSetDensity s) atTop (𝓝 0) := by
  let a : ℝ → ℝ := fun t => logSetDensity s (Real.exp t)
  have hbound : ∀ᶠ t in atTop, |a t| ≤ 1 := by
    filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (2 : ℝ))] with t ht
    rw [abs_of_nonneg (logSetDensity_nonneg s ht)]
    exact logSetDensity_le_one s ht
  have hscaled : Tendsto (fun t : ℝ => Real.exp ((10 / 9 : ℝ) * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
  have hw := (hwindow.comp hscaled).const_mul (10 / 9 : ℝ)
  have hdiff : Tendsto (fun t : ℝ => a t - (2 / 3 : ℝ) * a ((2 / 3 : ℝ) * t))
      atTop (𝓝 0) := by
    have hlo : ∀ᶠ t : ℝ in atTop, 2 ≤ Real.exp ((2 / 3 : ℝ) * t) :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))).eventually
        (eventually_ge_atTop (2 : ℝ))
    have heq : (fun t : ℝ => (10 / 9 : ℝ) * logWindowDensity s (Real.exp ((10 / 9 : ℝ) * t)))
        =ᶠ[atTop] (fun t : ℝ => a t - (2 / 3 : ℝ) * a ((2 / 3 : ℝ) * t)) := by
      filter_upwards [hlo, eventually_gt_atTop (0 : ℝ)] with t ht ht0
      have hpowlo : Real.exp ((10 / 9 : ℝ) * t) ^ (3 / 5 : ℝ) =
          Real.exp ((2 / 3 : ℝ) * t) := by
        rw [← Real.exp_mul]
        congr 1
        ring
      have hpowhi : Real.exp ((10 / 9 : ℝ) * t) ^ (9 / 10 : ℝ) = Real.exp t := by
        rw [← Real.exp_mul]
        congr 1
        ring
      have huv : Real.exp ((2 / 3 : ℝ) * t) ≤ Real.exp t :=
        Real.exp_le_exp.mpr (by linarith)
      have hp := logScaleMeasure_prefix_add hs ht huv
      dsimp [a, logWindowDensity, logSetDensity]
      rw [hpowlo, hpowhi, Real.log_exp, Real.log_exp, Real.log_exp]
      rw [hp]
      field_simp
      ring
    have hw' : Tendsto
        (fun t : ℝ => (10 / 9 : ℝ) * logWindowDensity s (Real.exp ((10 / 9 : ℝ) * t)))
        atTop (𝓝 0) := by simpa only [Function.comp_def, mul_zero] using hw
    exact hw'.congr' heq
  have ha := tendsto_zero_of_geometric_difference a (C := 1) (by norm_num)
    (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1) hbound hdiff
  have hcomp := ha.comp Real.tendsto_log_atTop
  apply hcomp.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  simp only [Function.comp_apply, a, Real.exp_log hX]

/-- The nonnegative window hypothesis of the paper, without hiding a
potential infinite integral through `toReal` or a Bochner default value. -/
def LogWindowSmall (F : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    (∫⁻ y in Set.Ioc (X ^ (3 / 5 : ℝ)) (X ^ (9 / 10 : ℝ)),
      ENNReal.ofReal (F y) ∂logScaleMeasure) ≤ ENNReal.ofReal (ε * Real.log X)

/-- Logarithmic measure really writes the paper integral as F(y)/y. -/
theorem setLIntegral_logScaleMeasure {F : ℝ → ℝ} (hF : Measurable F)
    (hF0 : ∀ y, 0 ≤ F y) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫⁻ y in s, ENNReal.ofReal (F y) ∂logScaleMeasure) =
      ∫⁻ y in s, ENNReal.ofReal (F y / y) := by
  have hw : Measurable (fun y : ℝ => ENNReal.ofReal (1 / y)) :=
    ((measurable_const : Measurable (fun _ : ℝ => (1 : ℝ))).div measurable_id).ennreal_ofReal
  rw [logScaleMeasure, setLIntegral_withDensity_eq_setLIntegral_mul volume
    hw hF.ennreal_ofReal hs]
  apply lintegral_congr
  intro y
  simp only [Pi.mul_apply]
  rw [mul_comm, ← ENNReal.ofReal_mul (hF0 y)]
  congr 1
  ring

/-- Markov in the paper window for a fixed positive error level. -/
theorem logWindowDensity_bad_tendsto {F : ℝ → ℝ} (hF : Measurable F)
    (hF0 : ∀ y, 0 ≤ F y) (hsmall : LogWindowSmall F)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (logWindowDensity {y | δ ≤ F y}) atTop (𝓝 0) := by
  have hbad : MeasurableSet {y | δ ≤ F y} := measurableSet_le measurable_const hF
  have hset : {y | ENNReal.ofReal δ ≤ ENNReal.ofReal (F y)} = {y | δ ≤ F y} := by
    ext y
    exact ENNReal.ofReal_le_ofReal_iff (hF0 y)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hsmall (ε * δ / 2) (by positivity),
    eventually_ge_atTop (2 : ℝ)] with X hXsmall hX
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hmarkov := mul_meas_ge_le_lintegral
    (μ := logScaleMeasure.restrict (Set.Ioc (X ^ (3 / 5 : ℝ)) (X ^ (9 / 10 : ℝ))))
    hF.ennreal_ofReal (ENNReal.ofReal δ)
  rw [hset, Measure.restrict_apply hbad] at hmarkov
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmarkov.trans hXsmall)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ ε * δ / 2 * Real.log X)] at hr
  have hbound :
      (logScaleMeasure ({y | δ ≤ F y} ∩
        Set.Ioc (X ^ (3 / 5 : ℝ)) (X ^ (9 / 10 : ℝ)))).toReal ≤
        (ε / 2) * Real.log X := by
    apply le_of_mul_le_mul_left (a := δ) _ hδ
    calc
      _ ≤ ε * δ / 2 * Real.log X := hr
      _ = _ := by ring
  rw [Real.dist_eq, sub_zero, logWindowDensity, abs_of_nonneg
    (div_nonneg ENNReal.toReal_nonneg hlog.le :
      0 ≤ logWindowDensity {y | δ ≤ F y} X)]
  exact ((div_le_iff₀ hlog).2 hbound).trans_lt (by linarith)

/-- Each individual fixed bad test set has global logarithmic density zero. -/
theorem logSetDensity_bad_tendsto {F : ℝ → ℝ} (hF : Measurable F)
    (hF0 : ∀ y, 0 ≤ F y) (hsmall : LogWindowSmall F)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (logSetDensity {y | δ ≤ F y}) atTop (𝓝 0) :=
  logSetDensity_tendsto_of_window (measurableSet_le measurable_const hF)
    (logWindowDensity_bad_tendsto hF hF0 hsmall hδ)

/-- Subadditivity of real normalized densities under a summable majorant. -/
theorem logSetDensity_iUnion_le (s : ℕ → Set ℝ) {X : ℝ} (hX : 2 ≤ X)
    (hs : Summable (fun r : ℕ => logSetDensity (s r) X)) :
    logSetDensity (⋃ r, s r) X ≤ ∑' r : ℕ, logSetDensity (s r) X := by
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hsum : Summable (fun r : ℕ => (logScaleMeasure (s r ∩ Set.Icc 2 X)).toReal) := by
    apply (hs.mul_right (Real.log X)).congr
    intro r
    exact div_mul_cancel₀ _ (ne_of_gt hlog)
  have hsumEq : (∑' r : ℕ, logScaleMeasure (s r ∩ Set.Icc 2 X)) =
      ENNReal.ofReal (∑' r : ℕ, (logScaleMeasure (s r ∩ Set.Icc 2 X)).toReal) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hsum]
    apply tsum_congr
    intro r
    exact (ENNReal.ofReal_toReal (logScaleMeasure_inter_Icc_ne_top (s r) X)).symm
  have hsumFin : (∑' r : ℕ, logScaleMeasure (s r ∩ Set.Icc 2 X)) ≠ ∞ := by
    rw [hsumEq]
    exact ENNReal.ofReal_ne_top
  have hle := ENNReal.toReal_mono hsumFin
    (measure_iUnion_le (μ := logScaleMeasure) (fun r : ℕ => s r ∩ Set.Icc 2 X))
  rw [ENNReal.tsum_toReal_eq (fun r => logScaleMeasure_inter_Icc_ne_top (s r) X)] at hle
  unfold logSetDensity
  rw [Set.iUnion_inter, tsum_div_const]
  exact div_le_div_of_nonneg_right hle hlog.le

/-- Diagonal selection: countably many zero density sets can each be
avoided beyond their own bound on one common full set. -/
theorem exists_logFull_avoiding (B : ℕ → Set ℝ)
    (hB : ∀ r, MeasurableSet (B r))
    (hlim : ∀ r, Tendsto (logSetDensity (B r)) atTop (𝓝 0)) :
    ∃ 𝒴 : Set ℝ, LogFullScaleSet 𝒴 ∧
      ∀ r, ∀ᶠ Y in atTop ⊓ 𝓟 𝒴, Y ∉ B r := by
  have hcut (r : ℕ) : ∃ S : ℝ, 2 ≤ S ∧
      ∀ X : ℝ, S ≤ X → logSetDensity (B r) X ≤ 1 / (2 : ℝ) ^ (r + 1) := by
    have he : ∀ᶠ X : ℝ in atTop,
        logSetDensity (B r) X < 1 / (2 : ℝ) ^ (r + 1) :=
      (tendsto_order.1 (hlim r)).2 _ (by positivity)
    obtain ⟨T, hT⟩ := eventually_atTop.1 he
    refine ⟨max 2 T, le_max_left _ _, ?_⟩
    intro X hX
    exact (hT X ((le_max_right _ _).trans hX)).le
  choose S hS hcut using hcut
  let C : ℕ → Set ℝ := fun r => B r ∩ Set.Ici (S r)
  have hCm (r : ℕ) : MeasurableSet (C r) := (hB r).inter measurableSet_Ici
  have hCbound {X : ℝ} (hX : 2 ≤ X) (r : ℕ) :
      logSetDensity (C r) X ≤ 1 / (2 : ℝ) ^ (r + 1) := by
    by_cases hr : S r ≤ X
    · exact (logSetDensity_mono Set.inter_subset_left hX).trans (hcut r X hr)
    · have hempty : C r ∩ Set.Icc 2 X = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact hr (hy.1.2.trans hy.2.2)
      simp only [logSetDensity, hempty, measure_empty, ENNReal.toReal_zero, zero_div]
      positivity
  have hClim (r : ℕ) : Tendsto (logSetDensity (C r)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (hlim r)
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
    rw [Real.norm_eq_abs, abs_of_nonneg (logSetDensity_nonneg (C r) hX)]
    exact logSetDensity_mono Set.inter_subset_left hX
  have hgeom : Summable (fun r : ℕ => 1 / (2 : ℝ) ^ (r + 1)) := by
    convert summable_geometric_two' (1 : ℝ) using 1
    funext r
    rw [pow_succ, div_div]
    congr 1
    ring
  have hseries : Tendsto (fun X : ℝ => ∑' r : ℕ, logSetDensity (C r) X) atTop (𝓝 0) := by
    simpa only [tsum_zero] using
      tendsto_tsum_of_dominated_convergence hgeom hClim (by
        filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX r
        rw [Real.norm_eq_abs, abs_of_nonneg (logSetDensity_nonneg (C r) hX)]
        exact hCbound hX r)
  have hUnion : Tendsto (logSetDensity (⋃ r, C r)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hseries
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
    rw [Real.norm_eq_abs, abs_of_nonneg (logSetDensity_nonneg (⋃ r, C r) hX)]
    apply logSetDensity_iUnion_le C hX
    exact Summable.of_nonneg_of_le (fun r => logSetDensity_nonneg (C r) hX)
      (hCbound hX) hgeom
  let 𝒴 : Set ℝ := Set.Ici 2 \ ⋃ r, C r
  have hYm : MeasurableSet 𝒴 := measurableSet_Ici.diff (MeasurableSet.iUnion hCm)
  refine ⟨𝒴, ⟨hYm, Set.sdiff_subset, ?_⟩, ?_⟩
  · have hset (X : ℝ) : Set.Icc 2 X \ 𝒴 = (⋃ r, C r) ∩ Set.Icc 2 X := by
      ext y
      simp only [𝒴, Set.mem_sdiff, Set.mem_Icc, Set.mem_Ici, Set.mem_inter_iff]
      tauto
    convert hUnion using 1
    funext X
    rw [hset]
    rw [← logScaleMeasure_real_eq_integral
      ((MeasurableSet.iUnion hCm).inter measurableSet_Icc) (by
        intro y hy
        exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hy.2.1)]
    rfl
  · intro r
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop (S r)] with Y hY hgood hbad
    exact hgood.2 (Set.mem_iUnion.2 ⟨r, ⟨hbad, hY⟩⟩)

/-- Lemma: one measurable logarithmically full scale set for a
previously fixed countable family of nonnegative tests.
-/
theorem exists_common_logFull_scaleSet (F : ℕ → ℝ → ℝ)
    (hFm : ∀ R, 1 ≤ R → Measurable (F R))
    (hF0 : ∀ R, 1 ≤ R → ∀ Y, 0 ≤ F R Y)
    (hsmall : ∀ R, 1 ≤ R → LogWindowSmall (F R)) :
    ∃ 𝒴 : Set ℝ, LogFullScaleSet 𝒴 ∧
      ∀ R, 1 ≤ R → Tendsto (F R) (atTop ⊓ 𝓟 𝒴) (𝓝 0) := by
  let B : ℕ → Set ℝ := fun n =>
    {Y | 1 / (2 : ℝ) ^ n.unpair.2 ≤ F (n.unpair.1 + 1) Y}
  have hBm (n : ℕ) : MeasurableSet (B n) :=
    measurableSet_le measurable_const (hFm (n.unpair.1 + 1) (by omega))
  have hBlim (n : ℕ) : Tendsto (logSetDensity (B n)) atTop (𝓝 0) :=
    logSetDensity_bad_tendsto (hFm (n.unpair.1 + 1) (by omega))
      (hF0 (n.unpair.1 + 1) (by omega)) (hsmall (n.unpair.1 + 1) (by omega))
      (by positivity)
  obtain ⟨𝒴, hYfull, hYavoid⟩ := exists_logFull_avoiding B hBm hBlim
  refine ⟨𝒴, hYfull, ?_⟩
  intro R hR
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hgeo : Tendsto (fun m : ℕ => 1 / (2 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 1 / (2 : ℝ) ^ m < ε :=
    ((tendsto_order.1 hgeo).2 ε hε).exists
  have havoid := hYavoid (Nat.pair (R - 1) m)
  filter_upwards [havoid] with Y hY
  have hbound : F R Y < 1 / (2 : ℝ) ^ m := by
    have hR' : R - 1 + 1 = R := by omega
    simpa only [B, Set.mem_ofPred_eq, Nat.unpair_pair, hR', not_le] using hY
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hF0 R hR Y)]
  exact hbound.trans hm

end
end LambertDigits.Digits.Laws
