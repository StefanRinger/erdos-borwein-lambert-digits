import LambertDigits.Probability.DilationFinite
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Lemma: removing dilation averaging

The filter describes arbitrary prescribed scale sets. Absolute errors
are taken before averaging. The one-sided form assumes lower bounds
for every fixed upper dilation fraction.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open scoped BigOperators Classical Topology
open Filter Finset
namespace LambertDigits.Probability

variable {T E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {l : Filter T}

/-- The absolute form of Lemma, even without D→∞: the exact
cardinality bounds of the finite proof need only D>0.
-/
theorem dilation_absolute_limit (a : ℕ → E) (ha : ∀ m, ‖a m‖ ≤ 1)
    (Y : T → ℝ) (D : T → ℕ) (b : E)
    (hY : Tendsto Y l atTop) (hD : ∀ᶠ t in l, 0 < D t)
    (hmittel : Tendsto (fun t => dilationError a (D t) (Y t) b) l (𝓝 0)) :
    Tendsto (fun t => scalesMean a (Y t)) l (𝓝 b) := by
  have hkehr : Tendsto (fun t => 2 / Y t) l (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp hY)
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  let eta : ℝ := min (1 / 8) (eps / 40)
  have heta0 : 0 < eta := lt_min (by norm_num) (by positivity)
  have heta : eta ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hetaeps : 10 * eta < eps := by
    have h := min_le_right (1 / 8 : ℝ) (eps / 40)
    change eta ≤ eps / 40 at h
    linarith
  have hfehler : Tendsto (fun t => dilationError a (D t) (Y t) b / eta) l (𝓝 0) := by
    simpa using hmittel.div_const eta
  have hoben : Tendsto
      (fun t => 10 * eta + 2 / Y t + dilationError a (D t) (Y t) b / eta)
      l (𝓝 (10 * eta)) := by
    simpa using ((tendsto_const_nhds (x := 10 * eta)).add hkehr).add hfehler
  filter_upwards [hY.eventually (eventually_ge_atTop (1 : ℝ)), hD,
    hoben.eventually (eventually_lt_nhds hetaeps)] with t hYt hDt ht
  rw [dist_eq_norm]
  exact (dilation_abs_finite a ha hYt hDt heta0 heta b).trans_lt ht

/-- The real one-sided form of Lemma. A lower bound is assumed
for every nearby subfamily fixed in advance.
-/
theorem dilation_one_sided_limit [NeBot l]
    (a : ℕ → ℝ) (ha : ∀ m, ‖a m‖ ≤ 1)
    (Y : T → ℝ) (D : T → ℕ) (b : ℝ)
    (hY : Tendsto Y l atTop) (hD : ∀ᶠ t in l, 0 < D t)
    (hmittel : ∀ eta : ℝ, 0 < eta → eta < 1 / 4 →
      b ≤ liminf (fun t => dilationMean a (D t) (Y t) eta) l) :
    b ≤ liminf (fun t => scalesMean a (Y t)) l := by
  have hY1 : ∀ᶠ t in l, 1 ≤ Y t := hY.eventually (eventually_ge_atTop 1)
  have hbounded : ∀ᶠ t in l, |scalesMean a (Y t)| ≤ 2 :=
    hY1.mono (fun t ht => scales_mean_norm_le_two a ha ht)
  have hupper : IsBoundedUnder (· ≤ ·) l (fun t => scalesMean a (Y t)) :=
    ⟨2, hbounded.mono (fun _ ht => (abs_le.mp ht).2)⟩
  have hlower : IsBoundedUnder (· ≥ ·) l (fun t => scalesMean a (Y t)) :=
    ⟨-2, hbounded.mono (fun _ ht => (abs_le.mp ht).1)⟩
  apply (le_liminf_iff hupper.isCoboundedUnder_flip hlower).mpr
  intro y hy
  let eta : ℝ := min (1 / 8) ((b - y) / 40)
  have heta0 : 0 < eta := lt_min (by norm_num) (by positivity)
  have heta4 : eta < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have heta2 : eta ≤ 1 / 2 := by linarith
  have hetaerr : 10 * eta ≤ (b - y) / 4 := by
    have h := min_le_right (1 / 8 : ℝ) ((b - y) / 40)
    change eta ≤ (b - y) / 40 at h
    linarith
  have hmbound : IsBoundedUnder (· ≥ ·) l
      (fun t => dilationMean a (D t) (Y t) eta) := by
    refine ⟨-2, ?_⟩
    change ∀ᶠ t in l, -2 ≤ dilationMean a (D t) (Y t) eta
    filter_upwards [hY1, hD] with t hYt hDt
    exact (abs_le.mp (dilation_mean_abs_le_two a ha hYt hDt heta0 (by linarith))).1
  have hm : ∀ᶠ t in l, y + (b - y) / 2 < dilationMean a (D t) (Y t) eta :=
    eventually_lt_of_lt_liminf
      ((show y + (b - y) / 2 < b by linarith).trans_le (hmittel eta heta0 heta4)) hmbound
  have hkehr : Tendsto (fun t => 2 / Y t) l (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp hY)
  have hk : ∀ᶠ t in l, 2 / Y t < (b - y) / 4 :=
    hkehr.eventually (eventually_lt_nhds (by linarith))
  filter_upwards [hY1, hD, hm, hk] with t hYt hDt hmt hkt
  have h := dilation_one_sided_finite a ha hYt hDt heta0 heta2
  linarith

#print axioms dilation_absolute_limit
#print axioms dilation_one_sided_limit

end LambertDigits.Probability
