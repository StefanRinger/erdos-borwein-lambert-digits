import LambertDigits.Digits.Foundation.Vendored.Prime.MertensSecond
import LambertDigits.Arithmetic.Model.Parameter
import LambertDigits.Arithmetic.Model.ModelData
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Paper: `prime:mertens`; applied in `eq:arith-coupling`.

The prime-sum theorem establishes existence of the Mertens-II constant
at natural endpoints. The real limit and difference forms are obtained
here. No additional Mertens axiom or new analytic assumption is
introduced. The quantitative O(1/log x) version and the
identification of an Euler product constant are not asserted here.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators

namespace LambertDigits.Arithmetic.Model

/-- The real prime reciprocal sum with the exact condition p≤x. -/
def primeReciprocal (x : ℝ) : ℝ :=
  PrimeGapNormality.Prime.mertensPrimeReciprocalSum ⌊x⌋₊

/-- The prime window (a,b], open on the left and closed on the right. -/
def primeWindow (a b : ℝ) : ℝ :=
  ∑ p ∈ (⌊b⌋₊).primesLE.filter (fun p : ℕ => a < (p : ℝ)), (p : ℝ)⁻¹

private theorem tendsto_log_natFloor_sub_log :
    Tendsto (fun x : ℝ => Real.log (⌊x⌋₊ : ℝ) - Real.log x)
      atTop (𝓝 0) := by
  have h := (tendsto_nat_floor_div_atTop :
    Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1)).log one_ne_zero
  simp only [Real.log_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hf : (⌊x⌋₊ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.floor_pos.mpr hx.le))
  exact Real.log_div hf (ne_of_gt (lt_trans zero_lt_one hx))

/-- Rounding a real endpoint does not change log log asymptotically. -/
theorem tendsto_log_log_natFloor_sub_log_log :
    Tendsto (fun x : ℝ => Real.log (Real.log (⌊x⌋₊ : ℝ)) -
      Real.log (Real.log x)) atTop (𝓝 0) := by
  have hf : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  have hd := tendsto_log_natFloor_sub_log.div_atTop Real.tendsto_log_atTop
  have hr : Tendsto (fun x : ℝ => Real.log (⌊x⌋₊ : ℝ) / Real.log x)
      atTop (𝓝 1) := by
    have h : Tendsto (fun x : ℝ => 1 +
        (Real.log (⌊x⌋₊ : ℝ) - Real.log x) / Real.log x)
        atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hd
    simp only [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hn := ne_of_gt (Real.log_pos hx)
    field_simp [hn]
    <;> ring
  have h := hr.log one_ne_zero
  simp only [Real.log_one] at h
  apply h.congr'
  filter_upwards [hf.eventually_gt_atTop 1, eventually_gt_atTop (1 : ℝ)] with x hfx hx
  exact Real.log_div (ne_of_gt (Real.log_pos hfx)) (ne_of_gt (Real.log_pos hx))

/-- (the corresponding statement), the real Mertens-II limit form actually needed.
-/
theorem exists_tendsto_primeReciprocal_sub_log_log :
    ∃ B : ℝ, Tendsto (fun x : ℝ =>
      primeReciprocal x - Real.log (Real.log x)) atTop (𝓝 B) := by
  obtain ⟨B, hB⟩ :=
    PrimeGapNormality.Prime.exists_tendsto_mertensPrimeReciprocalSum_sub_log_log
  refine ⟨B, ?_⟩
  have h := (hB.comp tendsto_nat_floor_atTop).add
    tendsto_log_log_natFloor_sub_log_log
  simp only [add_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun x => by dsimp [primeReciprocal]; ring

/-- Mertens with an explicit epsilon threshold quantifier for all real endpoints. -/
theorem mertens_threshold :
    ∃ B : ℝ, ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 2 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        |primeReciprocal x - Real.log (Real.log x) - B| ≤ ε := by
  obtain ⟨B, hB⟩ := exists_tendsto_primeReciprocal_sub_log_log
  refine ⟨B, fun ε hε => ?_⟩
  obtain ⟨X₀, hX₀⟩ := Metric.tendsto_atTop.mp hB ε hε
  refine ⟨max 2 X₀, le_max_left _ _, fun x hx => ?_⟩
  exact le_of_lt (by simpa only [Real.dist_eq] using hX₀ x ((le_max_right _ _).trans hx))

/-- The actual prime window sum is the difference of the two sums. -/
theorem primeWindow_eq_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    primeWindow a b = primeReciprocal b - primeReciprocal a := by
  have hsub : (⌊a⌋₊).primesLE ⊆ (⌊b⌋₊).primesLE :=
    Nat.primesLE_mono (Nat.floor_mono hab)
  have heq : (⌊b⌋₊).primesLE.filter (fun p : ℕ => a < (p : ℝ)) =
      (⌊b⌋₊).primesLE \ (⌊a⌋₊).primesLE := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hpb, hp⟩, hap⟩
      refine ⟨⟨hpb, hp⟩, ?_⟩
      rintro ⟨hpa, _⟩
      exact (not_le_of_gt hap) ((Nat.le_floor_iff ha).mp hpa)
    · rintro ⟨⟨hpb, hp⟩, hpa⟩
      refine ⟨⟨hpb, hp⟩, lt_of_not_ge ?_⟩
      intro hap
      exact hpa ⟨(Nat.le_floor_iff ha).mpr hap, hp⟩
  simp only [primeWindow, heq, primeReciprocal,
    PrimeGapNormality.Prime.mertensPrimeReciprocalSum]
  exact Finset.sum_sdiff_eq_sub hsub

/-- The Mertens constant cancels when both endpoints tend to infinity. -/
theorem mertens_difference_tendsto {α : Type*} {l : Filter α}
    (a b : α → ℝ) (ha : Tendsto a l atTop) (hb : Tendsto b l atTop) :
    Tendsto (fun t => primeReciprocal (b t) - primeReciprocal (a t) -
      (Real.log (Real.log (b t)) - Real.log (Real.log (a t)))) l (𝓝 0) := by
  obtain ⟨B, hB⟩ := exists_tendsto_primeReciprocal_sub_log_log
  have h := (hB.comp hb).sub (hB.comp ha)
  simp only [sub_self] at h
  apply h.congr'
  exact Eventually.of_forall fun t => by
    simp only [Function.comp_apply]
    ring

/-- Real prime windows with a prescribed eventual ordering of their endpoints. -/
theorem mertens_window_tendsto {α : Type*} {l : Filter α}
    (a b : α → ℝ) (ha : Tendsto a l atTop) (hb : Tendsto b l atTop)
    (hab : ∀ᶠ t in l, a t ≤ b t) :
    Tendsto (fun t => primeWindow (a t) (b t) -
      (Real.log (Real.log (b t)) - Real.log (Real.log (a t)))) l (𝓝 0) := by
  apply (mertens_difference_tendsto a b ha hb).congr'
  filter_upwards [ha.eventually_ge_atTop 0, hab] with t hat habt
  rw [primeWindow_eq_sub hat habt]

/-- One threshold controls all real windows above it. -/
theorem mertens_window_threshold (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ a b : ℝ, X₀ ≤ a → a ≤ b →
      |primeWindow a b - (Real.log (Real.log b) - Real.log (Real.log a))| ≤ ε := by
  obtain ⟨B, hB⟩ := mertens_threshold
  obtain ⟨X₀, hX₀, hX⟩ := hB (ε / 2) (half_pos hε)
  refine ⟨X₀, hX₀, fun a b ha hab => ?_⟩
  rw [primeWindow_eq_sub (by linarith) hab]
  have ha' := hX a ha
  have hb' := hX b (ha.trans hab)
  have heq : primeReciprocal b - primeReciprocal a -
      (Real.log (Real.log b) - Real.log (Real.log a)) =
      (primeReciprocal b - Real.log (Real.log b) - B) -
      (primeReciprocal a - Real.log (Real.log a) - B) := by ring
  rw [heq]
  exact (abs_sub _ _).trans (by linarith)

namespace PaperParameter

/-- The power and exponential definitions of the middle upper endpoint agree. -/
theorem mean_upper_bound_eq_window_upper {Y : ℝ} (hY : 0 < Y) :
    meanUpperBound Y = windowUpper Y := by
  rw [meanUpperBound, windowUpper, Real.rpow_def_of_pos (N_pos hY), div_eq_mul_inv]

/-- The Poisson parameter is exactly the prime window sum required by the paper. -/
theorem poisson_mean_eq_prime_window (Y : ℝ) :
    poissonMean Y = primeWindow (P Y : ℝ) (windowUpper Y) := by
  simp only [poissonMean, meanPrimes, primeWindow, Nat.cast_lt]

/-- Direct Mertens input for the concrete model mean, still without the
    parameter growth conditions to be established separately. -/
theorem poisson_mean_mertens_threshold (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ Y : ℝ,
      X₀ ≤ (P Y : ℝ) → (P Y : ℝ) ≤ windowUpper Y →
      |poissonMean Y - (Real.log (Real.log (windowUpper Y)) -
        Real.log (Real.log (P Y : ℝ)))| ≤ ε := by
  obtain ⟨X₀, hX₀, hX⟩ := mertens_window_threshold ε hε
  refine ⟨X₀, hX₀, fun Y hP horder => ?_⟩
  rw [poisson_mean_eq_prime_window]
  exact hX _ _ hP horder

end PaperParameter

#print axioms exists_tendsto_primeReciprocal_sub_log_log
#print axioms mertens_window_threshold
#print axioms PaperParameter.poisson_mean_mertens_threshold

end LambertDigits.Arithmetic.Model
