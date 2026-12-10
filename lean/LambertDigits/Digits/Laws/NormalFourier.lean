import LambertDigits.Digits.Foundation.BinaryObstruction.Normality
import LambertDigits.Digits.Laws.NormalFourierKernel
import LambertDigits.Averages.Basic.LogAverage

/-! # Normality forces vanishing Fourier averages

The scalar Fourier proof is connected directly to the definition
`LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal` in the normal Fourier
core; the elementary phase core is in the phase module. The logarithmic
passage is established for complex sequences and assumes no hit count law.

-/

open Finset Filter
open scoped Topology

namespace LambertDigits.Digits.Laws

/-- The ordinary average over positions `0,…,N-1`. -/
noncomputable def cesaroMean (a : ℕ → ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ range N, a n) / (N : ℂ)

/-- The logarithmic average over positions `1,…,N`. -/
noncomputable def logMean (a : ℕ → ℂ) (N : ℕ) : ℂ :=
  (∑ m ∈ Icc 1 N, a m / (m : ℂ)) / (Real.log N : ℂ)

/-- The same logarithmic sum with a real upper endpoint. -/
noncomputable def logMeanReal (a : ℕ → ℂ) (X : ℝ) : ℂ :=
  (∑ m ∈ Icc 1 ⌊X⌋₊, a m / (m : ℂ)) / (Real.log X : ℂ)

/-- A normal number has vanishing ordinary Fourier average at every
nontrivial integer frequency. -/
theorem normal_fourier_cesaro {B : ℕ} (hB : 2 ≤ B) {x : ℝ}
    (hx : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x) {k : ℤ} (hk : k ≠ 0) :
    Tendsto (fun N : ℕ =>
      (∑ m ∈ range N,
        phaseChar ((k : ℝ) * ((B : ℝ) ^ m * x))) / (N : ℂ))
      atTop (𝓝 0) := by
  exact tendsto_phaseChar_orbit_of_isNormal hB
    hx hk

/-- Abel transfer for real sequences in `[-1,1]`. The lemma for `[0,1]`
is extended by the explicit affine transformation `(a+1)/2`. -/
theorem real_logMean_of_cesaro (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1)
    {c : ℝ}
    (h : Tendsto (fun N : ℕ => (∑ n ∈ range N, a n) / N) atTop (𝓝 c)) :
    Tendsto (fun X : ℕ => (∑ m ∈ Icc 1 X, a m / m) / Real.log X)
      atTop (𝓝 c) := by
  let b : ℕ → ℝ := fun n => (a n + 1) / 2
  have hb0 (n : ℕ) : 0 ≤ b n := by
    have hn := (abs_le.mp (ha n)).1
    dsimp [b]
    linarith
  have hb1 (n : ℕ) : b n ≤ 1 := by
    have hn := (abs_le.mp (ha n)).2
    dsimp [b]
    linarith
  have hb : Tendsto (fun N : ℕ => (∑ n ∈ range N, b n) / N)
      atTop (𝓝 ((c + 1) / 2)) := by
    have hh := (h.add_const 1).div_const 2
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hsum : (∑ n ∈ range N, b n) = ((∑ n ∈ range N, a n) + N) / 2 := by
      simp only [b, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsum]
    field_simp
  have hl := LambertDigits.Averages.tendsto_logAvg_of_tendsto_avg b hb0 hb1 hb
  have hout := (hl.mul_const 2).sub LambertDigits.Averages.tendsto_harm_div_log
  have hc : (c + 1) / 2 * 2 - 1 = c := by ring
  rw [hc] at hout
  refine hout.congr' (Eventually.of_forall fun X => ?_)
  have hsum : (∑ m ∈ Icc 1 X, b m / m) * 2 - LambertDigits.Averages.harm X =
      ∑ m ∈ Icc 1 X, a m / m := by
    rw [Finset.sum_mul, LambertDigits.Averages.harm, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    dsimp [b]
    ring
  rw [← mul_div_right_comm, ← sub_div, hsum]

/-- Complex Cesàro convergence of a sequence bounded in the unit disk
implies the same logarithmic convergence. -/
theorem complex_logMean_of_cesaro (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    {c : ℂ}
    (h : Tendsto (fun N : ℕ => (∑ n ∈ range N, a n) / (N : ℂ)) atTop (𝓝 c)) :
    Tendsto (fun X : ℕ => (∑ m ∈ Icc 1 X, a m / (m : ℂ)) / (Real.log X : ℂ))
      atTop (𝓝 c) := by
  have hre : Tendsto (fun N : ℕ => (∑ n ∈ range N, (a n).re) / (N : ℝ))
      atTop (𝓝 c.re) := by
    have hh := Complex.continuous_re.tendsto c |>.comp h
    simpa only [Function.comp_def, Complex.div_natCast_re, Complex.re_sum] using hh
  have him : Tendsto (fun N : ℕ => (∑ n ∈ range N, (a n).im) / (N : ℝ))
      atTop (𝓝 c.im) := by
    have hh := Complex.continuous_im.tendsto c |>.comp h
    simpa only [Function.comp_def, Complex.div_natCast_im, Complex.im_sum] using hh
  have hrel := real_logMean_of_cesaro (fun n => (a n).re)
    (fun n => (Complex.abs_re_le_norm (a n)).trans (ha n)) hre
  have himl := real_logMean_of_cesaro (fun n => (a n).im)
    (fun n => (Complex.abs_im_le_norm (a n)).trans (ha n)) him
  have hh := (Complex.continuous_ofReal.tendsto c.re |>.comp hrel).add
    ((Complex.continuous_ofReal.tendsto c.im |>.comp himl).mul_const Complex.I)
  rw [Complex.re_add_im] at hh
  convert hh using 1
  funext X
  apply Complex.ext <;>
    simp only [Function.comp_def, Complex.div_ofReal_re, Complex.div_ofReal_im,
      Complex.div_natCast_re, Complex.div_natCast_im, Complex.re_sum, Complex.im_sum,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, zero_add, sub_zero]

/-- The logarithmic Fourier average of a normal number vanishes. -/
theorem normal_fourier_log {B : ℕ} (hB : 2 ≤ B) {x : ℝ}
    (hx : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x) {k : ℤ} (hk : k ≠ 0) :
    Tendsto (fun X : ℕ =>
      (∑ m ∈ Icc 1 X,
        phaseChar ((k : ℝ) * ((B : ℝ) ^ m * x)) / (m : ℂ)) /
          (Real.log X : ℂ)) atTop (𝓝 0) := by
  exact complex_logMean_of_cesaro _ (fun n => (norm_phaseChar _).le)
    (normal_fourier_cesaro hB hx hk)

/-- Taking the floor of the upper endpoint does not change logarithmic
normalization asymptotically. -/
theorem tendsto_log_floor_div_log :
    Tendsto (fun X : ℝ => Real.log (⌊X⌋₊ : ℝ) / Real.log X) atTop (𝓝 1) := by
  have hz : Tendsto (fun X : ℝ => Real.log 2 / Real.log X) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using
      Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul (Real.log 2)
  have hl : Tendsto (fun X : ℝ => 1 - Real.log 2 / Real.log X) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hz
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
    have hXpos : 0 < X := by linarith
    have hlog : 0 < Real.log X := Real.log_pos (by linarith)
    have hfloor : 2 ≤ ⌊X⌋₊ := Nat.le_floor hX
    have hfloorR : (2 : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast hfloor
    have hfloorpos : (0 : ℝ) < (⌊X⌋₊ : ℝ) := by linarith
    have hround := Nat.lt_floor_add_one X
    have hXX : X ≤ 2 * (⌊X⌋₊ : ℝ) := by linarith
    have hbound := Real.log_le_log hXpos hXX
    rw [Real.log_mul (by norm_num) hfloorpos.ne'] at hbound
    rw [le_div_iff₀ hlog]
    have heq : (1 - Real.log 2 / Real.log X) * Real.log X =
        Real.log X - Real.log 2 := by field_simp [hlog.ne']
    rw [heq]
    linarith
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
    have hlog : 0 < Real.log X := Real.log_pos (by linarith)
    have hfloor : 2 ≤ ⌊X⌋₊ := Nat.le_floor hX
    have hfloorR : (2 : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast hfloor
    rw [div_le_one hlog]
    exact Real.log_le_log (by linarith) (Nat.floor_le (by linarith))

/-- A logarithmic limit at integer endpoints holds at all real endpoints,
with `log X` as denominator. -/
theorem logMeanReal_tendsto_of_logMean {a : ℕ → ℂ} {c : ℂ}
    (h : Tendsto (logMean a) atTop (𝓝 c)) :
    Tendsto (logMeanReal a) atTop (𝓝 c) := by
  have hn := h.comp (tendsto_nat_floor_atTop (α := ℝ))
  have hr := Complex.continuous_ofReal.tendsto 1 |>.comp tendsto_log_floor_div_log
  have hh := hn.mul hr
  simp only [Complex.ofReal_one, mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
  have hfloor : 2 ≤ ⌊X⌋₊ := Nat.le_floor hX
  have hfloorR : (2 : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast hfloor
  have hlogf : (Real.log (⌊X⌋₊ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos (by linarith : (1 : ℝ) < (⌊X⌋₊ : ℝ))).ne'
  simp only [Function.comp_apply, logMean, logMeanReal, Complex.ofReal_div]
  exact div_mul_div_cancel₀ hlogf

/-- The real limit statement includes its integer subsequence. -/
theorem logMean_tendsto_of_logMeanReal {a : ℕ → ℂ} {c : ℂ}
    (h : Tendsto (logMeanReal a) atTop (𝓝 c)) :
    Tendsto (logMean a) atTop (𝓝 c) := by
  have hh := h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine hh.congr' (Eventually.of_forall fun N => ?_)
  simp only [logMeanReal, logMean, Function.comp_apply, Nat.floor_natCast]

/-- The integer and real forms of the interface are equivalent. -/
theorem logMeanReal_tendsto_iff {a : ℕ → ℂ} {c : ℂ} :
    Tendsto (logMeanReal a) atTop (𝓝 c) ↔ Tendsto (logMean a) atTop (𝓝 c) :=
  ⟨logMean_tendsto_of_logMeanReal, logMeanReal_tendsto_of_logMean⟩

/-- The real interface form of the vanishing logarithmic Fourier
average of a normal number. -/
theorem normal_fourier_log_real {B : ℕ} (hB : 2 ≤ B) {x : ℝ}
    (hx : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x) {k : ℤ} (hk : k ≠ 0) :
    Tendsto (logMeanReal (fun m =>
      phaseChar ((k : ℝ) * ((B : ℝ) ^ m * x))))
        atTop (𝓝 0) := by
  exact logMeanReal_tendsto_of_logMean (normal_fourier_log hB hx hk)

/-- The Fourier contradiction in the form needed by the nonnormality
endpoints: failure of convergence to zero suffices. -/
theorem not_normal_of_fourier_log_not_tendsto_zero {B : ℕ} (hB : 2 ≤ B)
    {x : ℝ} {k : ℤ} (hk : k ≠ 0)
    (h : ¬ Tendsto (logMean (fun m =>
      phaseChar ((k : ℝ) * ((B : ℝ) ^ m * x))))
        atTop (𝓝 0)) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x := by
  intro hx
  exact h (normal_fourier_log hB hx hk)

/-- The stronger but unnecessary variant with an existing nonzero
logarithmic Fourier limit. -/
theorem not_normal_of_fourier_log_limit_ne_zero {B : ℕ} (hB : 2 ≤ B)
    {x : ℝ} {k : ℤ} (hk : k ≠ 0) {z : ℂ} (hz : z ≠ 0)
    (h : Tendsto (logMean (fun m =>
      phaseChar ((k : ℝ) * ((B : ℝ) ^ m * x))))
        atTop (𝓝 z)) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x := by
  intro hx
  exact hz (tendsto_nhds_unique h (normal_fourier_log hB hx hk))

/-- The nonnormality adapter directly for the real interface form. -/
theorem not_normal_of_fourier_logReal_not_tendsto_zero {B : ℕ} (hB : 2 ≤ B)
    {x : ℝ} {k : ℤ} (hk : k ≠ 0)
    (h : ¬ Tendsto (logMeanReal (fun m =>
      phaseChar ((k : ℝ) * ((B : ℝ) ^ m * x))))
        atTop (𝓝 0)) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x := by
  intro hx
  exact h (normal_fourier_log_real hB hx hk)

end LambertDigits.Digits.Laws
