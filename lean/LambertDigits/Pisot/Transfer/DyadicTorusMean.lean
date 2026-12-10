import LambertDigits.Pisot.Transfer.Basis

/-! # The dyadic-to-Cesaro step in Lemma

The existing scalar dyadic lemma is transported to bounded real and complex
tests. No entropy or equidistribution premise is hidden in the adapter.
-/

noncomputable section
open Filter Finset MeasureTheory
open scoped Topology BigOperators

namespace LambertDigits.Pisot.Transfer

def realFiniteMean (s : Finset ℕ) (a : ℕ → ℝ) : ℝ :=
  (∑ n ∈ s, a n) / (s.card : ℝ)

theorem realFiniteMean_affine (s : Finset ℕ) (hs : s.Nonempty)
    (a : ℕ → ℝ) (b c : ℝ) :
    realFiniteMean s (fun n => b * a n + c) =
      b * realFiniteMean s a + c := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  simp only [realFiniteMean, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  field_simp

/-- Extend the checked `[0,1]` lemma to every uniformly bounded real sequence. -/
theorem tendsto_average_of_bounded_dyadic
    (a : ℕ → ℝ) {M c : ℝ} (hM : 0 < M) (ha : ∀ n, |a n| ≤ M)
    (h : Tendsto (fun Y : ℝ => realFiniteMean (LambertDigits.Foundations.Entropy.positions Y) a)
      atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => realFiniteMean (range n) a) atTop (𝓝 c) := by
  let b : ℕ → ℝ := fun n => (a n + M) / (2 * M)
  have hb0 : ∀ n, 0 ≤ b n := by
    intro n
    apply div_nonneg _ (by positivity)
    have := (abs_le.mp (ha n)).1
    linarith
  have hb1 : ∀ n, b n ≤ 1 := by
    intro n
    dsimp [b]
    apply (div_le_one (by positivity : 0 < 2 * M)).mpr
    have := (abs_le.mp (ha n)).2
    linarith
  have hmean (s : Finset ℕ) (hs : s.Nonempty) :
      realFiniteMean s b = (realFiniteMean s a + M) / (2 * M) := by
    have hid : b = fun n => (2 * M)⁻¹ * a n + (2 : ℝ)⁻¹ := by
      funext n
      dsimp [b]
      field_simp
      <;> ring
    rw [hid, realFiniteMean_affine s hs]
    field_simp
    <;> ring
  have hdy : Tendsto (fun Y : ℝ => realFiniteMean (LambertDigits.Foundations.Entropy.positions Y) b)
      atTop (𝓝 ((c + M) / (2 * M))) := by
    apply ((h.add_const M).div_const (2 * M)).congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
    exact (hmean _ (LambertDigits.Averages.dyadicSet_nonempty hY)).symm
  have hnorm : Tendsto (fun n : ℕ => realFiniteMean (range n) b)
      atTop (𝓝 ((c + M) / (2 * M))) := by
    simpa only [realFiniteMean, card_range] using
      LambertDigits.Averages.tendsto_average_of_dyadic_tendsto b hb0 hb1 hdy
  have hback := (hnorm.const_mul (2 * M)).sub_const M
  have hc : 2 * M * ((c + M) / (2 * M)) - M = c := by
    field_simp
    <;> ring
  rw [hc] at hback
  apply hback.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [hmean _ (nonempty_range_iff.mpr (by omega))]
  field_simp
  <;> ring

def complexFiniteMean (s : Finset ℕ) (a : ℕ → ℂ) : ℂ :=
  (∑ n ∈ s, a n) / (s.card : ℂ)

theorem complexFiniteMean_re (s : Finset ℕ) (a : ℕ → ℂ) :
    (complexFiniteMean s a).re = realFiniteMean s (fun n => (a n).re) := by
  simp [complexFiniteMean, realFiniteMean]

theorem complexFiniteMean_im (s : Finset ℕ) (a : ℕ → ℂ) :
    (complexFiniteMean s a).im = realFiniteMean s (fun n => (a n).im) := by
  simp [complexFiniteMean, realFiniteMean, Complex.div_natCast]

theorem tendsto_complex_average_of_bounded_dyadic
    (a : ℕ → ℂ) {M : ℝ} {c : ℂ} (hM : 0 < M) (ha : ∀ n, ‖a n‖ ≤ M)
    (h : Tendsto (fun Y : ℝ => complexFiniteMean (LambertDigits.Foundations.Entropy.positions Y) a)
      atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => complexFiniteMean (range n) a) atTop (𝓝 c) := by
  have hre := Complex.continuous_re.continuousAt.tendsto.comp h
  have him := Complex.continuous_im.continuousAt.tendsto.comp h
  simp only [Function.comp_def, complexFiniteMean_re] at hre
  simp only [Function.comp_def, complexFiniteMean_im] at him
  have hr := tendsto_average_of_bounded_dyadic (fun n => (a n).re) hM
    (fun n => (Complex.abs_re_le_norm (a n)).trans (ha n)) hre
  have hi := tendsto_average_of_bounded_dyadic (fun n => (a n).im) hM
    (fun n => (Complex.abs_im_le_norm (a n)).trans (ha n)) him
  have hboth := hr.ofReal.add (hi.ofReal.mul_const Complex.I)
  simpa only [← complexFiniteMean_re, ← complexFiniteMean_im, Complex.re_add_im] using hboth

/-- The final analytic step of Lemma, with the actual Haar tests.
-/
theorem haarGeneric_of_dyadic_tests {q : ℕ} (x : ℕ → UnitAddTorus (Fin q))
    (h : ∀ F : C(UnitAddTorus (Fin q), ℂ),
      Tendsto (fun Y : ℝ => complexFiniteMean (LambertDigits.Foundations.Entropy.positions Y) (fun n => F (x n)))
        atTop (𝓝 (∫ z, F z ∂LambertDigits.Averages.jointTorusHaar (Fin q)))) :
    LambertDigits.Pisot.Geometry.HaarGeneric x := by
  intro F
  have hmean := tendsto_complex_average_of_bounded_dyadic (fun n => F (x n))
    (M := ‖F‖ + 1) (by positivity)
    (fun n => (F.norm_coe_le_norm _).trans (by linarith)) (h F)
  simpa only [complexFiniteMean, card_range, LambertDigits.Averages.jointTorusCesaro] using hmean

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.realFiniteMean_affine
#print axioms LambertDigits.Pisot.Transfer.tendsto_average_of_bounded_dyadic
#print axioms LambertDigits.Pisot.Transfer.tendsto_complex_average_of_bounded_dyadic
#print axioms LambertDigits.Pisot.Transfer.haarGeneric_of_dyadic_tests
