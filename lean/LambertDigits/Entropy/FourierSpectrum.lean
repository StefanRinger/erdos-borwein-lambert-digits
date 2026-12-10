import LambertDigits.Entropy.Fourier

/-!
# Real Fourier averages and concrete lift oscillation

The Lipschitz constant is stated in the maximum norm of real lifts.
The real tests are `Re(c G_N)` with `‖c‖ ≤ 1`; the same interface covers
the four phases `1, -1, I, -I` sufficient for equality of measures.
-/

noncomputable section

open Filter Finset MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Topology BigOperators Matrix ComplexConjugate

namespace LambertDigits.Entropy

def fourierLipschitzConstant {q : ℕ} (k : Fin q → ℤ) : ℝ :=
  2 * Real.pi * ∑ i, |(k i : ℝ)|

theorem fourierLipschitzConstant_nonneg {q : ℕ} (k : Fin q → ℤ) :
    0 ≤ fourierLipschitzConstant k := by
  unfold fourierLipschitzConstant
  positivity

theorem mFourier_torusQuotient {q : ℕ} (k : Fin q → ℤ)
    (x : Fin q → ℝ) :
    UnitAddTorus.mFourier k (torusQuotient x) =
      LambertDigits.Digits.Laws.phaseChar (∑ i, (k i : ℝ) * x i) := by
  rw [mFourier_eq_fourier_sum]
  have hsum : (∑ i, k i • (x i : UnitAddCircle)) =
      ((∑ i, (k i : ℝ) * x i : ℝ) : UnitAddCircle) := by
    calc
      _ = ∑ i, ((k i • x i : ℝ) : UnitAddCircle) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (AddCircle.coe_zsmul (p := (1 : ℝ)) (n := k i) (x := x i)).symm
      _ = ((∑ i, k i • x i : ℝ) : UnitAddCircle) :=
        (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
          (fun i => k i • x i) univ).symm
      _ = _ := by simp only [zsmul_eq_mul]
  change fourier 1 (∑ i, k i • (x i : UnitAddCircle)) = _
  rw [hsum, LambertDigits.Digits.Laws.fourier_unit_coe]
  simp only [Int.cast_one, one_mul]

/-- A concrete lift comparison without choosing a torus metric. -/
theorem norm_mFourier_torusQuotient_sub_le {q : ℕ} (k : Fin q → ℤ)
    (x y : Fin q → ℝ) :
    ‖UnitAddTorus.mFourier k (torusQuotient x) -
      UnitAddTorus.mFourier k (torusQuotient y)‖ ≤
        fourierLipschitzConstant k * ‖x - y‖ := by
  rw [mFourier_torusQuotient, mFourier_torusQuotient]
  have hdiff : (∑ i, (k i : ℝ) * x i) - (∑ i, (k i : ℝ) * y i) =
      ∑ i, (k i : ℝ) * (x i - y i) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hdot : |∑ i, (k i : ℝ) * (x i - y i)| ≤
      (∑ i, |(k i : ℝ)|) * ‖x - y‖ := by
    calc
      _ ≤ ∑ i, |(k i : ℝ) * (x i - y i)| := abs_sum_le_sum_abs _ _
      _ = ∑ i, |(k i : ℝ)| * |x i - y i| := by simp only [abs_mul]
      _ ≤ ∑ i, |(k i : ℝ)| * ‖x - y‖ := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x - y) i
      _ = _ := by rw [Finset.sum_mul]
  calc
    _ ≤ 2 * Real.pi * |(∑ i, (k i : ℝ) * x i) - (∑ i, (k i : ℝ) * y i)| :=
      LambertDigits.Digits.Laws.norm_phaseChar_sub_le _ _
    _ ≤ 2 * Real.pi * ((∑ i, |(k i : ℝ)|) * ‖x - y‖) := by
      rw [hdiff]
      exact mul_le_mul_of_nonneg_left hdot (by positivity)
    _ = fourierLipschitzConstant k * ‖x - y‖ := by
      unfold fourierLipschitzConstant
      ring

theorem fourierOrbitMean_apply_orbit {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (k : Fin q → ℤ)
    (N : ℕ) (x : UnitAddTorus (Fin q)) :
    fourierOrbitMean A k N x =
      (∑ n ∈ range N,
        UnitAddTorus.mFourier k ((integerTorusEndomorphism A)^[n] x)) / (N : ℂ) := by
  rw [fourierOrbitMean_apply]
  simp only [mFourier_iterate_integerTorusEndomorphism]

/-- Oscillation of the full Fourier average is controlled by average
distances of the actual real matrix orbits. -/
theorem fourierOrbitMean_lift_sub_le {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (k : Fin q → ℤ)
    (N : ℕ) (hN : 0 < N) (x y : Fin q → ℝ) :
    ‖fourierOrbitMean A k N (torusQuotient x) -
      fourierOrbitMean A k N (torusQuotient y)‖ ≤
      (fourierLipschitzConstant k / (N : ℝ)) *
        ∑ n ∈ range N, ‖realMatrixOrbit A x n - realMatrixOrbit A y n‖ := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [fourierOrbitMean_apply_orbit, fourierOrbitMean_apply_orbit,
    ← sub_div, ← Finset.sum_sub_distrib, norm_div, norm_natCast]
  simp only [torus_iterate_eq_realMatrixOrbit]
  calc
    _ ≤ (∑ n ∈ range N,
        ‖UnitAddTorus.mFourier k (torusQuotient (realMatrixOrbit A x n)) -
          UnitAddTorus.mFourier k (torusQuotient (realMatrixOrbit A y n))‖) / (N : ℝ) :=
      div_le_div_of_nonneg_right (norm_sum_le _ _) hNr.le
    _ ≤ (∑ n ∈ range N,
        fourierLipschitzConstant k * ‖realMatrixOrbit A x n - realMatrixOrbit A y n‖) /
          (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ hNr.le
      exact Finset.sum_le_sum (fun n _ => norm_mFourier_torusQuotient_sub_le k _ _)
    _ = _ := by
      rw [← Finset.mul_sum]
      ring

def realFourierOrbitMean {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (k : Fin q → ℤ) (c : ℂ) (N : ℕ) : C(UnitAddTorus (Fin q), ℝ) :=
  ⟨fun x => (c * fourierOrbitMean A k N x).re,
    Complex.continuous_re.comp (continuous_const.mul (fourierOrbitMean A k N).continuous)⟩

theorem realFourierOrbitMean_abs_le_one {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (k : Fin q → ℤ)
    (c : ℂ) (hc : ‖c‖ ≤ 1) (N : ℕ) (x : UnitAddTorus (Fin q)) :
    |realFourierOrbitMean A k c N x| ≤ 1 := by
  change |(c * fourierOrbitMean A k N x).re| ≤ 1
  calc
    _ ≤ ‖c * fourierOrbitMean A k N x‖ := Complex.abs_re_le_norm _
    _ = ‖c‖ * ‖fourierOrbitMean A k N x‖ := norm_mul _ _
    _ ≤ 1 * 1 := mul_le_mul hc (fourierOrbitMean_apply_norm_le_one A k N x)
      (norm_nonneg _) zero_le_one
    _ = 1 := one_mul _

theorem realFourierOrbitMean_sub_le {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (k : Fin q → ℤ)
    (c : ℂ) (hc : ‖c‖ ≤ 1) (N : ℕ) (x y : UnitAddTorus (Fin q)) :
    |realFourierOrbitMean A k c N x - realFourierOrbitMean A k c N y| ≤
      ‖fourierOrbitMean A k N x - fourierOrbitMean A k N y‖ := by
  change |(c * fourierOrbitMean A k N x).re - (c * fourierOrbitMean A k N y).re| ≤ _
  rw [← Complex.sub_re, ← mul_sub]
  calc
    _ ≤ ‖c * (fourierOrbitMean A k N x - fourierOrbitMean A k N y)‖ :=
      Complex.abs_re_le_norm _
    _ = ‖c‖ * ‖fourierOrbitMean A k N x - fourierOrbitMean A k N y‖ := norm_mul _ _
    _ ≤ 1 * ‖fourierOrbitMean A k N x - fourierOrbitMean A k N y‖ :=
      mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ = _ := one_mul _

theorem realFourierOrbitMean_lift_sub_le {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (k : Fin q → ℤ)
    (c : ℂ) (hc : ‖c‖ ≤ 1) (N : ℕ) (hN : 0 < N) (x y : Fin q → ℝ) :
    |realFourierOrbitMean A k c N (torusQuotient x) -
      realFourierOrbitMean A k c N (torusQuotient y)| ≤
      (fourierLipschitzConstant k / (N : ℝ)) *
        ∑ n ∈ range N, ‖realMatrixOrbit A x n - realMatrixOrbit A y n‖ :=
  (realFourierOrbitMean_sub_le A k c hc N _ _).trans
    (fourierOrbitMean_lift_sub_le A k N hN x y)

theorem realFourierOrbitMean_integral_haar_eq_zero {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (k : Fin q → ℤ) (hk : k ≠ 0) (c : ℂ) (N : ℕ) :
    (∫ x, realFourierOrbitMean A k c N x
      ∂(haarLaw q : Measure (UnitAddTorus (Fin q)))) = 0 := by
  change (∫ x, (c * fourierOrbitMean A k N x).re
      ∂(haarLaw q : Measure (UnitAddTorus (Fin q)))) = 0
  rw [integral_complex_re ((torusContinuous_integrable (haarLaw q) _).const_mul c),
    integral_const_mul, fourierOrbitMean_integral_haar_eq_zero hA k hk N]
  simp only [mul_zero, Complex.zero_re]

theorem realFourierOrbitMean_integral_invariant {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ)
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (hν : MeasurePreserving (integerTorusEndomorphism A)
      (ν : Measure (UnitAddTorus (Fin q))) (ν : Measure (UnitAddTorus (Fin q))))
    (k : Fin q → ℤ) (c : ℂ) (N : ℕ) (hN : 0 < N) :
    (∫ x, realFourierOrbitMean A k c N x
      ∂(ν : Measure (UnitAddTorus (Fin q)))) =
      (c * ∫ x, UnitAddTorus.mFourier k x
        ∂(ν : Measure (UnitAddTorus (Fin q)))).re := by
  change (∫ x, (c * fourierOrbitMean A k N x).re
    ∂(ν : Measure (UnitAddTorus (Fin q)))) = _
  rw [integral_complex_re ((torusContinuous_integrable ν _).const_mul c), integral_const_mul,
    fourierOrbitMean_integral_invariant A ν hν k N hN]

theorem realFourierOrbitMean_integral_sq_le {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (k : Fin q → ℤ) (hk : k ≠ 0) (c : ℂ) (hc : ‖c‖ ≤ 1)
    (N : ℕ) (hN : 0 < N) :
    (∫ x, (realFourierOrbitMean A k c N x) ^ 2
      ∂(haarLaw q : Measure (UnitAddTorus (Fin q)))) ≤ 1 / (N : ℝ) := by
  have hpoint (x : UnitAddTorus (Fin q)) :
      |realFourierOrbitMean A k c N x| ≤ ‖fourierOrbitMean A k N x‖ := by
    change |(c * fourierOrbitMean A k N x).re| ≤ _
    calc
      _ ≤ ‖c * fourierOrbitMean A k N x‖ := Complex.abs_re_le_norm _
      _ = ‖c‖ * ‖fourierOrbitMean A k N x‖ := norm_mul _ _
      _ ≤ 1 * ‖fourierOrbitMean A k N x‖ :=
        mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ = _ := one_mul _
  have hleft : Integrable (fun x => (realFourierOrbitMean A k c N x) ^ 2)
      (haarLaw q : Measure (UnitAddTorus (Fin q))) := by
    exact (BoundedContinuousFunction.mkOfCompact
      ⟨_, (realFourierOrbitMean A k c N).continuous.pow 2⟩).integrable _
  have hright : Integrable (fun x => ‖fourierOrbitMean A k N x‖ ^ 2)
      (haarLaw q : Measure (UnitAddTorus (Fin q))) := by
    exact (BoundedContinuousFunction.mkOfCompact
      ⟨_, (fourierOrbitMean A k N).continuous.norm.pow 2⟩).integrable _
  calc
    _ ≤ ∫ x, ‖fourierOrbitMean A k N x‖ ^ 2
        ∂(haarLaw q : Measure (UnitAddTorus (Fin q))) := by
      apply integral_mono hleft hright
      intro x
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hpoint x) 2
    _ = 1 / (N : ℝ) := fourierOrbitMean_integral_norm_sq_eq_inv hA k hk N hN

/-- A bound independent of positive scaling forces the sign.
The final limit can be concluded by a purely archimedean argument. -/
theorem real_le_zero_of_all_scaled_le (a C : ℝ)
    (h : ∀ lam : ℝ, 0 < lam → lam * a ≤ C) : a ≤ 0 := by
  by_contra hn
  have ha : 0 < a := lt_of_not_ge hn
  have hlam : 0 < (|C| + 1) / a := div_pos (by positivity) ha
  have hb := h ((|C| + 1) / a) hlam
  rw [div_mul_cancel₀ _ ha.ne'] at hb
  have hC : C ≤ |C| := le_abs_self C
  linarith

/-- The order of the two discrete limits is visible in the type:
first r at fixed N, then N at fixed scaling. -/
theorem real_le_zero_of_two_limit_scaled_bound
    (a C K : ℝ) (ω : ℕ → ℕ → ℝ)
    (hω : ∀ N : ℕ, 1 ≤ N →
      Tendsto (fun r => ω r N) atTop (𝓝 (K / (N : ℝ))))
    (h : ∀ r : ℕ, 1 ≤ r → ∀ N : ℕ, 1 ≤ N → ∀ lam : ℝ, 0 < lam →
      lam * a ≤ C + 2 * lam * ω r N +
        (lam ^ 2 * Real.exp lam) * (1 / (N : ℝ) + 2 * ω r N)) : a ≤ 0 := by
  apply real_le_zero_of_all_scaled_le a C
  intro lam hlam
  have hafter (N : ℕ) (hN : 1 ≤ N) :
      lam * a ≤ C + 2 * lam * (K / (N : ℝ)) +
        (lam ^ 2 * Real.exp lam) * (1 / (N : ℝ) + 2 * (K / (N : ℝ))) := by
    have hlim : Tendsto
        (fun r => C + 2 * lam * ω r N +
          (lam ^ 2 * Real.exp lam) * (1 / (N : ℝ) + 2 * ω r N)) atTop
        (𝓝 (C + 2 * lam * (K / (N : ℝ)) +
          (lam ^ 2 * Real.exp lam) * (1 / (N : ℝ) + 2 * (K / (N : ℝ))))) :=
      ((tendsto_const_nhds (x := C)).add ((hω N hN).const_mul (2 * lam))).add
        (((tendsto_const_nhds (x := 1 / (N : ℝ))).add ((hω N hN).const_mul 2)).const_mul
          (lam ^ 2 * Real.exp lam))
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    exact h r hr N hN lam hlam
  have hKN : Tendsto (fun N : ℕ => K / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hNinv : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlim : Tendsto
      (fun N : ℕ => C + 2 * lam * (K / (N : ℝ)) +
        (lam ^ 2 * Real.exp lam) * (1 / (N : ℝ) + 2 * (K / (N : ℝ)))) atTop (𝓝 C) := by
    have hh := ((tendsto_const_nhds (x := C)).add (hKN.const_mul (2 * lam))).add
      ((hNinv.add (hKN.const_mul 2)).const_mul (lam ^ 2 * Real.exp lam))
    simpa only [mul_zero, zero_add, add_zero] using hh
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  exact hafter N hN

/-- The concrete form for the spectral error u(r)d(N)+K/N. -/
theorem real_le_zero_of_two_scale_error
    (a C K : ℝ) (u d : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 0))
    (h : ∀ r : ℕ, 1 ≤ r → ∀ N : ℕ, 1 ≤ N → ∀ lam : ℝ, 0 < lam →
      lam * a ≤ C + 2 * lam * (u r * d N + K / (N : ℝ)) +
        (lam ^ 2 * Real.exp lam) *
          (1 / (N : ℝ) + 2 * (u r * d N + K / (N : ℝ)))) : a ≤ 0 := by
  apply real_le_zero_of_two_limit_scaled_bound a C K
    (fun r N => u r * d N + K / (N : ℝ)) _ h
  intro N _hN
  simpa only [zero_mul, zero_add] using
    (hu.mul_const (d N)).add_const (K / (N : ℝ))

/-- The four phases 1, -1, i, -i suffice. Quantification over the closed
unit disk matches the real Fourier adapters. -/
theorem complex_eq_zero_of_real_mul_le (z : ℂ)
    (h : ∀ c : ℂ, ‖c‖ ≤ 1 → (c * z).re ≤ 0) : z = 0 := by
  have h₁ := h 1 (by simp)
  have h₂ := h (-1) (by simp)
  have h₃ := h Complex.I (by simp)
  have h₄ := h (-Complex.I) (by simp)
  apply Complex.ext
  · have hp : z.re ≤ 0 := by simpa only [one_mul] using h₁
    have hn : -z.re ≤ 0 := by simpa using h₂
    change z.re = 0
    exact le_antisymm hp (neg_nonpos.mp hn)
  · have hp : z.im ≤ 0 := by simpa [Complex.mul_re] using h₄
    have hn : -z.im ≤ 0 := by simpa [Complex.mul_re] using h₃
    change z.im = 0
    exact le_antisymm hp (neg_nonpos.mp hn)

/-- The combined final step of the Fourier conclusion. The bound may
depend on the test coefficient but not on its scaling. -/
theorem complex_eq_zero_of_scaled_real_mul_bound (z : ℂ)
    (h : ∀ c : ℂ, ‖c‖ ≤ 1 → ∃ C : ℝ,
      ∀ lam : ℝ, 0 < lam → lam * (c * z).re ≤ C) : z = 0 := by
  apply complex_eq_zero_of_real_mul_le
  intro c hc
  obtain ⟨C, hC⟩ := h c hc
  exact real_le_zero_of_all_scaled_le _ C hC

end LambertDigits.Entropy

#print axioms LambertDigits.Entropy.mFourier_torusQuotient
#print axioms LambertDigits.Entropy.norm_mFourier_torusQuotient_sub_le
#print axioms LambertDigits.Entropy.fourierOrbitMean_lift_sub_le
#print axioms LambertDigits.Entropy.realFourierOrbitMean_abs_le_one
#print axioms LambertDigits.Entropy.realFourierOrbitMean_sub_le
#print axioms LambertDigits.Entropy.realFourierOrbitMean_lift_sub_le
#print axioms LambertDigits.Entropy.realFourierOrbitMean_integral_haar_eq_zero
#print axioms LambertDigits.Entropy.realFourierOrbitMean_integral_invariant
#print axioms LambertDigits.Entropy.realFourierOrbitMean_integral_sq_le
#print axioms LambertDigits.Entropy.real_le_zero_of_all_scaled_le
#print axioms LambertDigits.Entropy.real_le_zero_of_two_limit_scaled_bound
#print axioms LambertDigits.Entropy.real_le_zero_of_two_scale_error
#print axioms LambertDigits.Entropy.complex_eq_zero_of_real_mul_le
#print axioms LambertDigits.Entropy.complex_eq_zero_of_scaled_real_mul_bound
