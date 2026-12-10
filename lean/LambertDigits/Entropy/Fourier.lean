import LambertDigits.Pisot.Transfer.GeneralProjection
import LambertDigits.Pisot.Transfer.WeakTorusMean

/-!
# Fourier components for the direct entropy conclusion

The frequencies of a Pisot matrix form an injective forward orbit
avoiding zero, also for nonunimodular matrices. Invariance is used only
as equality of image measures; in particular, no measurable embedding
of the torus map is assumed.
-/

noncomputable section

open Filter Finset MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Topology BigOperators Matrix ComplexConjugate

namespace LambertDigits.Entropy

theorem isPisotMatrix_transpose {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ}
    {β : ℝ} (hA : IsPisotMatrix A β) : IsPisotMatrix Aᵀ β := by
  simpa only [IsPisotMatrix, Matrix.charpoly_transpose] using hA

/-- The existing normalized limit identifies the projection also
after arbitrarily many steps of the actual real matrix orbit. -/
theorem expandingProjection_realMatrixOrbit {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (D : PisotSpectralData A β) (hβ : 1 < β)
    (x : Fin q → ℝ) (m : ℕ) :
    D.expandingProjection (realMatrixOrbit A x m) =
      β ^ m • D.expandingProjection x := by
  have hcomm (n : ℕ) :
      realMatrixOrbit A (realMatrixOrbit A x m) n =
        realMatrixOrbit A (realMatrixOrbit A x n) m := by
    simp only [realMatrixOrbit, ← Module.End.mul_apply, ← pow_add, Nat.add_comm]
  have hcont := (realMatrixMap A ^ m).toContinuousLinearMap.continuous
  have hlim := (hcont.tendsto (D.expandingProjection x)).comp
    (D.normalized_tendsto hβ x)
  have heq (n : ℕ) :
      (realMatrixMap A ^ m) ((β ^ n)⁻¹ • realMatrixOrbit A x n) =
        (β ^ n)⁻¹ • realMatrixOrbit A (realMatrixOrbit A x m) n := by
    rw [map_smul]
    exact congrArg ((β ^ n)⁻¹ • ·) (hcomm n).symm
  simp only [Function.comp_def, LinearMap.coe_toContinuousLinearMap', heq] at hlim
  have huniq := tendsto_nhds_unique
    (D.normalized_tendsto hβ (realMatrixOrbit A x m)) hlim
  exact huniq.trans (realMatrixOrbit_eigen A β _ (D.projection_eigen x) m)

def fourierFrequency {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (k : Fin q → ℤ) (n : ℕ) : Fin q → ℤ := Aᵀ ^ n *ᵥ k

theorem fourierFrequency_ne_zero {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (k : Fin q → ℤ) (hk : k ≠ 0) (n : ℕ) : fourierFrequency A k n ≠ 0 := by
  have hdet : (Aᵀ ^ n).det ≠ 0 := by
    rw [Matrix.det_pow, Matrix.det_transpose]
    exact pow_ne_zero n hA.det_ne_zero
  intro hzero
  apply hk
  exact Matrix.mulVec_injective_of_det_ne_zero hdet
    (hzero.trans (Matrix.mulVec_zero _).symm)

theorem fourierFrequency_injective {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (k : Fin q → ℤ) (hk : k ≠ 0) : Function.Injective (fourierFrequency A k) := by
  obtain ⟨D⟩ := (isPisotMatrix_transpose hA).exists_spectralData
  have hproj := D.projection_ne_zero (isPisotMatrix_transpose hA).det_ne_zero k hk
  intro n m hnm
  have hcast := congrArg LambertDigits.Averages.MatrixCore.intVectorCast hnm
  change LambertDigits.Averages.MatrixCore.intVectorCast (Aᵀ ^ n *ᵥ k) =
    LambertDigits.Averages.MatrixCore.intVectorCast (Aᵀ ^ m *ᵥ k) at hcast
  rw [← realMatrixOrbit_integer, ← realMatrixOrbit_integer] at hcast
  have hp := congrArg D.expandingProjection hcast
  rw [expandingProjection_realMatrixOrbit D hA.1,
    expandingProjection_realMatrixOrbit D hA.1] at hp
  exact (pow_right_strictMono₀ hA.1).injective (smul_left_injective ℝ hproj hp)

private theorem fourier_add_argument (k : ℤ) (x y : UnitAddCircle) :
    fourier k (x + y) = fourier k x * fourier k y := by
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

private theorem fourier_sum_argument {ι : Type*} (s : Finset ι)
    (k : ℤ) (x : ι → UnitAddCircle) :
    fourier k (∑ i ∈ s, x i) = ∏ i ∈ s, fourier k (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, fourier_eval_zero, prod_empty]
  | @insert i s hi ih =>
      rw [sum_insert hi, prod_insert hi, fourier_add_argument, ih]

theorem mFourier_eq_fourier_sum {q : ℕ} (k : Fin q → ℤ)
    (x : UnitAddTorus (Fin q)) :
    UnitAddTorus.mFourier k x = fourier 1 (∑ i, k i • x i) := by
  rw [fourier_sum_argument]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_apply, one_smul]

theorem mFourier_integerTorusEndomorphism {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (k : Fin q → ℤ)
    (x : UnitAddTorus (Fin q)) :
    UnitAddTorus.mFourier k (integerTorusEndomorphism A x) =
      UnitAddTorus.mFourier (Aᵀ *ᵥ k) x := by
  rw [mFourier_eq_fourier_sum, mFourier_eq_fourier_sum]
  congr 1
  change (∑ i, k i • ∑ j, A i j • x j) =
    ∑ j, (∑ i, A i j * k i) • x j
  simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

theorem mFourier_iterate_integerTorusEndomorphism {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (k : Fin q → ℤ)
    (n : ℕ) (x : UnitAddTorus (Fin q)) :
    UnitAddTorus.mFourier k ((integerTorusEndomorphism A)^[n] x) =
      UnitAddTorus.mFourier (fourierFrequency A k n) x := by
  induction n generalizing k with
  | zero => simp [fourierFrequency]
  | succ n ih =>
      rw [Function.iterate_succ_apply', mFourier_integerTorusEndomorphism, ih]
      congr 1
      simp only [fourierFrequency, Matrix.mulVec_mulVec, ← pow_succ]

theorem mFourier_apply_norm {q : ℕ} (k : Fin q → ℤ)
    (x : UnitAddTorus (Fin q)) : ‖UnitAddTorus.mFourier k x‖ = 1 := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod,
    fourier_apply, Circle.norm_coe, prod_const_one]

theorem torusContinuous_integrable {q : ℕ}
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (F : C(UnitAddTorus (Fin q), ℂ)) :
    Integrable F (ν : Measure (UnitAddTorus (Fin q))) := by
  apply (integrable_const ‖F‖).mono' F.continuous.aestronglyMeasurable
  exact Eventually.of_forall F.norm_coe_le_norm

/-- The explicit adapter from Mathlib's `RCLike.re` to the complex real-part projection. -/
theorem integral_complex_re {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Integrable f μ) :
    (∫ x, (f x).re ∂μ) = (∫ x, f x ∂μ).re := by
  simpa only [RCLike.re_to_complex] using integral_re hf

def fourierOrbitMean {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (k : Fin q → ℤ) (N : ℕ) : C(UnitAddTorus (Fin q), ℂ) :=
  (N : ℂ)⁻¹ • ∑ n ∈ range N, UnitAddTorus.mFourier (fourierFrequency A k n)

theorem fourierOrbitMean_apply {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (k : Fin q → ℤ) (N : ℕ) (x : UnitAddTorus (Fin q)) :
    fourierOrbitMean A k N x =
      (∑ n ∈ range N, UnitAddTorus.mFourier (fourierFrequency A k n) x) / (N : ℂ) := by
  simp only [fourierOrbitMean, ContinuousMap.smul_apply, ContinuousMap.sum_apply,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem fourierOrbitMean_norm_le_one {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (k : Fin q → ℤ) (N : ℕ) :
    ‖fourierOrbitMean A k N‖ ≤ 1 := by
  by_cases hN : N = 0
  · simp [fourierOrbitMean, hN]
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro x
  rw [fourierOrbitMean_apply, norm_div, norm_natCast]
  apply (div_le_iff₀ hNr).mpr
  calc
    ‖∑ n ∈ range N, UnitAddTorus.mFourier (fourierFrequency A k n) x‖ ≤
        ∑ n ∈ range N, ‖UnitAddTorus.mFourier (fourierFrequency A k n) x‖ :=
      norm_sum_le _ _
    _ = 1 * (N : ℝ) := by simp only [mFourier_apply_norm, sum_const,
      card_range, nsmul_eq_mul, mul_one, one_mul]

theorem fourierOrbitMean_apply_norm_le_one {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (k : Fin q → ℤ) (N : ℕ)
    (x : UnitAddTorus (Fin q)) : ‖fourierOrbitMean A k N x‖ ≤ 1 :=
  ((fourierOrbitMean A k N).norm_coe_le_norm x).trans
    (fourierOrbitMean_norm_le_one A k N)

theorem fourierOrbitMean_integral_haar_eq_zero {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (k : Fin q → ℤ) (hk : k ≠ 0) (N : ℕ) :
    (∫ x, fourierOrbitMean A k N x
      ∂(haarLaw q : Measure (UnitAddTorus (Fin q)))) = 0 := by
  simp only [fourierOrbitMean, ContinuousMap.smul_apply, ContinuousMap.sum_apply]
  rw [integral_smul, integral_finsetSum _ (fun n _ =>
    torusContinuous_integrable (haarLaw q) _)]
  change (N : ℂ)⁻¹ • (∑ n ∈ range N,
    ∫ x, UnitAddTorus.mFourier (fourierFrequency A k n) x
      ∂LambertDigits.Averages.jointTorusHaar (Fin q)) = 0
  simp only [LambertDigits.Averages.jointTorusHaar_integral_mFourier,
    if_neg (fourierFrequency_ne_zero hA k hk _), sum_const_zero, smul_zero]

theorem invariant_integral_mFourier_frequency {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ)
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (hν : MeasurePreserving (integerTorusEndomorphism A)
      (ν : Measure (UnitAddTorus (Fin q))) (ν : Measure (UnitAddTorus (Fin q))))
    (k : Fin q → ℤ) (n : ℕ) :
    (∫ x, UnitAddTorus.mFourier (fourierFrequency A k n) x
      ∂(ν : Measure (UnitAddTorus (Fin q)))) =
    ∫ x, UnitAddTorus.mFourier k x ∂(ν : Measure (UnitAddTorus (Fin q))) := by
  have hmap (a : Fin q → ℤ) :
      (∫ x, UnitAddTorus.mFourier (Aᵀ *ᵥ a) x
        ∂(ν : Measure (UnitAddTorus (Fin q)))) =
      ∫ x, UnitAddTorus.mFourier a x ∂(ν : Measure (UnitAddTorus (Fin q))) := by
    simp_rw [← mFourier_integerTorusEndomorphism]
    rw [← integral_map hν.measurable.aemeasurable
      (UnitAddTorus.mFourier a).continuous.aestronglyMeasurable, hν.map_eq]
  induction n with
  | zero => simp [fourierFrequency]
  | succ n ih =>
      rw [show fourierFrequency A k (n + 1) = Aᵀ *ᵥ fourierFrequency A k n by
        simp only [fourierFrequency, pow_succ', Matrix.mulVec_mulVec], hmap, ih]

theorem fourierOrbitMean_integral_invariant {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ)
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (hν : MeasurePreserving (integerTorusEndomorphism A)
      (ν : Measure (UnitAddTorus (Fin q))) (ν : Measure (UnitAddTorus (Fin q))))
    (k : Fin q → ℤ) (N : ℕ) (hN : 0 < N) :
    (∫ x, fourierOrbitMean A k N x ∂(ν : Measure (UnitAddTorus (Fin q)))) =
      ∫ x, UnitAddTorus.mFourier k x ∂(ν : Measure (UnitAddTorus (Fin q))) := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [fourierOrbitMean, ContinuousMap.smul_apply, ContinuousMap.sum_apply]
  rw [integral_smul, integral_finsetSum _ (fun n _ =>
    torusContinuous_integrable ν _)]
  simp only [invariant_integral_mFourier_frequency A ν hν,
    sum_const, card_range, nsmul_eq_mul, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hNc, one_mul]

theorem fourierSum_integral_norm_sq {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (k : Fin q → ℤ) (hk : k ≠ 0) (N : ℕ) :
    (∫ x, ‖∑ n ∈ range N, UnitAddTorus.mFourier (fourierFrequency A k n) x‖ ^ 2
      ∂(haarLaw q : Measure (UnitAddTorus (Fin q)))) = (N : ℝ) := by
  let F : C(UnitAddTorus (Fin q), ℂ) :=
    ∑ n ∈ range N, UnitAddTorus.mFourier (fourierFrequency A k n)
  have horth := (UnitAddTorus.orthonormal_mFourier (d := Fin q)).comp
    (fourierFrequency A k) (fourierFrequency_injective hA k hk)
  have hsum := horth.inner_sum (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) (range N)
  simp only [Function.comp_def, one_smul, map_one, one_mul,
    sum_const, card_range, nsmul_eq_mul, mul_one] at hsum
  have hLp :
      ContinuousMap.toLp 2 (LambertDigits.Averages.jointTorusHaar (Fin q)) ℂ F =
        ∑ n ∈ range N, UnitAddTorus.mFourierLp 2 (fourierFrequency A k n) := by
    simp only [F, map_sum]; rfl
  have hpair := ContinuousMap.inner_toLp
    (μ := LambertDigits.Averages.jointTorusHaar (Fin q)) F F
  rw [hLp] at hpair
  have hpair' :
      (∫ x, F x * conj (F x) ∂(haarLaw q : Measure (UnitAddTorus (Fin q)))) =
        (N : ℂ) := hpair.symm.trans hsum
  have hprod : Integrable (fun x => F x * conj (F x))
      (haarLaw q : Measure (UnitAddTorus (Fin q))) :=
    torusContinuous_integrable (haarLaw q)
      ⟨_, F.continuous.mul (Complex.continuous_conj.comp F.continuous)⟩
  simp only [← ContinuousMap.sum_apply]
  change (∫ x, ‖F x‖ ^ 2 ∂(haarLaw q : Measure (UnitAddTorus (Fin q)))) = _
  calc
    _ = (∫ x, F x * conj (F x)
        ∂(haarLaw q : Measure (UnitAddTorus (Fin q)))).re := by
      rw [← integral_complex_re hprod]
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    _ = ((N : ℂ)).re := congrArg Complex.re hpair'
    _ = (N : ℝ) := by simp

theorem fourierOrbitMean_integral_norm_sq_eq_inv {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (k : Fin q → ℤ) (hk : k ≠ 0) (N : ℕ) (hN : 0 < N) :
    (∫ x, ‖fourierOrbitMean A k N x‖ ^ 2
      ∂(haarLaw q : Measure (UnitAddTorus (Fin q)))) = 1 / (N : ℝ) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [fourierOrbitMean, ContinuousMap.smul_apply, ContinuousMap.sum_apply,
    norm_smul, norm_inv, norm_natCast, mul_pow]
  rw [integral_const_mul, fourierSum_integral_norm_sq hA k hk N]
  field_simp [hNr]

theorem fourierOrbitMean_integral_norm_sq_le {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (k : Fin q → ℤ) (hk : k ≠ 0) (N : ℕ) (hN : 0 < N) :
    (∫ x, ‖fourierOrbitMean A k N x‖ ^ 2
      ∂(haarLaw q : Measure (UnitAddTorus (Fin q)))) ≤ 1 / (N : ℝ) :=
  (fourierOrbitMean_integral_norm_sq_eq_inv hA k hk N hN).le

private theorem torusIntegral_lipschitz {q : ℕ}
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q))) :
    LipschitzWith 1 (fun F : C(UnitAddTorus (Fin q), ℂ) =>
      ∫ x, F x ∂(ν : Measure (UnitAddTorus (Fin q)))) := by
  apply LipschitzWith.of_dist_le_mul
  intro F G
  simp only [dist_eq_norm, NNReal.coe_one, one_mul]
  rw [← integral_sub (torusContinuous_integrable ν F) (torusContinuous_integrable ν G)]
  simpa only [ContinuousMap.sub_apply, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const
      (μ := (ν : Measure (UnitAddTorus (Fin q))))
      (Eventually.of_forall (F - G).norm_coe_le_norm)

/-- Density of the existing trigonometric polynomials identifies a
probability measure from its nontrivial Fourier integrals alone. -/
theorem haarLaw_eq_of_fourier_zero {q : ℕ}
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (hν : ∀ k : Fin q → ℤ, k ≠ 0 →
      (∫ x, UnitAddTorus.mFourier k x
        ∂(ν : Measure (UnitAddTorus (Fin q)))) = 0) : ν = haarLaw q := by
  classical
  let S : Submodule ℂ C(UnitAddTorus (Fin q), ℂ) := {
    carrier := {F | (∫ x, F x ∂(ν : Measure (UnitAddTorus (Fin q)))) =
      ∫ x, F x ∂(haarLaw q : Measure (UnitAddTorus (Fin q)))}
    zero_mem' := by simp
    add_mem' := by
      intro F G hF hG
      simp only [ContinuousMap.add_apply, Set.mem_setOf_eq] at *
      rw [integral_add (torusContinuous_integrable ν F) (torusContinuous_integrable ν G),
        integral_add (torusContinuous_integrable (haarLaw q) F)
          (torusContinuous_integrable (haarLaw q) G), hF, hG]
    smul_mem' := by
      intro c F hF
      simp only [ContinuousMap.smul_apply, Set.mem_setOf_eq] at *
      rw [integral_smul, integral_smul, hF] }
  have hclosed : IsClosed (S : Set C(UnitAddTorus (Fin q), ℂ)) :=
    isClosed_eq (torusIntegral_lipschitz ν).continuous
      (torusIntegral_lipschitz (haarLaw q)).continuous
  have hspan : Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin q))) ≤ S := by
    apply Submodule.span_le.mpr
    rintro F ⟨k, rfl⟩
    change (∫ x, UnitAddTorus.mFourier k x ∂(ν : Measure (UnitAddTorus (Fin q)))) =
      ∫ x, UnitAddTorus.mFourier k x ∂(haarLaw q : Measure (UnitAddTorus (Fin q)))
    by_cases hk : k = 0
    · subst k
      simp [UnitAddTorus.mFourier_zero]
    · rw [hν k hk]
      exact ((LambertDigits.Averages.jointTorusHaar_integral_mFourier k).trans
        (if_neg hk)).symm
  have htop : (⊤ : Submodule ℂ C(UnitAddTorus (Fin q), ℂ)) ≤ S := by
    rw [← UnitAddTorus.span_mFourier_closure_eq_top]
    exact Submodule.topologicalClosure_minimal _ hspan hclosed
  have htest (F : C(UnitAddTorus (Fin q), ℂ)) :
      (∫ x, F x ∂(ν : Measure (UnitAddTorus (Fin q)))) =
        ∫ x, F x ∂(haarLaw q : Measure (UnitAddTorus (Fin q))) :=
    htop (by trivial : F ∈ (⊤ : Submodule ℂ C(UnitAddTorus (Fin q), ℂ)))
  have hfinite : ν.toFiniteMeasure = (haarLaw q).toFiniteMeasure := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro F
    apply Complex.ofReal_injective
    simpa only [ContinuousMap.coe_mk, integral_complex_ofReal,
      ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure] using
      htest ⟨fun x => (F x : ℂ), Complex.continuous_ofReal.comp F.continuous⟩
  apply ProbabilityMeasure.toMeasure_injective
  exact congrArg (fun μ : FiniteMeasure (UnitAddTorus (Fin q)) =>
    (μ : Measure (UnitAddTorus (Fin q)))) hfinite

end LambertDigits.Entropy

#print axioms LambertDigits.Entropy.isPisotMatrix_transpose
#print axioms LambertDigits.Entropy.expandingProjection_realMatrixOrbit
#print axioms LambertDigits.Entropy.fourierFrequency_ne_zero
#print axioms LambertDigits.Entropy.fourierFrequency_injective
#print axioms LambertDigits.Entropy.mFourier_integerTorusEndomorphism
#print axioms LambertDigits.Entropy.mFourier_iterate_integerTorusEndomorphism
#print axioms LambertDigits.Entropy.fourierOrbitMean_norm_le_one
#print axioms LambertDigits.Entropy.fourierOrbitMean_integral_haar_eq_zero
#print axioms LambertDigits.Entropy.fourierOrbitMean_integral_invariant
#print axioms LambertDigits.Entropy.fourierOrbitMean_integral_norm_sq_eq_inv
#print axioms LambertDigits.Entropy.haarLaw_eq_of_fourier_zero
