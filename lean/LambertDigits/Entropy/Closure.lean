import LambertDigits.Entropy.Assumptions
import LambertDigits.Entropy.StripEntropy
import LambertDigits.Entropy.StripFourier
import LambertDigits.Entropy.ObservationIntegration

/-!
# Full averaged block entropy forces Haar measure

All three limit steps have separate parameters: strip resolution r,
Fourier window N and positive test scaling lam. Neither KS entropy
nor a theorem about measures of maximal entropy is assumed.
-/

noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Finset Filter MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical Topology

namespace LambertDigits.Entropy

variable {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}

theorem finiteObservationMass_stripLabel
    (D : PisotSpectralData A β) (hβ : 1 < β)
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q))) (r : ℕ) (t : UnitAddTorus (Fin q)) :
    finiteObservationMass ν (stripLabel D hβ r t) =
      translatedObservationMass ν (stripLabel D hβ r 0) t := by
  funext a
  unfold finiteObservationMass translatedObservationMass
  congr 1
  ext x
  change stripLabel D hβ r t x = a ↔ stripLabel D hβ r 0 (x - t) = a
  rw [stripLabel_sub]

theorem finiteObservationMass_haar_stripLabel
    (D : PisotSpectralData A β) (hβ : 1 < β) (r : ℕ) (t : UnitAddTorus (Fin q)) :
    finiteObservationMass (haarLaw q) (stripLabel D hβ r t) =
      haarObservationMass (stripLabel D hβ r 0) := by
  rw [finiteObservationMass_stripLabel]
  funext a
  exact translatedObservationMass_haar _ (measurable_stripLabel_point D hβ r 0) t a

/-- The finite variational inequality is applied at every admissible
shift. Zero-reference cells are excluded in the statement. -/
theorem fourier_integral_le_translatedStripRelativeEntropy
    (hA : IsPisotMatrix A β) (D : PisotSpectralData A β)
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (hν : MeasurePreserving (integerTorusEndomorphism A)
      (ν : Measure (UnitAddTorus (Fin q))) (ν : Measure (UnitAddTorus (Fin q))))
    (k : Fin q → ℤ) (hk : k ≠ 0) (c : ℂ) (hc : ‖c‖ ≤ 1)
    (r N : ℕ) (hN : 0 < N) (t : UnitAddTorus (Fin q))
    (hac : ∀ a, translatedObservationMass ν (stripLabel D hA.1 r 0) t a ≠ 0 →
      haarObservationMass (stripLabel D hA.1 r 0) a ≠ 0)
    (lam : ℝ) (hLam : 0 ≤ lam) :
    lam * (c * ∫ x, UnitAddTorus.mFourier k x
      ∂(ν : Measure (UnitAddTorus (Fin q)))).re ≤
      finiteRelativeEntropyNat (translatedObservationMass ν (stripLabel D hA.1 r 0) t)
        (haarObservationMass (stripLabel D hA.1 r 0)) +
      2 * lam * stripFourierError D k r N +
      (lam ^ 2 * Real.exp lam) * (1 / (N : ℝ) + 2 * stripFourierError D k r N) := by
  have hac' : ∀ a, finiteObservationMass ν (stripLabel D hA.1 r t) a ≠ 0 →
      finiteObservationMass (haarLaw q) (stripLabel D hA.1 r t) a ≠ 0 := by
    intro a ha
    have hp := congrFun (finiteObservationMass_stripLabel D hA.1 ν r t) a
    have hq := congrFun (finiteObservationMass_haar_stripLabel D hA.1 r t) a
    rw [hp] at ha
    rw [hq]
    exact hac a ha
  have hh := finite_observation_gibbs_transport ν (haarLaw q)
    (stripLabel D hA.1 r t) (measurable_stripLabel_point D hA.1 r t)
    (realFourierOrbitMean A k c N) (realFourierOrbitMean A k c N).continuous.measurable
    (realFourierOrbitMean_abs_le_one A k c hc N)
    (stripFourierTest D hA.1 k c r N t)
    (stripFourierTest_abs_le_one D hA.1 k c hc r N t)
    (stripFourierError D k r N) (stripFourierTest_approx D hA.1 k c hc r N hN t)
    (realFourierOrbitMean_integral_haar_eq_zero hA k hk c N)
    (1 / (N : ℝ)) (realFourierOrbitMean_integral_sq_le hA k hk c hc N hN)
    hac' lam hLam
  rw [realFourierOrbitMean_integral_invariant A ν hν k c N hN,
    finiteObservationMass_haar_stripLabel, finiteObservationMass_stripLabel] at hh
  exact hh

/-- After Haar averaging, only the uniformly bounded mean relative
entropy remains. No measurable representative-selection theorem is needed. -/
theorem fourier_integral_le_of_bounded_translatedStripRelativeEntropy
    (hA : IsPisotMatrix A β) (D : PisotSpectralData A β)
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (hν : MeasurePreserving (integerTorusEndomorphism A)
      (ν : Measure (UnitAddTorus (Fin q))) (ν : Measure (UnitAddTorus (Fin q))))
    (C : ℝ)
    (hC : ∀ r : ℕ, 1 ≤ r →
      (∫ t, finiteRelativeEntropyNat (translatedObservationMass ν (stripLabel D hA.1 r 0) t)
        (haarObservationMass (stripLabel D hA.1 r 0))
        ∂(haarLaw q : Measure (UnitAddTorus (Fin q)))) ≤ C)
    (k : Fin q → ℤ) (hk : k ≠ 0) (c : ℂ) (hc : ‖c‖ ≤ 1)
    (r : ℕ) (hr : 1 ≤ r) (N : ℕ) (hN : 1 ≤ N) (lam : ℝ) (hLam : 0 < lam) :
    lam * (c * ∫ x, UnitAddTorus.mFourier k x
      ∂(ν : Measure (UnitAddTorus (Fin q)))).re ≤
      C + 2 * lam * stripFourierError D k r N +
      (lam ^ 2 * Real.exp lam) * (1 / (N : ℝ) + 2 * stripFourierError D k r N) := by
  let m : Measure (UnitAddTorus (Fin q)) := haarLaw q
  let E : ℝ := 2 * lam * stripFourierError D k r N +
    (lam ^ 2 * Real.exp lam) * (1 / (N : ℝ) + 2 * stripFourierError D k r N)
  let K : UnitAddTorus (Fin q) → ℝ := fun t =>
    finiteRelativeEntropyNat (translatedObservationMass ν (stripLabel D hA.1 r 0) t)
      (haarObservationMass (stripLabel D hA.1 r 0))
  have hKi : Integrable K m := integrable_translatedRelativeEntropy ν
    (stripLabel D hA.1 r 0) (measurable_stripLabel_point D hA.1 r 0)
  have hpoint : ∀ᵐ t ∂m, lam * (c * ∫ x, UnitAddTorus.mFourier k x
      ∂(ν : Measure (UnitAddTorus (Fin q)))).re ≤ K t + E := by
    filter_upwards [ae_translatedObservationMass_support ν (stripLabel D hA.1 r 0)
      (measurable_stripLabel_point D hA.1 r 0)] with t ht
    have hh := fourier_integral_le_translatedStripRelativeEntropy hA D ν hν k hk c hc
      r N (lt_of_lt_of_le Nat.zero_lt_one hN) t ht lam hLam.le
    dsimp [K, E]
    linarith
  have hh := integral_mono_ae
    (integrable_const (μ := m) (lam * (c * ∫ x, UnitAddTorus.mFourier k x
      ∂(ν : Measure (UnitAddTorus (Fin q)))).re))
    (hKi.add (integrable_const E)) hpoint
  simp only [Pi.add_apply] at hh
  rw [integral_add hKi (integrable_const E)] at hh
  have hbound : lam * (c * ∫ x, UnitAddTorus.mFourier k x
      ∂(ν : Measure (UnitAddTorus (Fin q)))).re ≤ (∫ t, K t ∂m) + E := by
    simpa [m] using hh
  have hKC : (∫ t, K t ∂m) ≤ C := hC r hr
  dsimp [E] at hbound
  linarith

/-- The direct completed contract: full averaged block entropy at just
one cube width identifies the invariant law with Haar measure. -/
theorem mme_flat : mmeFlat := by
  intro q A β hA J hJ ν hν hfull
  obtain ⟨D⟩ := hA.exists_spectralData
  have hfull' (r : ℕ) (hr : 1 ≤ r) :
      (r : ℝ) * Real.logb 2 β ≤ averagedCubeBlockEntropy A J hJ ν r := by
    have hrpos : (0 : ℝ) < r := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
    simpa only [mul_comm] using (le_div_iff₀ hrpos).mp (hfull r hr)
  obtain ⟨C, _hC0, hC⟩ := bounded_translatedStripRelativeEntropy D hA.1 J hJ ν hfull'
  apply haarLaw_eq_of_fourier_zero ν
  intro k hk
  apply complex_eq_zero_of_real_mul_le
  intro c hc
  apply real_le_zero_of_two_scale_error
    ((c * ∫ x, UnitAddTorus.mFourier k x
      ∂(ν : Measure (UnitAddTorus (Fin q)))).re) C
    (fourierLipschitzConstant k * D.bound / (1 - D.rho))
    (fun r => (β ^ r)⁻¹)
    (fun N => fourierLipschitzConstant k * β ^ N * ‖D.eigenvector‖)
  · exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hA.1)
  · intro r hr N hN lam hLam
    exact fourier_integral_le_of_bounded_translatedStripRelativeEntropy hA D ν hν C hC
      k hk c hc r hr N hN lam hLam

end LambertDigits.Entropy

#print axioms LambertDigits.Entropy.fourier_integral_le_translatedStripRelativeEntropy
#print axioms LambertDigits.Entropy.fourier_integral_le_of_bounded_translatedStripRelativeEntropy
#print axioms LambertDigits.Entropy.mme_flat
