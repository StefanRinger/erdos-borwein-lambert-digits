import LambertDigits.Collision.Truncation
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The actual low frequency kernel and its Poisson sum

The cutoff is exactly the function `eta` from the cutoff module.
The inverse Fourier transform uses the positive exponent.
In particular, the prefactor `1/L` is not lost under scaling.
-/

noncomputable section
open MeasureTheory FourierTransform Filter
open scoped Topology FourierTransform SchwartzMap RealInnerProductSpace ContDiff

namespace LambertDigits.Collision

/-- The complex cutoff at the fixed outer scale `L`. -/
def frequencyCutoff (L v : ℝ) : ℂ := (eta (L * v) : ℂ)

/-- The kernel of the paper, with positive Fourier exponent. -/
def kernel (L x : ℝ) : ℂ := 𝓕⁻ (frequencyCutoff L) x

theorem frequencyCutoff_contDiff (L : ℝ) : ContDiff ℝ ∞ (frequencyCutoff L) :=
  Complex.ofRealCLM.contDiff.comp
    (eta_contDiff.comp (contDiff_const.mul contDiff_id))

theorem frequencyCutoff_hasCompactSupport {L : ℝ} (hL : L ≠ 0) :
    HasCompactSupport (frequencyCutoff L) := by
  have hs' : HasCompactSupport (fun v : ℝ => eta (L • v)) :=
    eta_hasCompactSupport.comp_smul (c := L) hL
  have hs : HasCompactSupport (fun v : ℝ => eta (L * v)) := by
    simpa only [smul_eq_mul] using hs'
  exact hs.comp_left (g := fun z : ℝ => (z : ℂ)) (by simp)

def cutoffSchwartz (L : ℝ) (hL : L ≠ 0) : 𝓢(ℝ, ℂ) :=
  (frequencyCutoff_hasCompactSupport hL).toSchwartzMap (frequencyCutoff_contDiff L)

@[simp] theorem cutoffSchwartz_apply (L : ℝ) (hL : L ≠ 0) (v : ℝ) :
    cutoffSchwartz L hL v = frequencyCutoff L v := rfl

def kernelSchwartz (L : ℝ) (hL : L ≠ 0) : 𝓢(ℝ, ℂ) := 𝓕⁻ (cutoffSchwartz L hL)

@[simp] theorem kernelSchwartz_apply (L : ℝ) (hL : L ≠ 0) (x : ℝ) :
    kernelSchwartz L hL x = kernel L x := by
  change (𝓕⁻ (cutoffSchwartz L hL)) x = _
  rw [SchwartzMap.fourierInv_coe]
  rfl

theorem kernel_eq_integral (L x : ℝ) :
    kernel L x = ∫ v : ℝ, (eta (L * v) : ℂ) * ePhase (v * x) := by
  rw [kernel, Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards [] with v
  simp only [frequencyCutoff, ePhase, Real.inner_apply, smul_eq_mul]
  exact mul_comm _ _

/-- At every sufficiently large scale, the full Fourier kernel is exactly
the integral over the centered frequency interval used in the paper. -/
theorem kernel_eq_setIntegral {L : ℝ} (hL : 4 ≤ L) (x : ℝ) :
    kernel L x = ∫ v in Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ),
      (eta (L * v) : ℂ) * ePhase (v * x) := by
  rw [kernel_eq_integral, ← setIntegral_univ]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    MeasurableSet.univ (Set.subset_univ _)
  intro v hv
  have hvabs : (1 / 2 : ℝ) ≤ |v| := by
    by_contra h
    exact hv.2 (abs_le.mp (lt_of_not_ge h).le)
  have hprod : 2 ≤ |L * v| := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ L)]
    nlinarith
  simp only [eta_eq_zero hprod, Complex.ofReal_zero, zero_mul]

theorem frequencyCutoff_even (L v : ℝ) :
    frequencyCutoff L (-v) = frequencyCutoff L v := by
  simp only [frequencyCutoff, mul_neg, eta_even]

theorem kernel_eq_fourier (L x : ℝ) : kernel L x = 𝓕 (frequencyCutoff L) x := by
  rw [kernel, Real.fourierInv_eq_fourier_comp_neg]
  simp only [frequencyCutoff_even]

theorem kernel_even (L x : ℝ) : kernel L (-x) = kernel L x := by
  rw [kernel, Real.fourierInv_eq_fourier_neg, neg_neg, kernel_eq_fourier]

/-- The crucial scaling with prefactor `1/L`. -/
theorem kernel_scaling {L : ℝ} (hL : 0 < L) (x : ℝ) :
    kernel L x = (L : ℂ)⁻¹ * kernel 1 (x / L) := by
  rw [kernel_eq_integral, kernel_eq_integral]
  let g : ℝ → ℂ := fun v => (eta v : ℂ) * ePhase (v * (x / L))
  have he (v : ℝ) : (eta (L * v) : ℂ) * ePhase (v * x) = g (L * v) := by
    dsimp [g]
    have hv : (L * v) * (x / L) = v * x := by
      rw [div_eq_mul_inv]
      calc
        (L * v) * (x * L⁻¹) = (L * L⁻¹) * (v * x) := by ring
        _ = v * x := by rw [mul_inv_cancel₀ hL.ne', one_mul]
    rw [hv]
  simp_rw [he]
  rw [Measure.integral_comp_mul_left]
  simp only [abs_of_pos (inv_pos.mpr hL), one_mul]
  change (L⁻¹ : ℝ) • (∫ v : ℝ, g v) = _
  simp only [Complex.real_smul, Complex.ofReal_inv, g]

/-- The Fourier transform of the kernel vanishes at all nonzero integer
frequencies whenever `L ≥ 2`. -/
theorem frequencyCutoff_int_eq_zero {L : ℝ} (hL : 2 ≤ L) {n : ℤ} (hn : n ≠ 0) :
    frequencyCutoff L n = 0 := by
  have hn' : (1 : ℝ) ≤ |(n : ℝ)| := by
    exact_mod_cast Int.one_le_abs hn
  have hLn : 2 ≤ |L * (n : ℝ)| := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ L)]
    nlinarith
  simp only [frequencyCutoff, eta_eq_zero hLn, Complex.ofReal_zero]

/-- The Poisson summation formula for the lattice of spacing `1`.
The equality holds for every real center, without an exceptional event. -/
theorem kernel_poisson_one {L : ℝ} (hL : 2 ≤ L) (x : ℝ) :
    (∑' n : ℤ, kernel L (x + n)) = 1 := by
  have hL0 : L ≠ 0 := by linarith
  have hs := SchwartzMap.tsum_eq_tsum_fourier (kernelSchwartz L hL0) x
  have hF : 𝓕 (kernelSchwartz L hL0) = cutoffSchwartz L hL0 := by
    exact FourierTransform.fourier_fourierInv_eq _
  rw [hF] at hs
  simp only [kernelSchwartz_apply, cutoffSchwartz_apply] at hs
  rw [hs, tsum_eq_single (0 : ℤ)]
  · simp [frequencyCutoff]
  · intro n hn
    rw [frequencyCutoff_int_eq_zero hL hn, zero_mul]

#print axioms kernel_scaling
#print axioms kernel_poisson_one
#print axioms kernel_eq_setIntegral

end LambertDigits.Collision
