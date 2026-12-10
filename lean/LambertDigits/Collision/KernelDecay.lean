import LambertDigits.Collision.KernelPoisson

noncomputable section
open MeasureTheory FourierTransform Filter
open scoped Topology FourierTransform SchwartzMap ContDiff
/-!
# Uniform decay bounds for the actual kernel

All constants are chosen for the fixed
Schwartz function at scale 1 and are independent of L.
-/

namespace LambertDigits.Collision

theorem schwartz_polynomial_decay (f : 𝓢(ℝ, ℂ)) (k n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
      ‖iteratedDeriv n f x‖ ≤ C / (1 + |x|) ^ k := by
  obtain ⟨C₀, hC₀, h₀⟩ := f.decay 0 n
  obtain ⟨Cₖ, hCₖ, hₖ⟩ := f.decay k n
  refine ⟨2 ^ k * (C₀ + Cₖ), by positivity, ?_⟩
  intro x
  have h0 : ‖iteratedDeriv n f x‖ ≤ C₀ := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using h₀ x
  have hk : |x| ^ k * ‖iteratedDeriv n f x‖ ≤ Cₖ := by
    simpa only [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hₖ x
  apply (le_div_iff₀ (pow_pos (by positivity : 0 < 1 + |x|) k)).mpr
  rw [mul_comm]
  by_cases hx : |x| ≤ 1
  · have hp : (1 + |x|) ^ k ≤ (2 : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    calc
      _ ≤ 2 ^ k * C₀ := mul_le_mul hp h0 (norm_nonneg _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have hx' : 1 ≤ |x| := (lt_of_not_ge hx).le
    have hp : (1 + |x|) ^ k ≤ (2 * |x|) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    calc
      _ ≤ (2 * |x|) ^ k * ‖iteratedDeriv n f x‖ :=
        mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      _ = 2 ^ k * (|x| ^ k * ‖iteratedDeriv n f x‖) := by rw [mul_pow]; ring
      _ ≤ 2 ^ k * Cₖ := mul_le_mul_of_nonneg_left hk (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem kernel_contDiff {L : ℝ} (hL : L ≠ 0) : ContDiff ℝ ∞ (kernel L) := by
  have hf : (kernelSchwartz L hL : ℝ → ℂ) = kernel L :=
    funext (kernelSchwartz_apply L hL)
  rw [← hf]
  exact (kernelSchwartz L hL).smooth ⊤

theorem kernel_polynomial_decay (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 < L → ∀ x : ℝ,
      ‖kernel L x‖ ≤ (C / L) / (1 + |x| / L) ^ k := by
  obtain ⟨C, hC, h⟩ := schwartz_polynomial_decay (kernelSchwartz 1 one_ne_zero) k 0
  refine ⟨C, hC, ?_⟩
  intro L hL x
  have hx : |x / L| = |x| / L := by rw [abs_div, abs_of_pos hL]
  have hb : ‖kernel 1 (x / L)‖ ≤ C / (1 + |x / L|) ^ k := by
    simpa only [iteratedDeriv_zero, kernelSchwartz_apply] using h (x / L)
  rw [kernel_scaling hL, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hL]
  calc
    _ ≤ L⁻¹ * (C / (1 + |x / L|) ^ k) :=
      mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hL.le)
    _ = (C / L) / (1 + |x| / L) ^ k := by rw [hx]; ring

theorem deriv_kernel_scaling {L : ℝ} (hL : 0 < L) (x : ℝ) :
    deriv (kernel L) x = ((L : ℂ)⁻¹) ^ 2 * deriv (kernel 1) (x / L) := by
  have hf : HasDerivAt (kernel 1) (deriv (kernel 1) (x / L)) (x / L) :=
    ((kernel_contDiff one_ne_zero).differentiable (by simp)).differentiableAt.hasDerivAt
  have hg : HasDerivAt (fun v : ℝ => v / L) (1 / L) x := by
    simpa using (hasDerivAt_id x).div_const L
  have hh := (hf.scomp x hg).const_mul (L : ℂ)⁻¹
  have he : (fun v => (L : ℂ)⁻¹ * kernel 1 (v / L)) = kernel L :=
    funext (fun v => (kernel_scaling hL v).symm)
  simp only [Function.comp_apply] at hh
  rw [he] at hh
  simpa only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_inv, one_div, pow_two, mul_assoc] using hh.deriv

theorem kernel_deriv_polynomial_decay (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 < L → ∀ x : ℝ,
      ‖deriv (kernel L) x‖ ≤ (C / L ^ 2) / (1 + |x| / L) ^ k := by
  obtain ⟨C, hC, h⟩ := schwartz_polynomial_decay (kernelSchwartz 1 one_ne_zero) k 1
  have hf : (kernelSchwartz 1 one_ne_zero : ℝ → ℂ) = kernel 1 :=
    funext (kernelSchwartz_apply 1 one_ne_zero)
  rw [hf] at h
  simp only [iteratedDeriv_one] at h
  refine ⟨C, hC, ?_⟩
  intro L hL x
  have hx : |x / L| = |x| / L := by rw [abs_div, abs_of_pos hL]
  rw [deriv_kernel_scaling hL, norm_mul, norm_pow, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hL]
  calc
    _ ≤ (L⁻¹) ^ 2 * (C / (1 + |x / L|) ^ k) :=
      mul_le_mul_of_nonneg_left (h (x / L)) (by positivity)
    _ = (C / L ^ 2) / (1 + |x| / L) ^ k := by
      rw [hx]
      simp only [div_eq_mul_inv, inv_pow]
      ring

theorem kernel_uniform_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 < L → ∀ x : ℝ, ‖kernel L x‖ ≤ C / L := by
  simpa only [pow_zero, div_one] using kernel_polynomial_decay 0

theorem kernel_deriv_uniform_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 < L → ∀ x : ℝ,
      ‖deriv (kernel L) x‖ ≤ C / L ^ 2 := by
  simpa only [pow_zero, div_one] using kernel_deriv_polynomial_decay 0

#print axioms kernel_polynomial_decay
#print axioms kernel_deriv_polynomial_decay
#print axioms kernel_uniform_bound

end LambertDigits.Collision
