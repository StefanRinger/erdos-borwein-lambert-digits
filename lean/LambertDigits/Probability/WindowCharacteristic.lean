import LambertDigits.Probability.WindowAdapter
import LambertDigits.Probability.EndpointConditional
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Complex increments of the window adapter

Every admissible site hits at most one window cell. Exactly this
assumption identifies the characteristic product with the counts.
The conditional increments use the actual rates under P_s.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Probability

/-- The Fourier coefficient of a single hit event. -/
def windowCoeff {r : ℕ} (theta : Fin r → ℝ) (j : Fin r) : ℂ :=
  Complex.exp (Complex.I * (theta j : ℂ)) - 1

theorem window_coeff_norm_le {r : ℕ} (theta : Fin r → ℝ) (j : Fin r) :
    ‖windowCoeff theta j‖ ≤ 2 := by
  have h := norm_sub_le (Complex.exp (Complex.I * (theta j : ℂ))) 1
  norm_num [windowCoeff, Complex.norm_exp, Complex.mul_re] at h ⊢
  exact h

namespace ReadField
variable {S : Type*} [Fintype S] {J k : ℕ} (F : ReadField S J k)

/-- The actual complex site increment. -/
def windowGamma (_F : ReadField S J k) {r : ℕ} (w : Fin r → Fin J)
    (theta : Fin r → ℝ) (i : Fin k) (x : path J k) : ℂ :=
  ∑ j, windowCoeff theta j * (hits x i (w j) : ℂ)

/-- The predictable conditional site increment. -/
def windowAlpha {r : ℕ} (s : S) (w : Fin r → Fin J)
    (theta : Fin r → ℝ) (i : Fin k) (x : path J k) : ℂ :=
  ∑ j, windowCoeff theta j * (F.p s i x (w j) : ℂ)

/-- The exponent of the product Poisson kernel, fixed in advance. -/
def windowExponent (_F : ReadField S J k) {r : ℕ} (s : S) (w : Fin r → Fin J)
    (lam : S → Fin J → ℝ) (theta : Fin r → ℝ) : ℂ :=
  ∑ j, (lam s (w j) : ℂ) * windowCoeff theta j

theorem window_gamma_adapted {r : ℕ} (w : Fin r → Fin J)
    (theta : Fin r → ℝ) (i : Fin k) :
    predictable (i.val + 1) (F.windowGamma w theta i) := by
  intro x y hxy
  unfold windowGamma
  apply Finset.sum_congr rfl
  intro j _
  have hh : hits x i (w j) = hits y i (w j) := hits_adapted i (w j) x y hxy
  rw [hh]

theorem window_alpha_predictable {r : ℕ} (s : S) (w : Fin r → Fin J)
    (theta : Fin r → ℝ) (i : Fin k) :
    predictable i.val (F.windowAlpha s w theta i) := by
  intro x y hxy
  unfold windowAlpha
  apply Finset.sum_congr rfl
  intro j _
  have hp : F.p s i x (w j) = F.p s i y (w j) := F.p_predictable s i (w j) x y hxy
  rw [hp]

/-- The complex conditional expectation is exactly the sum of conditional hits. -/
theorem window_alpha_conditional {r : ℕ} (s : S) (w : Fin r → Fin J)
    (theta : Fin r → ℝ) (i : Fin k) (x : path J k) (hx : F.P s x ≠ 0) :
    conditionalExpectationC (F.P s) i.val (F.windowGamma w theta i) x =
      F.windowAlpha s w theta i x := by
  have hcond := conditional_expectation_c_row (F.q s) i
    (fun _ z => ∑ j, windowCoeff theta j * (if w j ∈ z then (1 : ℂ) else 0))
    (fun z => predictable.constant i.val _)
    (prefix_mass_pos (F.P_nonneg s) i.val hx).ne'
  have hgamma : (fun y : path J k => ∑ j,
      windowCoeff theta j * (if w j ∈ y i then (1 : ℂ) else 0)) =
      F.windowGamma w theta i := by
    funext y
    unfold windowGamma
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : w j ∈ y i <;> simp [hits, hj]
  rw [hgamma] at hcond
  rw [hcond]
  unfold windowAlpha p ReadField.w
  simp only [Finset.mul_sum, Complex.ofReal_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : w j ∈ z <;> simp [hz]
  ring

/-- One-site exclusivity gives the exact exponential factor on a supported path. -/
theorem window_gamma_factor {r : ℕ} {kappa bw : ℝ}
    (W : WindowScheme F r kappa bw) (s : S) (w : Fin r → Fin J)
    (hw : w ∈ W.window s) (theta : Fin r → ℝ) (i : Fin k)
    (x : path J k) (hx : F.P s x ≠ 0) :
    1 + F.windowGamma w theta i x =
      Complex.exp (Complex.I * ∑ j, (theta j : ℂ) * (hits x i (w j) : ℂ)) := by
  have hc := W.singleHits s i (x i) (F.pAdmissible s x hx i) w hw
  by_cases hex : ∃ j, w j ∈ x i
  · obtain ⟨j₀, hj₀⟩ := hex
    have hrest (j : Fin r) (hj : j ≠ j₀) : w j ∉ x i := by
      intro hjmem
      exact hj (Finset.card_le_one.mp hc j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjmem⟩) j₀
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩))
    have hsum (f : Fin r → ℂ) :
        (∑ j, f j * (hits x i (w j) : ℂ)) = f j₀ := by
      rw [Finset.sum_eq_single j₀]
      · simp [hits, hj₀]
      · intro j _ hj
        simp [hits, hrest j hj]
      · simp
    rw [windowGamma, hsum, hsum]
    simp [windowCoeff]
  · have hrest : ∀ j, w j ∉ x i := by simpa only [not_exists] using hex
    simp [windowGamma, hits, hrest]

theorem window_gamma_norm_one {r : ℕ} {kappa bw : ℝ}
    (W : WindowScheme F r kappa bw) (s : S) (w : Fin r → Fin J)
    (hw : w ∈ W.window s) (theta : Fin r → ℝ) (i : Fin k)
    (x : path J k) (hx : F.P s x ≠ 0) :
    ‖1 + F.windowGamma w theta i x‖ = 1 := by
  rw [F.window_gamma_factor W s w hw theta i x hx, Complex.norm_exp]
  simp [Complex.mul_re]

/-- The product of site factors is the characteristic function of the counts. -/
theorem window_gamma_product {r : ℕ} {kappa bw : ℝ}
    (W : WindowScheme F r kappa bw) (s : S) (w : Fin r → Fin J)
    (hw : w ∈ W.window s) (theta : Fin r → ℝ)
    (x : path J k) (hx : F.P s x ≠ 0) :
    (∏ i, (1 + F.windowGamma w theta i x)) =
      Complex.exp (Complex.I * ∑ j, (theta j : ℂ) * (N x (w j) : ℂ)) := by
  calc
    _ = ∏ i, Complex.exp (Complex.I * ∑ j,
        (theta j : ℂ) * (hits x i (w j) : ℂ)) := by
      apply Finset.prod_congr rfl
      intro i _
      exact F.window_gamma_factor W s w hw theta i x hx
    _ = Complex.exp (∑ i, Complex.I * ∑ j,
        (theta j : ℂ) * (hits x i (w j) : ℂ)) := (Complex.exp_sum _ _).symm
    _ = _ := by
      congr 1
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      simp only [N, Complex.ofReal_sum, Finset.mul_sum]

/-- The endpoint product under P_s is the requested characteristic function. -/
theorem window_char_eq_expectation_c_product {r : ℕ} {kappa bw : ℝ}
    (W : WindowScheme F r kappa bw) (s : S) (w : Fin r → Fin J)
    (hw : w ∈ W.window s) (theta : Fin r → ℝ) :
    F.windowChar s w theta =
      LambertDigits.Probability.expectationC (F.P s) (fun x => ∏ i, (1 + F.windowGamma w theta i x)) := by
  apply expectation_c_congr_support
  intro x hx
  exact (F.window_gamma_product W s w hw theta x hx).symm

/-- Uniform coefficient bound, retaining the actual conditional rates. -/
theorem window_alpha_norm_le {r : ℕ} (s : S) (w : Fin r → Fin J)
    (theta : Fin r → ℝ) (i : Fin k) (x : path J k) :
    ‖F.windowAlpha s w theta i x‖ ≤ 2 * ∑ j, F.p s i x (w j) := by
  calc
    _ ≤ ∑ j, ‖windowCoeff theta j * (F.p s i x (w j) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ j, 2 * F.p s i x (w j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (F.p_nonneg s i x (w j))]
      exact mul_le_mul_of_nonneg_right (window_coeff_norm_le theta j) (F.p_nonneg s i x (w j))
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- The square sum used by F6 is controlled by r times the true rate square sum. -/
theorem window_alpha_norm_square_le {r : ℕ} (s : S) (w : Fin r → Fin J)
    (theta : Fin r → ℝ) (i : Fin k) (x : path J k) :
    ‖F.windowAlpha s w theta i x‖ ^ 2 ≤
      4 * (r : ℝ) * ∑ j, (F.p s i x (w j)) ^ 2 := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin r))
    (fun _ => (1 : ℝ)) (fun j => F.p s i x (w j))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hc
  have hn := F.window_alpha_norm_le s w theta i x
  have hpn : 0 ≤ ∑ j, F.p s i x (w j) := Finset.sum_nonneg fun j _ => F.p_nonneg s i x (w j)
  nlinarith [norm_nonneg (F.windowAlpha s w theta i x)]

end ReadField
end LambertDigits.Probability
