import LambertDigits.Probability.WindowCharacteristic

/-!
# The actual mixed window experiment

First s is chosen with π_s; then, conditional on s, an admissible window
is chosen uniformly and independently of the actual path. The normalized
mass is constructed from these original laws.
-/
noncomputable section
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability

abbrev windowSpace (S : Type*) (r J k : ℕ) := S × (Fin r → Fin J) × path J k

namespace ReadField
variable {S : Type*} [Fintype S] {J k r : ℕ} {kap bw : ℝ}
  (F : ReadField S J k) (W : WindowScheme F r kap bw)

/-- Uniform window selection conditional on s, before observing the field. -/
def windowWeight (u : windowSpace S r J k) : ℝ :=
  if u.2.1 ∈ W.window u.1 then
    (F.π u.1 / ((W.window u.1).card : ℝ)) * F.P u.1 u.2.2 else 0

theorem window_weight_nonneg (u : windowSpace S r J k) :
    0 ≤ F.windowWeight W u := by
  unfold windowWeight
  split_ifs
  · exact mul_nonneg (div_nonneg (F.π_nonneg _) (Nat.cast_nonneg _)) (F.P_nonneg _ _)
  · exact le_rfl

/-- The exact iterated expectation of the joint original experiment. -/
theorem expectation_window_weight (f : windowSpace S r J k → ℝ) :
    expectation (F.windowWeight W) f =
      ∑ s, F.π s * ((∑ w ∈ W.window s,
        expectation (F.P s) (fun x => f (s, w, x))) / (W.window s).card) := by
  unfold expectation
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.sum_prod_type]
  have he (w : Fin r → Fin J) :
      (∑ x : path J k, F.windowWeight W (s, w, x) * f (s, w, x)) =
      if w ∈ W.window s then
        (F.π s / ((W.window s).card : ℝ)) *
          (∑ x : path J k, F.P s x * f (s, w, x)) else 0 := by
    by_cases hw : w ∈ W.window s
    · simp only [windowWeight, hw, if_true]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    · simp [windowWeight, hw]
  simp_rw [he]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
  ring

/-- The joint mass is exactly normalized whenever every window alphabet is nonempty. -/
theorem window_weight_sum (hJ : 0 < J) (hkap : 0 < kap) :
    ∑ u, F.windowWeight W u = 1 := by
  have h := F.expectation_window_weight W (fun _ => 1)
  simp only [expectation, mul_one, F.P_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [h]
  calc
    _ = ∑ s, F.π s := by
      apply Finset.sum_congr rfl
      intro s _
      rw [div_self (F.window_card_pos W hJ hkap s).ne', mul_one]
    _ = 1 := F.π_sum

def windowLaw (hJ : 0 < J) (hkap : 0 < kap) : Law (windowSpace S r J k) :=
  ⟨F.windowWeight W, F.window_weight_nonneg W, F.window_weight_sum W hJ hkap⟩

/-- The complex version of the same iterated expectation identity. -/
theorem expectation_c_window_weight (f : windowSpace S r J k → ℂ) :
    LambertDigits.Probability.expectationC (F.windowWeight W) f =
      ∑ s, (F.π s : ℂ) * ((∑ w ∈ W.window s,
        F.expectationC s (fun x => f (s, w, x))) / (((W.window s).card : ℝ) : ℂ)) := by
  apply Complex.ext
  · rw [LambertDigits.Probability.expectation_c_re]
    simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero, Complex.div_ofReal_re, ReadField.expectationC,
      expectation, LambertDigits.Probability.expectationC] using
      F.expectation_window_weight W (fun u => (f u).re)
  · rw [LambertDigits.Probability.expectation_c_im]
    simpa only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, zero_add, add_zero, Complex.div_ofReal_im, ReadField.expectationC,
      expectation, LambertDigits.Probability.expectationC] using
      F.expectation_window_weight W (fun u => (f u).im)

/-- The characteristic function of the actually mixed window-count vector. -/
def windowMixedChar (theta : Fin r → ℝ) : ℂ :=
  LambertDigits.Probability.expectationC (F.windowWeight W) (fun u =>
    Complex.exp (Complex.I * ∑ j, (theta j : ℂ) * (N u.2.2 (u.2.1 j) : ℂ)))

theorem window_mixed_char_eq (theta : Fin r → ℝ) :
    F.windowMixedChar W theta =
      ∑ s, (F.π s : ℂ) * ((∑ w ∈ W.window s, F.windowChar s w theta) /
        (((W.window s).card : ℝ) : ℂ)) :=
  F.expectation_c_window_weight W _

theorem window_expectation_c_const (s : S) (z : ℂ) :
    F.expectationC s (fun _ => z) = z :=
  LambertDigits.Probability.expectation_c_constant (F.P s) (F.P_sum s) z

/-- Conditioning on s and the window chosen in advance preserves the characteristic function. -/
theorem window_mixed_char_conditional (theta : Fin r → ℝ) :
    F.windowMixedChar W theta =
      LambertDigits.Probability.expectationC (F.windowWeight W) (fun u => F.windowChar u.1 u.2.1 theta) := by
  rw [F.window_mixed_char_eq W theta, F.expectation_c_window_weight W]
  simp only [F.window_expectation_c_const]

/-- The modulus before window and initial averaging controls the modulus
of the full mixed characteristic function. -/
theorem window_mixed_char_error_le (hJ : 0 < J) (hkap : 0 < kap)
    (lam : S → Fin J → ℝ) (theta : Fin r → ℝ) (z : ℂ)
    (hz : ∀ s w, w ∈ W.window s → F.poissonKernel s w lam theta = z) :
    ‖F.windowMixedChar W theta - z‖ ≤ F.windowError W lam theta := by
  have he : F.windowMixedChar W theta - z =
      LambertDigits.Probability.expectationC (F.windowWeight W)
        (fun u => F.windowChar u.1 u.2.1 theta - z) := by
    rw [LambertDigits.Probability.expectation_c_sub, ← F.window_mixed_char_conditional W theta,
      LambertDigits.Probability.expectation_c_constant _ (F.window_weight_sum W hJ hkap) z]
  rw [he]
  apply (norm_expectation_c_le (F.window_weight_nonneg W) _).trans
  rw [F.expectation_window_weight W]
  unfold windowError
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro s _
  congr 2
  apply Finset.sum_congr rfl
  intro w hw
  rw [hz s w hw]
  change expectation (F.P s) (fun _ => ‖F.windowChar s w theta - z‖) = _
  simpa only [ReadField.law] using expectation_constant (F.law s) ‖F.windowChar s w theta - z‖

#print axioms window_weight_sum
#print axioms window_mixed_char_error_le
end ReadField
end LambertDigits.Probability
