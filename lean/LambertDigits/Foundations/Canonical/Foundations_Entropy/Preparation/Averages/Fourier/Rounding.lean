import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.Basic
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Codes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Exact code transport after rounding the real phase

Proposition uses a real phase `A=S+τ` and a grid-valued dither `k/M`.
Rounding `M*A` before finite Fourier inversion is legitimate because the digit code
is exactly a box function of `(floor(M*A)+k) mod M` when `M=q*s₀`.
-/

namespace LambertDigits.Averages

/-- Division by a positive factor commutes with reduction modulo its positive multiple. -/
theorem ediv_emod_mul_eq (x : ℤ) {q s : ℤ} (hq : 0 < q) (hs : 0 < s) :
    x / q % s = (x % (q * s)) / q := by
  have hm : 0 < q * s := mul_pos hq hs
  have hr0 : 0 ≤ x % (q * s) := Int.emod_nonneg _ hm.ne'
  have hrlt := Int.emod_lt_of_pos x hm
  have hd0 : 0 ≤ (x % (q * s)) / q := Int.ediv_nonneg hr0 hq.le
  have hdlt : (x % (q * s)) / q < s :=
    (Int.ediv_lt_iff_lt_mul hq).mpr (by simpa [mul_comm] using hrlt)
  have hdiv : x / q = (x % (q * s)) / q + (x / (q * s)) * s := by
    have hdecomp : x = x % (q * s) + ((x / (q * s)) * s) * q := by
      have h := Int.emod_add_mul_ediv x (q * s)
      nlinarith only [h]
    conv_lhs => rw [hdecomp]
    exact Int.add_mul_ediv_right _ _ hq.ne'
  rw [hdiv, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hd0 hdlt]

/-- The scaled floor of a real phase plus a grid shift is an integer quotient. -/
theorem floor_scaled_add_grid {q s₀ : ℕ} (hq : 0 < q) (hs : 0 < s₀)
    (A : ℝ) (k : ℤ) :
    ⌊(s₀ : ℝ) * (A + k / (q * s₀ : ℕ))⌋ =
      (⌊(q * s₀ : ℕ) * A⌋ + k) / (q : ℤ) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hs0 : (s₀ : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have heq : (s₀ : ℝ) * (A + k / (q * s₀ : ℕ)) =
      (((q * s₀ : ℕ) : ℝ) * A + k) / q := by
    push_cast
    field_simp
  rw [heq, Int.floor_div_natCast, Int.floor_add_intCast]

/-- Exact box-code identity required by the discrete-dither repair of Proposition.
The phase `A` is any real number; no grid hypothesis is imposed on it.
-/
theorem digit_add_grid_eq_box {q s₀ : ℕ} (hq : 0 < q) (hs : 0 < s₀)
    (A : ℝ) (k : ℤ) :
    digit s₀ (A + k / (q * s₀ : ℕ)) =
      (((⌊(q * s₀ : ℕ) * A⌋ + k : ℤ) : ZMod (q * s₀)).val) / q := by
  let : NeZero (q * s₀) := ⟨(mul_pos hq hs).ne'⟩
  have hcast : (digit s₀ (A + k / (q * s₀ : ℕ)) : ℤ) =
      ((((⌊(q * s₀ : ℕ) * A⌋ + k : ℤ) : ZMod (q * s₀)).val) / q : ℕ) := by
    rw [digit_intCast_eq_emod hs, floor_scaled_add_grid hq hs,
      Int.natCast_ediv, ZMod.val_intCast]
    simp only [Nat.cast_mul]
    exact ediv_emod_mul_eq _ (by exact_mod_cast hq) (by exact_mod_cast hs)
  exact_mod_cast hcast

/-- Vector form of the exact box-code identity used before finite Fourier inversion. -/
theorem gridCode_add_grid_eq_box {T q s₀ : ℕ} (hq : 0 < q) (hs : 0 < s₀)
    (A : Fin T → ℝ) (k : Fin T → ℤ) :
    gridCode s₀ (fun i => A i + k i / (q * s₀ : ℕ)) =
      fun i => (((⌊(q * s₀ : ℕ) * A i⌋ + k i : ℤ) : ZMod (q * s₀)).val) / q := by
  funext i
  exact digit_add_grid_eq_box hq hs (A i) (k i)

/-- Rounding a real phase to the grid moves it by at most one mesh width. -/
theorem abs_floor_grid_sub_le {M : ℕ} (hM : 0 < M) (A : ℝ) :
    |(⌊(M : ℝ) * A⌋ : ℝ) / M - A| ≤ 1 / M := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hlo := Int.floor_le ((M : ℝ) * A)
  have hhi := Int.lt_floor_add_one ((M : ℝ) * A)
  have heq : (⌊(M : ℝ) * A⌋ : ℝ) / M - A =
      ((⌊(M : ℝ) * A⌋ : ℝ) - M * A) / M := by field_simp
  rw [heq, abs_div, abs_of_pos hm]
  apply div_le_div_of_nonneg_right _ hm.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Unit-circle exponential in the paper's convention `e(x)=exp(2π i x)`. -/
noncomputable def phaseChar (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

/-- The real-frequency character has unit norm.
-/
@[simp] theorem norm_phaseChar (x : ℝ) : ‖phaseChar x‖ = 1 := by
  simp [phaseChar, Complex.norm_exp]

/-- Imaginary exponentials are Lipschitz in their real phase. -/
theorem norm_exp_I_sub_exp_I_le (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤ |x - y| := by
  have heq : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ)) =
      Complex.exp (Complex.I * (y : ℂ)) *
        (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    congr 1
    push_cast
    ring
  rw [heq, norm_mul]
  have hnorm : ‖Complex.exp (Complex.I * (y : ℂ))‖ = 1 := by
    simp [Complex.norm_exp]
  rw [hnorm, one_mul]
  simpa only [Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y))

/-- The exact `2π` Lipschitz constant for the paper's phase character. -/
theorem norm_phaseChar_sub_le (x y : ℝ) :
    ‖phaseChar x - phaseChar y‖ ≤ 2 * Real.pi * |x - y| := by
  have h := norm_exp_I_sub_exp_I_le (2 * Real.pi * x) (2 * Real.pi * y)
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h
  exact h

/-- A bounded finite frequency vector amplifies mesh rounding by at most `T F/M`. -/
theorem abs_rounding_frequency_sum_le {M T : ℕ} (hM : 0 < M) {F : ℝ} (hF : 0 ≤ F)
    (a A : Fin T → ℝ) (ha : ∀ i, |a i| ≤ F) :
    |(∑ i, a i * ((⌊(M : ℝ) * A i⌋ : ℝ) / M)) - ∑ i, a i * A i| ≤ T * F / M := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ i, (a i * ((⌊(M : ℝ) * A i⌋ : ℝ) / M) - a i * A i)|
      ≤ ∑ i, |a i * ((⌊(M : ℝ) * A i⌋ : ℝ) / M) - a i * A i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin T, F * (1 / (M : ℝ)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [← mul_sub, abs_mul]
        exact mul_le_mul (ha i) (abs_floor_grid_sub_le hM (A i)) (abs_nonneg _) hF
    _ = T * F / M := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- The phase rounding error used in the repaired Proposition, with exact constant.
-/
theorem norm_phaseChar_rounding_sub_le {M T : ℕ} (hM : 0 < M) {F : ℝ} (hF : 0 ≤ F)
    (a A : Fin T → ℝ) (ha : ∀ i, |a i| ≤ F) :
    ‖phaseChar (∑ i, a i * ((⌊(M : ℝ) * A i⌋ : ℝ) / M)) -
      phaseChar (∑ i, a i * A i)‖ ≤ 2 * Real.pi * T * F / M := by
  calc ‖phaseChar (∑ i, a i * ((⌊(M : ℝ) * A i⌋ : ℝ) / M)) -
        phaseChar (∑ i, a i * A i)‖
      ≤ 2 * Real.pi * |(∑ i, a i * ((⌊(M : ℝ) * A i⌋ : ℝ) / M)) -
        ∑ i, a i * A i| := norm_phaseChar_sub_le _ _
    _ ≤ 2 * Real.pi * (T * F / M) :=
        mul_le_mul_of_nonneg_left (abs_rounding_frequency_sum_le hM hF a A ha) (by positivity)
    _ = 2 * Real.pi * T * F / M := by ring

end LambertDigits.Averages
