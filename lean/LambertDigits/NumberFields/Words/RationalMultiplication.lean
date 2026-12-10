import LambertDigits.Applications.Classical.ThinShift
import LambertDigits.Applications.Extensions.NormalPowerTransfer
import LambertDigits.Applications.Extensions.RationalAffineTransfer
import LambertDigits.Digits.Laws.Reflection
import LambertDigits.Pisot.Geometry.Prefix

/-! # Rational multiplication preserves integer-base normality

The existing rational return period makes every distinct late translation
correlation an observed nonzero integral Fourier frequency. The existing
finite translation Gram estimate then gives the original normality predicate.
-/
noncomputable section
open Filter Finset
open scoped Classical Topology ComplexConjugate
namespace LambertDigits.NumberFields.Words

/-- `lem:normal-transfers`: a rational power orbit has integral late
translation differences, and distinct translations have distinct values. -/
theorem rational_translation_frequencies {B : ℕ} (hB : 2 ≤ B)
    (a : ℚ) (ha : a ≠ 0) :
    ∃ h : ℕ, 0 < h ∧ ∃ m : ℕ, ∀ j k : ℕ, ∃ z : ℤ,
      (B : ℝ) ^ (m + h * j) * (a : ℝ) -
        (B : ℝ) ^ (m + h * k) * (a : ℝ) = z ∧
      (z = 0 ↔ j = k) := by
  obtain ⟨h, hh, m, hperiod⟩ := LambertDigits.Applications.Classical.rational_powerOrbit_return_period B a
  refine ⟨h, hh, m, ?_⟩
  intro j k
  obtain ⟨zj, hj⟩ := hperiod (h * j) (dvd_mul_right h j) m le_rfl
  obtain ⟨zk, hk⟩ := hperiod (h * k) (dvd_mul_right h k) m le_rfl
  have hz : (B : ℝ) ^ (m + h * j) * (a : ℝ) -
      (B : ℝ) ^ (m + h * k) * (a : ℝ) = ((zj - zk : ℤ) : ℝ) := by
    push_cast
    linarith
  refine ⟨zj - zk, hz, ?_⟩
  constructor
  · intro hzero
    have he : (B : ℝ) ^ (m + h * j) * (a : ℝ) =
        (B : ℝ) ^ (m + h * k) * (a : ℝ) := by
      apply sub_eq_zero.mp
      simpa only [hzero, Int.cast_zero] using hz
    have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have hp : (B : ℝ) ^ (m + h * j) = (B : ℝ) ^ (m + h * k) :=
      mul_right_cancel₀ haR he
    have hpN : B ^ (m + h * j) = B ^ (m + h * k) := by exact_mod_cast hp
    have hexp := Nat.pow_right_injective hB hpN
    exact Nat.eq_of_mul_eq_mul_left hh (Nat.add_left_cancel hexp)
  · intro he
    subst k
    have hz0 : ((zj - zk : ℤ) : ℝ) = 0 := by simpa only [sub_self] using hz.symm
    exact_mod_cast hz0

/-- Character subtraction in the complex-conjugation convention. -/
theorem phase_product_conjugate (s t : ℝ) :
    LambertDigits.Digits.Laws.phaseChar s * conj (LambertDigits.Digits.Laws.phaseChar t) =
      LambertDigits.Digits.Laws.phaseChar (s - t) := by
  rw [sub_eq_add_neg, LambertDigits.Digits.Laws.phaseChar_add, LambertDigits.Digits.Laws.phaseChar_neg_eq_conj]
  rfl

/-- `lem:normal-transfers`: multiplication by any nonzero rational
preserves the full canonical word definition of normality. -/
theorem normal_rational_mul {B : ℕ} (hB : 2 ≤ B) {x : ℝ}
    (hx : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x) (a : ℚ) (ha : a ≠ 0) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B ((a : ℝ) * x) := by
  obtain ⟨h, hh, m, hfreq⟩ := rational_translation_frequencies hB a ha
  have hnormal : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      ((B : ℝ) ^ m * ((a : ℝ) * x)) := by
    apply LambertDigits.Pisot.Geometry.isNormal_of_integer_fourier (by omega : 0 < B)
    intro u hu
    let f : ℕ → ℂ := fun n => LambertDigits.Digits.Laws.phaseChar
      ((u : ℝ) * ((B : ℝ) ^ n * ((B : ℝ) ^ m * ((a : ℝ) * x))))
    have hf : ∀ n, ‖f n‖ ≤ 1 := fun n => (LambertDigits.Digits.Laws.norm_phaseChar _).le
    have hcorr : ∀ j k : ℕ,
        Tendsto (fun N : ℕ =>
          (∑ n ∈ range N, f (n + h * j) * conj (f (n + h * k))) / (N : ℂ))
          atTop (𝓝 (if j = k then 1 else 0)) := by
      intro j k
      obtain ⟨z, hz, hziff⟩ := hfreq j k
      have heq (n : ℕ) : f (n + h * j) * conj (f (n + h * k)) =
          LambertDigits.Digits.Laws.phaseChar (((u * z : ℤ) : ℝ) * ((B : ℝ) ^ n * x)) := by
        dsimp only [f]
        rw [phase_product_conjugate]
        apply congrArg LambertDigits.Digits.Laws.phaseChar
        rw [pow_add, pow_add]
        have hz' := hz
        simp only [pow_add] at hz'
        calc
          _ = (u : ℝ) * ((B : ℝ) ^ n * x) *
              ((B : ℝ) ^ m * (B : ℝ) ^ (h * j) * (a : ℝ) -
                (B : ℝ) ^ m * (B : ℝ) ^ (h * k) * (a : ℝ)) := by ring
          _ = _ := by rw [hz']; push_cast; ring
      by_cases hjk : j = k
      · have hz0 : z = 0 := hziff.mpr hjk
        simp only [heq, hz0, mul_zero, Int.cast_zero, zero_mul,
          LambertDigits.Digits.Laws.phaseChar_zero, if_pos hjk]
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
        have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
        simp [hN0]
      · have hz0 : z ≠ 0 := fun hzero => hjk (hziff.mp hzero)
        simpa only [heq, if_neg hjk] using
          LambertDigits.Digits.Laws.normal_fourier_cesaro hB hx (mul_ne_zero hu hz0)
    have hlim := LambertDigits.Averages.tendsto_periodic_weighted_mean_zero
      f (fun _ => 1) hf (fun _ => by simp) h (fun _ _ => rfl) hcorr
    simpa only [one_mul, f] using hlim
  exact (LambertDigits.Pisot.Geometry.isNormal_mul_pow_iff B m ((a : ℝ) * x)).mp hnormal

/-- `lem:normal-transfers`: the inverse rational multiplier gives the reverse implication. -/
theorem normal_rational_mul_iff {B : ℕ} (hB : 2 ≤ B) (x : ℝ)
    (a : ℚ) (ha : a ≠ 0) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B ((a : ℝ) * x) ↔ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x := by
  constructor
  · intro hx
    have h := normal_rational_mul hB hx a⁻¹ (inv_ne_zero ha)
    have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    simpa only [Rat.cast_inv, inv_mul_cancel_left₀ haR] using h
  · intro hx
    exact normal_rational_mul hB hx a ha

/-- `lem:normal-transfers`: the inherited named multiplication contract is proved. -/
theorem rationalMultiplicationNormalTransfer :
    LambertDigits.Applications.Extensions.RationalMultiplicationNormalTransfer :=
  fun B hB x a ha => normal_rational_mul_iff hB x a ha

/-- `lem:normal-transfers`: the inherited rational-affine contract is proved. -/
theorem rationalAffineNormalTransfer : LambertDigits.Applications.Extensions.RationalAffineNormalTransfer :=
  LambertDigits.Applications.Extensions.rationalAffineNormalTransfer rationalMultiplicationNormalTransfer

#print axioms rational_translation_frequencies
#print axioms phase_product_conjugate
#print axioms normal_rational_mul
#print axioms normal_rational_mul_iff
#print axioms rationalMultiplicationNormalTransfer
#print axioms rationalAffineNormalTransfer
end LambertDigits.NumberFields.Words
