import LambertDigits.Collision.Foundations
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.Floor

/-!
# Measurability and finite integrability of the actual correlations

These technical properties justify the order: absolute value,
u integral, frequency integral in paper 2476–2485.
The estimates contain no exceptional set of frequencies.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

namespace LambertDigits.Collision

theorem norm_integer_valued_extension_le_one {g : ℕ → ℂ}
    (hg : ∀ n : ℕ, ‖g n‖ ≤ 1) (n : ℤ) : ‖integerValuedExtension g n‖ ≤ 1 := by
  unfold integerValuedExtension
  split_ifs
  · exact hg _
  · simp

theorem measurable_integer_valued_extension (g : ℝ → ℕ → ℂ)
    (hg : ∀ n : ℕ, Measurable (fun θ => g θ n)) (n : ℤ) :
    Measurable (fun θ => integerValuedExtension (g θ) n) := by
  unfold integerValuedExtension
  split_ifs
  · exact hg _
  · exact measurable_const

set_option backward.isDefEq.respectTransparency false in
/-- Both frequency and scale are measurable variables. The two discrete
source endpoints are treated explicitly by a countable case distinction. -/
theorem measurable_normalized_correlation (g₁ g₂ : ℝ → ℕ → ℂ)
    (h₁ : ∀ n : ℕ, Measurable (fun θ => g₁ θ n))
    (h₂ : ∀ n : ℕ, Measurable (fun θ => g₂ θ n))
    (W : ℕ) (b h₁' h₂' : ℤ) :
    Measurable (fun p : ℝ × ℝ =>
      normalizedCorrelation (g₁ p.1) (g₂ p.1) W b h₁' h₂' p.2) := by
  let F : (ℕ × ℕ) × ℝ → ℂ := fun p =>
    ∑ n ∈ (Ioc p.1.1 p.1.2).filter
      (fun n : ℕ => (n : ℤ) % (W : ℤ) = b % (W : ℤ)),
      integerValuedExtension (g₁ p.2) ((n : ℤ) + h₁') *
        integerValuedExtension (g₂ p.2) ((n : ℤ) + h₂')
  have hF : Measurable F := by
    apply measurable_from_prod_countable_right
    intro p
    dsimp only [F]
    apply Finset.measurable_sum
    intro n hn
    exact (measurable_integer_valued_extension g₁ h₁ ((n : ℤ) + h₁')).mul
      (measurable_integer_valued_extension g₂ h₂ ((n : ℤ) + h₂'))
  have hdiscrete : Measurable (fun p : ℝ × ℝ =>
      ((⌊p.2⌋₊, ⌊2 * p.2⌋₊), p.1)) :=
    ((measurable_snd.nat_floor).prodMk
      ((measurable_const.mul measurable_snd).nat_floor)).prodMk measurable_fst
  have hsum : Measurable (fun p : ℝ × ℝ => F ((⌊p.2⌋₊, ⌊2 * p.2⌋₊), p.1)) :=
    hF.comp hdiscrete
  change Measurable (fun p : ℝ × ℝ =>
    ((W : ℂ) / (p.2 : ℂ)) * F ((⌊p.2⌋₊, ⌊2 * p.2⌋₊), p.1))
  exact (measurable_const.div (Complex.measurable_ofReal.comp measurable_snd)).mul hsum

/-- The normalization W/u remains visible. For W=1 the right side is the
actual mass of the source sample, not silently one. -/
theorem norm_normalized_correlation_le (g₁ g₂ : ℕ → ℂ)
    (h₁ : ∀ n : ℕ, ‖g₁ n‖ ≤ 1) (h₂ : ∀ n : ℕ, ‖g₂ n‖ ≤ 1)
    (W : ℕ) (b h₁' h₂' : ℤ) {u : ℝ} (hu : 0 < u) :
    ‖normalizedCorrelation g₁ g₂ W b h₁' h₂' u‖ ≤
      (W : ℝ) / u * ((Ioc ⌊u⌋₊ ⌊2 * u⌋₊).card : ℝ) := by
  unfold normalizedCorrelation
  rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hu]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg _) hu.le)
  calc
    _ ≤ ∑ n ∈ (Ioc ⌊u⌋₊ ⌊2 * u⌋₊).filter
        (fun n : ℕ => (n : ℤ) % (W : ℤ) = b % (W : ℤ)),
        ‖integerValuedExtension g₁ ((n : ℤ) + h₁') *
          integerValuedExtension g₂ ((n : ℤ) + h₂')‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ (Ioc ⌊u⌋₊ ⌊2 * u⌋₊).filter
        (fun n : ℕ => (n : ℤ) % (W : ℤ) = b % (W : ℤ)), (1 : ℝ) := by
      apply sum_le_sum
      intro n hn
      rw [norm_mul]
      exact (mul_le_mul (norm_integer_valued_extension_le_one h₁ _)
        (norm_integer_valued_extension_le_one h₂ _) (norm_nonneg _) zero_le_one).trans_eq
          (mul_one 1)
    _ ≤ ((Ioc ⌊u⌋₊ ⌊2 * u⌋₊).card : ℝ) := by
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_filter_le _ _

theorem norm_normalized_correlation_w1_le (g₁ g₂ : ℕ → ℂ)
    (h₁ : ∀ n : ℕ, ‖g₁ n‖ ≤ 1) (h₂ : ∀ n : ℕ, ‖g₂ n‖ ≤ 1)
    (b h₁' h₂' : ℤ) {u X : ℝ} (hu : 1 ≤ u) (huX : u ≤ X) :
    ‖normalizedCorrelation g₁ g₂ 1 b h₁' h₂' u‖ ≤ (⌊2 * X⌋₊ : ℝ) := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hc : (Ioc ⌊u⌋₊ ⌊2 * u⌋₊).card ≤ ⌊2 * X⌋₊ := by
    rw [Nat.card_Ioc]
    exact (Nat.sub_le _ _).trans (Nat.floor_mono (by linarith))
  calc
    _ ≤ (1 : ℝ) / u * ((Ioc ⌊u⌋₊ ⌊2 * u⌋₊).card : ℝ) :=
      by simpa only [Nat.cast_one] using
        norm_normalized_correlation_le g₁ g₂ h₁ h₂ 1 b h₁' h₂' hu0
    _ ≤ 1 * ((Ioc ⌊u⌋₊ ⌊2 * u⌋₊).card : ℝ) :=
      mul_le_mul_of_nonneg_right ((div_le_one hu0).mpr hu) (Nat.cast_nonneg _)
    _ ≤ (⌊2 * X⌋₊ : ℝ) := by simpa only [one_mul] using (Nat.cast_le.mpr hc : (_ : ℝ) ≤ _)

end LambertDigits.Collision
