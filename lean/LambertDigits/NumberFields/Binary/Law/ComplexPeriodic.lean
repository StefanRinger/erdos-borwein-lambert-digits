import LambertDigits.PrimeInputs.LargeHeightPeriodic
import LambertDigits.Collision.MarksAutocorrelation
import LambertDigits.Collision.SourcesMean

/-! # Exact complex periodic pair means

Case II. Products, rather than conjugated products,
retain the actual half-frequency signs. Their finite autocorrelation is
even and its mean is the square of the one-source mean, also for complex tests.
-/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.PrimeInputs
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary.Law
set_option backward.isDefEq.respectTransparency false

/-- A fixed bounded periodic test on the literal real dyadic source. -/
theorem complexPeriodicSourceError {q : ℕ} (hq : 0 < q)
    (f : ℕ → ℂ) (hper : Function.Periodic f q) (hf : ∀ n, ‖f n‖ ≤ 1)
    {u : ℝ} (hu : 1 ≤ u) :
    ‖sourcesMean u f - periodsMean q f‖ ≤ (4 * (q : ℝ) + 1) / u := by
  have hup : 0 < u := by linarith
  let a := ⌊u⌋₊ + 1
  let b := ⌊2 * u⌋₊ + 1
  have hab : a ≤ b := by dsimp [a, b]; exact Nat.add_le_add_right (Nat.floor_mono (by linarith)) 1
  have hset : sample u = Ico a b := by
    ext n
    simp only [sample, mem_Ioc, mem_Ico, a, b]
    omega
  have hsum : (∑ n ∈ sample u, f n) =
      (∑ n ∈ range b, f n) - ∑ n ∈ range a, f n := by
    rw [hset, sum_Ico_eq_sub f hab]
  have ha := norm_periodic_sum_sub_mean_le hq hper hf a
  have hb := norm_periodic_sum_sub_mean_le hq hper hf b
  have hm := norm_periods_mean_le_one hq hf
  have hfloor : |((b : ℝ) - (a : ℝ)) - u| ≤ 1 := by
    dsimp only [a, b]
    push_cast
    have h₁ := Nat.floor_le hup.le
    have h₂ := Nat.floor_le (show 0 ≤ 2 * u by positivity)
    have h₃ := Nat.lt_floor_add_one u
    have h₄ := Nat.lt_floor_add_one (2 * u)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlast : ‖(((b : ℂ) - (a : ℂ)) - (u : ℂ)) * periodsMean q f‖ ≤ 1 := by
    rw [norm_mul]
    have hcoef : ‖((b : ℂ) - (a : ℂ)) - (u : ℂ)‖ ≤ 1 := by
      exact_mod_cast hfloor
    exact (mul_le_mul hcoef hm (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hraw : ‖(∑ n ∈ sample u, f n) - (u : ℂ) * periodsMean q f‖ ≤ 4 * (q : ℝ) + 1 := by
    rw [hsum]
    calc
      _ = ‖((∑ n ∈ range b, f n) - (b : ℂ) * periodsMean q f) -
          ((∑ n ∈ range a, f n) - (a : ℂ) * periodsMean q f) +
          (((b : ℂ) - (a : ℂ)) - (u : ℂ)) * periodsMean q f‖ := by congr 1; ring
      _ ≤ ‖(∑ n ∈ range b, f n) - (b : ℂ) * periodsMean q f‖ +
          ‖(∑ n ∈ range a, f n) - (a : ℂ) * periodsMean q f‖ +
          ‖(((b : ℂ) - (a : ℂ)) - (u : ℂ)) * periodsMean q f‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ _ := by linarith
  have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hup.ne'
  have he : sourcesMean u f - periodsMean q f =
      ((∑ n ∈ sample u, f n) - (u : ℂ) * periodsMean q f) / u := by
    unfold sourcesMean
    field_simp [huC]
  rw [he]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hup]
  exact div_le_div_of_nonneg_right hraw hup.le

/-- Complete product autocorrelation on the actual finite period. -/
def complexPairCorrelation (q : ℕ) [NeZero q] (f : ℕ → ℂ) (b : ℤ) : ℂ :=
  (q : ℂ)⁻¹ * ∑ a : ZMod q, f a.val * f (a + (b : ZMod q)).val

theorem complexPairCorrelation_periodic {q : ℕ} [NeZero q] (f : ℕ → ℂ) :
    Function.Periodic (complexPairCorrelation q f) (q : ℤ) := by
  intro b
  simp only [complexPairCorrelation, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]

theorem complexPairCorrelation_even {q : ℕ} [NeZero q] (f : ℕ → ℂ) (b : ℤ) :
    complexPairCorrelation q f (-b) = complexPairCorrelation q f b := by
  unfold complexPairCorrelation
  congr 1
  rw [Int.cast_neg]
  calc
    _ = ∑ a : ZMod q, f (a + (b : ZMod q)).val * f ((a + (b : ZMod q)) + -(b : ZMod q)).val :=
      (Fintype.sum_bijective _ (AddGroup.addRight_bijective (b : ZMod q)) _ _ (fun _ => rfl)).symm
    _ = _ := by simp only [add_neg_cancel_right, mul_comm]

theorem complexPairCorrelation_norm {q : ℕ} [NeZero q] (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (b : ℤ) : ‖complexPairCorrelation q f b‖ ≤ 1 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [complexPairCorrelation, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (q : ℝ)⁻¹ * ∑ a : ZMod q, ‖f a.val * f (a + (b : ZMod q)).val‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hq.le)
    _ ≤ (q : ℝ)⁻¹ * ∑ _a : ZMod q, (1 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hq.le)
      apply sum_le_sum
      intro a _
      rw [norm_mul]
      exact mul_le_one₀ (hf _) (norm_nonneg _) (hf _)
    _ = 1 := by simp [hq.ne']

theorem complexPairCorrelation_mean {q : ℕ} [NeZero q] (f : ℕ → ℂ) :
    periodicWeightMean q (complexPairCorrelation q f) = (periodsMean q f)^2 := by
  have hshift (a : ZMod q) :
      (∑ b : ZMod q, f (a + b).val) = ∑ b : ZMod q, f b.val :=
    Fintype.sum_bijective _ (AddGroup.addLeft_bijective a) _ _ (fun _ => rfl)
  have hsum : (∑ b : ZMod q, ∑ a : ZMod q, f a.val * f (a + b).val) =
      (∑ a : ZMod q, f a.val)^2 := by
    rw [sum_comm]
    simp only [← mul_sum, hshift, sum_mul, pow_two]
  have htotal : (q : ℂ)⁻¹ * (∑ b : ZMod q, (q : ℂ)⁻¹ *
      ∑ a : ZMod q, f a.val * f (a + b).val) =
        ((q : ℂ)⁻¹ * ∑ a : ZMod q, f a.val)^2 := by
    rw [← mul_sum, hsum]
    ring
  have hsumq : (∑ a : ZMod q, f a.val) = ∑ n ∈ range q, f n := by
    rw [sum_zmod_eq_sum_fin]
    calc
      _ = ∑ a : Fin q, f a.val := by
        apply sum_congr rfl
        intro a _
        rw [ZMod.val_natCast_of_lt a.isLt]
      _ = _ := Fin.sum_univ_eq_sum_range f q
  have houter : periodicWeightMean q (complexPairCorrelation q f) =
      (q : ℂ)⁻¹ * (∑ b : ZMod q, (q : ℂ)⁻¹ *
        ∑ a : ZMod q, f a.val * f (a + b).val) := by
    conv_rhs => rw [sum_zmod_eq_sum_fin]
    simp only [periodicWeightMean, complexPairCorrelation, Int.cast_natCast]
  rw [houter, htotal, hsumq]
  unfold periodsMean
  ring

/-- The actual two-site product of a bounded complex periodic test. -/
def complexPairTest (f : ℕ → ℂ) (b n : ℕ) : ℂ := f n * f (n + b)

theorem complexPairTest_norm (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (b n : ℕ) :
    ‖complexPairTest f b n‖ ≤ 1 := by
  rw [complexPairTest, norm_mul]
  exact mul_le_one₀ (hf _) (norm_nonneg _) (hf _)

theorem complexPairTest_periodic {q : ℕ} (f : ℕ → ℂ)
    (hper : Function.Periodic f q) (b : ℕ) : Function.Periodic (complexPairTest f b) q := by
  intro n
  unfold complexPairTest
  rw [hper n, show n + q + b = n + b + q by omega, hper (n + b)]

theorem complexPairCorrelation_nat_mean {q : ℕ} [NeZero q] (f : ℕ → ℂ)
    (hper : Function.Periodic f q) (b : ℕ) :
    periodsMean q (complexPairTest f b) = complexPairCorrelation q f b := by
  have hs : (∑ a : ZMod q, f a.val * f (a + (b : ZMod q)).val) =
      ∑ n ∈ range q, f n * f (n + b) := by
    rw [sum_zmod_eq_sum_fin]
    calc
      _ = ∑ a : Fin q, f a.val * f (a.val + b) := by
        apply sum_congr rfl
        intro a _
        rw [ZMod.val_natCast_of_lt a.isLt, ← Nat.cast_add, ZMod.val_natCast,
          hper.map_mod_nat]
      _ = _ := Fin.sum_univ_eq_sum_range (fun n => f n * f (n + b)) q
  simp only [periodsMean, complexPairTest, complexPairCorrelation, Int.cast_natCast, hs]
  ring

theorem complexPairCorrelation_source_error {q : ℕ} [NeZero q] (f : ℕ → ℂ)
    (hper : Function.Periodic f q) (hf : ∀ n, ‖f n‖ ≤ 1) (b : ℕ)
    {u : ℝ} (hu : 1 ≤ u) :
    ‖sourcesMean u (complexPairTest f b) - complexPairCorrelation q f b‖ ≤
      (4 * (q : ℝ) + 1) / u := by
  rw [← complexPairCorrelation_nat_mean f hper b]
  exact complexPeriodicSourceError (NeZero.pos q) _ (complexPairTest_periodic f hper b)
    (complexPairTest_norm f hf b) hu

end LambertDigits.NumberFields.Binary.Law
