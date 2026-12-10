import LambertDigits.Foundations.Canonical.PrimeInputs.LargeHeightKhale

/-!
# Uniform Vinogradov–Korobov width in the large-height case

The width has exactly the order of magnitude used in the paper; the
numerical constant 1/1000 is only a convenient absolute choice. The box
is centered at -t, matching L(1-it+z,χ), and includes a vertical margin
of 4λ+1. No exceptional real zero is excluded or needed.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.PrimeInputs

/-- The denominator scale of the Vinogradov–Korobov region in the paper. -/
def korobovFactor (X : ℝ) : ℝ :=
  (Real.log X) ^ (2 / 3 : ℝ) * (LambertDigits.Collision.lambda X) ^ (1 / 3 : ℝ)

/-- An explicit absolute admissible width. -/
def largeHeightWidth (X : ℝ) : ℝ := 1 / (1000 * korobovFactor X)

theorem lambda_le_korobov_factor {X : ℝ} (hX : 1 < X)
    (hl : 0 < LambertDigits.Collision.lambda X) :
    LambertDigits.Collision.lambda X ≤ korobovFactor X := by
  have hL : 0 < Real.log X := Real.log_pos hX
  have hlog := Real.log_le_sub_one_of_pos hL
  have hlL : LambertDigits.Collision.lambda X ≤ Real.log X := by
    unfold LambertDigits.Collision.lambda
    linarith
  calc
    LambertDigits.Collision.lambda X = (LambertDigits.Collision.lambda X) ^ (2 / 3 : ℝ) *
        (LambertDigits.Collision.lambda X) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hl]
      norm_num
    _ ≤ (Real.log X) ^ (2 / 3 : ℝ) *
        (LambertDigits.Collision.lambda X) ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hl.le hlL (by norm_num)) (Real.rpow_nonneg hl.le _)
    _ = korobovFactor X := rfl

theorem large_height_width_pos {X : ℝ} (hX : 1 < X)
    (hl : 0 < LambertDigits.Collision.lambda X) : 0 < largeHeightWidth X := by
  have hlog : 0 < Real.log X := Real.log_pos hX
  unfold largeHeightWidth korobovFactor
  positivity

theorem large_height_width_le_half {X : ℝ} (hX : 1 < X)
    (hl : 1 ≤ LambertDigits.Collision.lambda X) : largeHeightWidth X ≤ 1 / 2 := by
  have hk := lambda_le_korobov_factor hX (lt_of_lt_of_le zero_lt_one hl)
  have hden : 2 ≤ 1000 * korobovFactor X := by linarith
  exact one_div_le_one_div_of_le (by norm_num) hden

/-- On the height range needed in the paper, Khale's full denominator
is at most 1000 times the asserted logarithmic scale. -/
theorem khale_denominator_le_korobov_factor {X v : ℝ} {q : ℕ}
    (hX : 10 ≤ X) (hl : 2 ≤ LambertDigits.Collision.lambda X)
    (hq : 1 ≤ q) (hqQ : (q : ℝ) ≤ modulusBound X)
    (hvlo : 10 ≤ |v|) (hvhi : |v| ≤ 2 * X ^ (2 : ℕ)) :
    khaleDenominator q v ≤ 1000 * korobovFactor X := by
  have hX1 : 1 < X := by linarith
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < Real.log X := Real.log_pos hX1
  have hl0 : 0 < LambertDigits.Collision.lambda X := by linarith
  have hlL := Real.log_le_sub_one_of_pos hL0
  have hL1 : 1 ≤ Real.log X := by
    change LambertDigits.Collision.lambda X ≤ Real.log X - 1 at hlL
    linarith
  have hv0 : 0 < |v| := by linarith
  have hlogv1 : 1 ≤ Real.log |v| := by
    apply (Real.le_log_iff_exp_le hv0).mpr
    exact Real.exp_one_lt_three.le.trans (by linarith)
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog3 : Real.log (3 : ℝ) ≤ 2 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hlogv : Real.log |v| ≤ 3 * Real.log X := by
    have hh := Real.log_le_log hv0 hvhi
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero 2 hX0.ne'),
      Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have hloglogv : Real.log (Real.log |v|) ≤ 3 * LambertDigits.Collision.lambda X := by
    have hh := Real.log_le_log (lt_of_lt_of_le zero_lt_one hlogv1) hlogv
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hL0.ne'] at hh
    change Real.log (Real.log |v|) ≤ Real.log 3 + LambertDigits.Collision.lambda X at hh
    linarith
  have hpow : (Real.log |v|) ^ (2 / 3 : ℝ) ≤ 3 * (Real.log X) ^ (2 / 3 : ℝ) := by
    calc
      _ ≤ (3 * Real.log X) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (by linarith) hlogv (by norm_num)
      _ = (3 : ℝ) ^ (2 / 3 : ℝ) * (Real.log X) ^ (2 / 3 : ℝ) :=
        Real.mul_rpow (by norm_num) hL0.le
      _ ≤ 3 * (Real.log X) ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
          (Real.rpow_nonneg hL0.le _)
  have hpowlog : (Real.log (Real.log |v|)) ^ (1 / 3 : ℝ) ≤
      3 * (LambertDigits.Collision.lambda X) ^ (1 / 3 : ℝ) := by
    calc
      _ ≤ (3 * LambertDigits.Collision.lambda X) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (Real.log_nonneg hlogv1) hloglogv (by norm_num)
      _ = (3 : ℝ) ^ (1 / 3 : ℝ) * (LambertDigits.Collision.lambda X) ^ (1 / 3 : ℝ) :=
        Real.mul_rpow (by norm_num) hl0.le
      _ ≤ 3 * (LambertDigits.Collision.lambda X) ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
          (Real.rpow_nonneg hl0.le _)
  have hprod : (Real.log |v|) ^ (2 / 3 : ℝ) *
      (Real.log (Real.log |v|)) ^ (1 / 3 : ℝ) ≤ 9 * korobovFactor X := by
    calc
      _ ≤ (3 * (Real.log X) ^ (2 / 3 : ℝ)) *
          (3 * (LambertDigits.Collision.lambda X) ^ (1 / 3 : ℝ)) :=
        mul_le_mul hpow hpowlog (Real.rpow_nonneg (Real.log_nonneg hlogv1) _)
          (by positivity)
      _ = 9 * korobovFactor X := by unfold korobovFactor; ring
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq)
  have hqlog := Real.log_le_log hqpos hqQ
  rw [modulusBound, Real.log_rpow hL0] at hqlog
  change Real.log (q : ℝ) ≤ (1 / 125 : ℝ) * LambertDigits.Collision.lambda X at hqlog
  have hk := lambda_le_korobov_factor hX1 hl0
  have hk0 : 0 ≤ korobovFactor X := hl0.le.trans hk
  unfold khaleDenominator
  nlinarith

/-- The box stays away from the real axis and within the height range
used for Khale's uniform denominator bound. -/
theorem large_height_im_bounds {X t v : ℝ}
    (hX : 10 ≤ X) (hl : 2 ≤ LambertDigits.Collision.lambda X)
    (htlo : 10 * LambertDigits.Collision.lambda X ≤ |t|) (hthi : |t| ≤ X ^ (2 : ℕ))
    (hv : |v + t| ≤ 4 * LambertDigits.Collision.lambda X + 1) :
    10 ≤ |v| ∧ |v| ≤ 2 * X ^ (2 : ℕ) := by
  have hX1 : 1 < X := by linarith
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < Real.log X := Real.log_pos hX1
  have hlL := Real.log_le_sub_one_of_pos hL0
  change LambertDigits.Collision.lambda X ≤ Real.log X - 1 at hlL
  have hLX := Real.log_le_sub_one_of_pos hX0
  have hlX : LambertDigits.Collision.lambda X ≤ X := by linarith
  have ht : |t| ≤ |v + t| + |v| := by
    have hh := abs_sub (v + t) v
    simpa only [add_sub_cancel_left] using hh
  have hv' : |v| ≤ |v + t| + |t| := by
    have hh := abs_sub (v + t) t
    simpa only [add_sub_cancel_right] using hh
  constructor
  · linarith
  · have hsq : 4 * LambertDigits.Collision.lambda X + 1 ≤ X ^ (2 : ℕ) := by
      nlinarith [mul_nonneg (show 0 ≤ X - 5 by linarith) (show 0 ≤ X + 1 by linarith)]
    linarith

/-- The entire zero-free region used in the paper, including q=1 and q=2.
Only the cited Khale input remains in the theorem statement. -/
theorem khale_rectangle (hKhale : khaleZeroFree)
    {X t : ℝ} (hX : 10 ≤ X) (hl : 2 ≤ LambertDigits.Collision.lambda X)
    (hQ3 : (3 : ℝ) ≤ modulusBound X)
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) (hqQ : (q : ℝ) ≤ modulusBound X)
    (χ : DirichletCharacter ℂ q)
    (htlo : 10 * LambertDigits.Collision.lambda X ≤ |t|) (hthi : |t| ≤ X ^ (2 : ℕ))
    {s : ℂ} (hsre : 1 - largeHeightWidth X ≤ s.re)
    (hsim : |s.im + t| ≤ 4 * LambertDigits.Collision.lambda X + 1) :
    χ.LFunction s ≠ 0 := by
  have hX1 : 1 < X := by linarith
  have hwidth := large_height_width_le_half hX1 (by linarith)
  have hspos : 0 < s.re := by linarith
  have hv := large_height_im_bounds hX hl htlo hthi hsim
  have hm3 : 3 ≤ max 3 q := le_max_left _ _
  have hmQ : ((max 3 q : ℕ) : ℝ) ≤ modulusBound X := by
    rw [Nat.cast_max]
    exact max_le hQ3 hqQ
  have hden := khale_denominator_le_korobov_factor hX hl (by omega : 1 ≤ max 3 q) hmQ hv.1 hv.2
  have hdenpos : 0 < khaleDenominator (max 3 q) s.im := by
    unfold khaleDenominator
    have hqlog : 0 < Real.log ((max 3 q : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < max 3 q))
    have hlogv : 1 ≤ Real.log |s.im| := by
      apply (Real.le_log_iff_exp_le (by linarith : 0 < |s.im|)).mpr
      exact Real.exp_one_lt_three.le.trans (by linarith [hv.1])
    have hlogv0 : 0 ≤ Real.log |s.im| := by linarith
    have hloglogv0 : 0 ≤ Real.log (Real.log |s.im|) := Real.log_nonneg hlogv
    positivity
  have hδ : largeHeightWidth X ≤ 1 / khaleDenominator (max 3 q) s.im :=
    one_div_le_one_div_of_le hdenpos hden
  apply khale_zero_free_all_moduli hKhale hq χ hspos hv.1
  linarith

#print axioms khale_denominator_le_korobov_factor
#print axioms khale_rectangle

end LambertDigits.PrimeInputs
