import LambertDigits.Rates.Effective.TailProbabilityFinite

/-! # A global explicit far-field majorant

`thm:rate`: the entire linear-geometric tail is bounded by its
closed-form total. This removes any need to extract a convergence
threshold from the far-field error.
-/

noncomputable section
open Finset Filter Real LambertDigits.Normality.Divergence
open scoped Classical BigOperators

namespace LambertDigits.Rates.Effective

/-- The linear-geometric tail is bounded by its explicit full sum. -/
theorem linear_geometric_tail_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (K : ℕ) :
    natTail (fun j : ℕ => ((j : ℝ) + 1) * q ^ j) K ≤ 1 / (1-q)^2 := by
  have hnorm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1
  have hs := summable_linear_geometric hnorm
  have hsum : (∑' j : ℕ, ((j : ℝ) + 1) * q^j) = 1/(1-q)^2 := by
    have hh := ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).add
      (hasSum_geometric_of_norm_lt_one hnorm)).tsum_eq
    calc
      _ = q / (1-q)^2 + (1-q)⁻¹ := by simpa [add_mul] using hh
      _ = _ := by field_simp [show 1-q ≠ 0 by linarith]; ring
  calc
    _ ≤ ∑' j : ℕ, ((j : ℝ) + 1) * q^j := by
      apply (summable_natTail_terms hs K).tsum_le_tsum _ hs
      intro j
      by_cases hj : K ≤ j
      · simp [hj]
      · simp only [if_neg hj]
        positivity
    _ = _ := hsum

/-- A finite expression bounding every far-field error, independently of
its cutoff. The square root is written as an allowed real power. -/
def tailErrorConstant {a : ℕ} (d : MStarDataDiv a) (B : ℕ) : ℝ :=
  2 * momentConstant d * ((B : ℝ)^d.tailExponent)⁻¹ /
    (1 - (((B : ℝ)^d.tailExponent)⁻¹)^(1/2:ℝ))^2

theorem tailErrorConstant_nonneg {a : ℕ} (d : MStarDataDiv a) (B : ℕ) :
    0 ≤ tailErrorConstant d B := by
  have hT := (momentConstant_pos d).le
  unfold tailErrorConstant
  positivity

/-- Every actual far-field cutoff satisfies the same explicit bound. -/
theorem fractionalForwardError_le_constant {a B : ℕ} (d : MStarDataDiv a)
    (hB : 2 ≤ B) (K : ℕ) :
    fractionalForwardError (B : ℝ) d.tailExponent (momentConstant d) K ≤
      tailErrorConstant d B := by
  have hBr : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hγ : 1 < (B : ℝ)^d.tailExponent := one_lt_rpow hBr d.tailExponent_pos
  have hγ0 : 0 < (B : ℝ)^d.tailExponent := by linarith
  have hr0 : 0 ≤ ((B : ℝ)^d.tailExponent)⁻¹ := (inv_pos.mpr hγ0).le
  have hr1 : ((B : ℝ)^d.tailExponent)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ
  have hq1 : sqrt (((B : ℝ)^d.tailExponent)⁻¹) < 1 := by
    simpa using sqrt_lt_sqrt hr0 hr1
  have htail := linear_geometric_tail_le (sqrt_nonneg _) hq1 K
  have hT := momentConstant_pos d
  calc
    _ ≤ (2 * momentConstant d * ((B : ℝ)^d.tailExponent)⁻¹) *
        (1 / (1-sqrt (((B : ℝ)^d.tailExponent)⁻¹))^2) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ = _ := by unfold tailErrorConstant; rw [sqrt_eq_rpow]; ring

/-- A single explicit coefficient absorbs the source and far-field terms. -/
def commonTailConstant {a : ℕ} (d : MStarDataDiv a) (B : ℕ) : ℝ :=
  residueTailConstant d B * exp (1/2) + tailErrorConstant d B

theorem commonTailConstant_pos {a B : ℕ} (d : MStarDataDiv a) (hB : 2 ≤ B) :
    0 < commonTailConstant d B :=
  add_pos_of_pos_of_nonneg (mul_pos (residueTailConstant_pos d hB) (exp_pos _))
    (tailErrorConstant_nonneg d B)

/-- An elementary fourth-order exponential estimate gives an explicit
absorption threshold; no asymptotic bound enters this result. -/
theorem common_tail_majorant_le_inv {C x : ℝ} (hx : 1 ≤ x) (hC : C ≤ x) :
    C * x^2 * exp (-(7/2:ℝ)*x) ≤ 1/x := by
  have hx0 : 0 < x := by linarith
  have he := pow_div_factorial_le_exp ((7/2:ℝ)*x) (by positivity) 4
  norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat] at he
  have hp : x^4 ≤ exp ((7/2:ℝ)*x) := by nlinarith [sq_nonneg (x^2)]
  have hc : C*x^3 ≤ x^4 := by
    have h := mul_le_mul_of_nonneg_right hC (pow_nonneg hx0.le 3)
    nlinarith only [h]
  apply (le_div_iff₀ hx0).mpr
  calc
    _ = C*x^3 / exp ((7/2:ℝ)*x) := by rw [neg_mul, exp_neg, div_eq_mul_inv]; ring
    _ ≤ 1 := (div_le_one (exp_pos _)).mpr (hc.trans hp)

end LambertDigits.Rates.Effective
