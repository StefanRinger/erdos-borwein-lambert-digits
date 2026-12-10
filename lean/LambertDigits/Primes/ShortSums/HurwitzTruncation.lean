import LambertDigits.Primes.ShortSums.Assumptions
import LambertDigits.Primes.ShortSums.HurwitzIdentity
import LambertDigits.Primes.ShortSums.HurwitzRemainder
import Mathlib.Analysis.Real.Sqrt

/-!
# Established Hurwitz truncation at `ceil(|t|²)`

The long truncation costs only an absolute remainder. The range between
`|t|` and `|t|²` is later handled by Kusmin--Landau.
-/

noncomputable section
open Complex Set Metric Filter Finset
open scoped Topology BigOperators

namespace LambertDigits.Primes.ShortSums

theorem ceil_sq_rpow_neg_le {τ σ : ℝ} (hτ : 3 ≤ τ) (hσ : (1 / 2 : ℝ) ≤ σ) :
    (Nat.ceil (τ ^ (2 : ℕ)) : ℝ) ^ (-σ) ≤ 1 / τ := by
  have hτpos : 0 < τ := by linarith
  have hlow : τ ^ (2 : ℕ) ≤ (Nat.ceil (τ ^ (2 : ℕ)) : ℝ) := Nat.le_ceil _
  have hM : (1 : ℝ) ≤ (Nat.ceil (τ ^ (2 : ℕ)) : ℝ) := by nlinarith
  calc
    (Nat.ceil (τ ^ (2 : ℕ)) : ℝ) ^ (-σ)
      ≤ (Nat.ceil (τ ^ (2 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hM (by linarith)
    _ ≤ (τ ^ (2 : ℕ)) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hτpos) hlow (by norm_num)
    _ = 1 / τ := by
      rw [← Real.rpow_natCast_mul hτpos.le 2 (-(1 / 2 : ℝ))]
      norm_num [Real.rpow_neg_one, one_div]

theorem norm_hurwitz_root_ceil_sq_le {u σ t : ℝ}
    (hu : 0 < u) (hu₁ : u ≤ 1) (hσ : (1 / 2 : ℝ) ≤ σ) (ht : 3 ≤ |t|) :
    ‖hurwitzRoot ((Nat.ceil (|t| ^ (2 : ℕ)) : ℝ) + 1 + u) (⟨σ, t⟩ : ℂ)‖ ≤ 2 := by
  let τ : ℝ := |t|
  let a : ℝ := (Nat.ceil (τ ^ (2 : ℕ)) : ℝ) + 1 + u
  have hτpos : 0 < τ := by dsimp [τ]; linarith
  have ha : 1 ≤ a := by
    dsimp [a]
    have hnat : (0 : ℝ) ≤ (Nat.ceil (τ ^ (2 : ℕ)) : ℝ) := Nat.cast_nonneg _
    linarith
  have hapos : 0 < a := by linarith
  have haup : a ≤ τ ^ (2 : ℕ) + 3 := by
    have hceil := Nat.ceil_lt_add_one (sq_nonneg τ)
    dsimp [a]
    linarith
  have hnum : a ^ (-(⟨σ, t⟩ : ℂ) + 1).re ≤ 2 * τ := by
    have hpow : a ^ (-(⟨σ, t⟩ : ℂ) + 1).re ≤ a ^ (1 / 2 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le ha
      change -σ + 1 ≤ 1 / 2
      linarith
    refine hpow.trans ?_
    rw [← Real.sqrt_eq_rpow]
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · dsimp [τ] at *
      nlinarith [sq_nonneg (|t| - 3)]
  have hden : τ ≤ ‖-(⟨σ, t⟩ : ℂ) + 1‖ := by
    simpa only [τ, Complex.add_im, Complex.neg_im,
      Complex.one_im, add_zero, abs_neg] using Complex.abs_im_le_norm (-(⟨σ, t⟩ : ℂ) + 1)
  change ‖hurwitzRoot a (⟨σ, t⟩ : ℂ)‖ ≤ 2
  rw [hurwitzRoot, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hapos]
  apply (div_le_iff₀ (hτpos.trans_le hden)).mpr
  linarith

theorem norm_hurwitz_error_remainder_ceil_sq_le {u σ t : ℝ}
    (hu : 0 ≤ u) (hσ : (1 / 2 : ℝ) ≤ σ) (hσ₁ : σ ≤ 2) (ht : 3 ≤ |t|) :
    ‖∑' n : ℕ, hurwitzErrorTerm u (n + Nat.ceil (|t| ^ (2 : ℕ)))
      (⟨σ, t⟩ : ℂ)‖ ≤ 4 := by
  have hσpos : 0 < σ := by linarith
  have htpos : 0 < |t| := by linarith
  have hsim : t ≠ 0 := abs_pos.mp htpos
  have hs : (⟨σ, t⟩ : ℂ) ≠ 1 := by
    intro heq
    have := congrArg Complex.im heq
    simp only [Complex.one_im] at this
    exact hsim this
  have hM : 1 ≤ Nat.ceil (|t| ^ (2 : ℕ)) := by
    have := Nat.le_ceil (|t| ^ (2 : ℕ))
    have hreal : (1 : ℝ) ≤ (Nat.ceil (|t| ^ (2 : ℕ)) : ℝ) := by nlinarith
    exact_mod_cast hreal
  have hn : ‖(⟨σ, t⟩ : ℂ)‖ ≤ |t| + 2 := by
    have hh := Complex.norm_le_abs_re_add_abs_im (⟨σ, t⟩ : ℂ)
    simp only [abs_of_pos hσpos] at hh
    linarith
  have hp := ceil_sq_rpow_neg_le ht hσ
  refine (norm_hurwitz_error_remainder_le hu hσpos hs hM).trans ?_
  change ‖(⟨σ, t⟩ : ℂ)‖ * (Nat.ceil (|t| ^ (2 : ℕ)) : ℝ) ^ (-σ) / σ ≤ 4
  apply (div_le_iff₀ hσpos).mpr
  have hprod : ‖(⟨σ, t⟩ : ℂ)‖ * (Nat.ceil (|t| ^ (2 : ℕ)) : ℝ) ^ (-σ)
      ≤ (|t| + 2) * (1 / |t|) :=
    mul_le_mul hn hp (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  have hrat : (|t| + 2) * (1 / |t|) ≤ 2 := by
    rw [mul_one_div]
    apply (div_le_iff₀ htpos).mpr
    linarith
  linarith

/-- The entire analytic truncation component H6 is established here. -/
theorem hurwitz_truncation : hurwitzTruncation := by
  intro u σ t hu hu₁ hσ hσ₁ ht
  have hsre : 0 < (⟨σ, t⟩ : ℂ).re := by change 0 < σ; linarith
  have hsim : (⟨σ, t⟩ : ℂ).im ≠ 0 := by
    exact abs_pos.mp (by linarith : 0 < |t|)
  rw [hurwitz_truncation_exact hu hu₁ hsre hsim]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  linarith [norm_hurwitz_root_ceil_sq_le hu hu₁ hσ ht,
    norm_hurwitz_error_remainder_ceil_sq_le hu.le hσ hσ₁ ht]

#print axioms ceil_sq_rpow_neg_le
#print axioms norm_hurwitz_root_ceil_sq_le
#print axioms norm_hurwitz_error_remainder_ceil_sq_le
#print axioms hurwitz_truncation

end LambertDigits.Primes.ShortSums
