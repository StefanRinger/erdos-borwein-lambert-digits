import LambertDigits.Primes.SiegelWalfisz.ThreeFourOneKernel
import LambertDigits.Primes.SiegelWalfisz.Assumptions
import LambertDigits.PrimeInputs.LargeHeightEulerLog
import LambertDigits.Foundations.Canonical.PrimeInputs.LargeHeightLGrowth
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # Quantitative three-four-one to the right of the line Re(s)=1

No zero-free region is introduced as an assumption. The general lemmas
in the imported kernel are pure algebra and consequences of a Lipschitz bound.
-/

set_option autoImplicit false

noncomputable section
open Set Complex
open scoped Topology

namespace LambertDigits.Primes.SiegelWalfisz

/-- The existing integral test applied to each character-weighted series. -/
theorem norm_LFunction_le_one_add_inv {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    ‖χ.LFunction s‖ ≤ 1 + 1 / (s.re - 1) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hsum := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hmajor : Summable (fun n : ℕ => (n : ℝ) ^ (-s.re)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hterm : ∀ n : ℕ,
      ‖LSeries.term (fun n : ℕ => χ (n : ZMod q)) s n‖ ≤
        (n : ℝ) ^ (-s.re) := by
    intro n
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0
    · simp [hn, Real.zero_rpow (by linarith : -s.re ≠ 0)]
    · rw [if_neg hn, Real.rpow_neg (Nat.cast_nonneg n), ← one_div]
      exact div_le_div_of_nonneg_right (χ.norm_le_one _)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  exact (norm_tsum_le_tsum_norm hsum.norm).trans
    ((hsum.norm.tsum_le_tsum hterm hmajor).trans
      (LambertDigits.PrimeInputs.tsum_nat_rpow_neg_le hs))

theorem norm_LFunction_le_two_div {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1)
    (τ : ℝ) : ‖χ.LFunction (complexPoint (1 + u) τ)‖ ≤ 2 / u := by
  have hs : 1 < (complexPoint (1 + u) τ).re := by
    simp only [complexPoint, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
      add_zero]
    linarith
  have h := norm_LFunction_le_one_add_inv χ hs
  have hre : (complexPoint (1 + u) τ).re - 1 = u := by
    simp [complexPoint]
  rw [hre] at h
  apply h.trans
  apply (le_div_iff₀ hu).mpr
  have hid : (1 + 1 / u) * u = u + 1 := by
    field_simp [hu.ne']
    <;> ring
  rw [hid]
  linarith

/-- The exact adapter from Mathlib's series statement to the analytic L-function. -/
theorem norm_l_function_three_four_one {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {u : ℝ} (hu : 0 < u) (τ : ℝ) :
    1 ≤ ‖(1 : DirichletCharacter ℂ q).LFunction (complexPoint (1 + u) 0)‖ ^ (3 : ℕ) *
      ‖χ.LFunction (complexPoint (1 + u) τ)‖ ^ (4 : ℕ) *
      ‖(χ ^ (2 : ℕ)).LFunction (complexPoint (1 + u) (2 * τ))‖ := by
  have hre (v : ℝ) : 1 < (complexPoint (1 + u) v).re := by
    simp [complexPoint]
    linarith
  have he0 : complexPoint (1 + u) 0 = 1 + (u : ℂ) := by
    simp [complexPoint]
  have he1 : complexPoint (1 + u) τ = 1 + (u : ℂ) + Complex.I * (τ : ℂ) := by
    simp only [complexPoint, Complex.ofReal_add, Complex.ofReal_one]
    ring
  have he2 : complexPoint (1 + u) (2 * τ) =
      1 + (u : ℂ) + 2 * Complex.I * (τ : ℂ) := by
    simp only [complexPoint, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [DirichletCharacter.LFunction_eq_LSeries (1 : DirichletCharacter ℂ q) (hre 0),
    DirichletCharacter.LFunction_eq_LSeries χ (hre τ),
    DirichletCharacter.LFunction_eq_LSeries (χ ^ (2 : ℕ)) (hre (2 * τ)), he0, he1, he2]
  simpa only [norm_mul, norm_pow] using
    (DirichletCharacter.norm_LSeries_product_ge_one χ hu τ)

/-- The denominator-free form for the quantitative general lemma. -/
theorem l_function_three_four_one_scaled {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {u M : ℝ} (hu : 0 < u) (hu1 : u ≤ 1)
    (τ : ℝ) (hM : ‖(χ ^ (2 : ℕ)).LFunction
      (complexPoint (1 + u) (2 * τ))‖ ≤ M) :
    u ^ (3 : ℕ) ≤ 8 * M * ‖χ.LFunction (complexPoint (1 + u) τ)‖ ^ (4 : ℕ) := by
  have hp := norm_l_function_three_four_one χ hu τ
  have hp0 := norm_LFunction_le_two_div (1 : DirichletCharacter ℂ q) hu hu1 0
  have hbound :
      ‖(1 : DirichletCharacter ℂ q).LFunction (complexPoint (1 + u) 0)‖ ^ (3 : ℕ) *
        ‖χ.LFunction (complexPoint (1 + u) τ)‖ ^ (4 : ℕ) *
        ‖(χ ^ (2 : ℕ)).LFunction (complexPoint (1 + u) (2 * τ))‖ ≤
      (2 / u) ^ (3 : ℕ) * ‖χ.LFunction (complexPoint (1 + u) τ)‖ ^ (4 : ℕ) * M := by
    have hP3 := pow_le_pow_left₀ (norm_nonneg _) hp0 3
    have hPF := mul_le_mul_of_nonneg_right hP3
      (pow_nonneg (norm_nonneg (χ.LFunction (complexPoint (1 + u) τ))) 4)
    exact mul_le_mul hPF hM (norm_nonneg _)
      (mul_nonneg (pow_nonneg (div_nonneg (by norm_num) hu.le) 3)
        (pow_nonneg (norm_nonneg _) 4))
  have hh := mul_le_mul_of_nonneg_left (hp.trans hbound)
    (pow_nonneg hu.le (3 : ℕ))
  have hid : u ^ (3 : ℕ) *
      ((2 / u) ^ (3 : ℕ) * ‖χ.LFunction (complexPoint (1 + u) τ)‖ ^ (4 : ℕ) * M) =
      8 * M * ‖χ.LFunction (complexPoint (1 + u) τ)‖ ^ (4 : ℕ) := by
    field_simp [hu.ne']
    <;> ring
  simpa only [mul_one, hid] using hh

/-- The universal Euler lower bound, needed for the real near-boundary region. -/
theorem norm_LFunction_ge_half_offset {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1)
    (τ : ℝ) : u / 2 ≤ ‖χ.LFunction (complexPoint (1 + u) τ)‖ := by
  have haux := norm_LFunction_le_two_div (χ ^ (2 : ℕ)) hu hu1 (2 * τ)
  have hs := l_function_three_four_one_scaled χ hu hu1 τ haux
  have hh := mul_le_mul_of_nonneg_left hs hu.le
  have hid : u * (8 * (2 / u) *
      ‖χ.LFunction (complexPoint (1 + u) τ)‖ ^ (4 : ℕ)) =
      16 * ‖χ.LFunction (complexPoint (1 + u) τ)‖ ^ (4 : ℕ) := by
    field_simp [hu.ne']
    <;> ring
  rw [hid] at hh
  by_contra hnot
  have hlt : 2 * ‖χ.LFunction (complexPoint (1 + u) τ)‖ < u := by
    have hn : ‖χ.LFunction (complexPoint (1 + u) τ)‖ < u / 2 := lt_of_not_ge hnot
    linarith
  have hpow := pow_lt_pow_left₀ hlt (by positivity :
      0 ≤ 2 * ‖χ.LFunction (complexPoint (1 + u) τ)‖)
    (by decide : (4 : ℕ) ≠ 0)
  nlinarith

private theorem point_re_im (z : ℂ) : complexPoint z.re z.im = z := by
  apply Complex.ext <;> simp [complexPoint]

private theorem point_sub_norm (σ₁ σ₂ τ : ℝ) :
    ‖complexPoint σ₁ τ - complexPoint σ₂ τ‖ = |σ₁ - σ₂| := by
  have he : complexPoint σ₁ τ - complexPoint σ₂ τ = ((σ₁ - σ₂ : ℝ) : ℂ) := by
    simp only [complexPoint, Complex.ofReal_sub]
    ring
  rw [he, Complex.norm_real, Real.norm_eq_abs]

private theorem point_norm_le (σ τ : ℝ) :
    ‖complexPoint σ τ‖ ≤ |σ| + |τ| := by
  calc
    _ ≤ ‖(σ : ℂ)‖ + ‖(τ : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |σ| + |τ| := by simp [norm_mul]

private theorem point_sub_one (σ τ : ℝ) :
    complexPoint σ τ - 1 = complexPoint (σ - 1) τ := by
  simp only [complexPoint, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- The actual complex derivative gives the horizontal Lipschitz bound. -/
theorem norm_LFunction_sub_horizontal
    (hW : nonPrincipalCharacterGrowth) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ∈ Set.Icc (1 : ℝ) 2)
    (hσ₂ : σ₂ ∈ Set.Icc (1 : ℝ) 2) (τ : ℝ) :
    ‖χ.LFunction (complexPoint σ₁ τ) - χ.LFunction (complexPoint σ₂ τ)‖ ≤
      (2 * (q : ℝ) * (|τ| + 2)) * |σ₁ - σ₂| := by
  let S : Set ℂ := Complex.re ⁻¹' Set.Icc (1 : ℝ) 2 ∩
    Complex.im ⁻¹' Set.Icc τ τ
  have hconvex : Convex ℝ S :=
    ((convex_Icc (1 : ℝ) 2).linear_preimage Complex.reLm).inter
      ((convex_Icc τ τ).linear_preimage Complex.imLm)
  have hmem {σ : ℝ} (hσ : σ ∈ Set.Icc (1 : ℝ) 2) : complexPoint σ τ ∈ S := by
    change (complexPoint σ τ).re ∈ Set.Icc (1 : ℝ) 2 ∧
      (complexPoint σ τ).im ∈ Set.Icc τ τ
    constructor
    · simpa [complexPoint] using hσ
    · simp [complexPoint]
  have hd : ∀ z ∈ S, DifferentiableAt ℂ χ.LFunction z := by
    intro z _
    exact DirichletCharacter.differentiableAt_LFunction χ z (Or.inr hχ)
  have hb : ∀ z ∈ S, ‖deriv χ.LFunction z‖ ≤ 2 * (q : ℝ) * (|τ| + 2) := by
    intro z hz
    have hz' : z.re ∈ Set.Icc (1 : ℝ) 2 ∧ z.im ∈ Set.Icc τ τ := hz
    have him : z.im = τ := le_antisymm hz'.2.2 hz'.2.1
    have hh := (hW q χ hχ z.re z.im hz'.1.1 hz'.1.2).2

    rw [point_re_im z, him] at hh
    exact hh
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hd hb hconvex
    (hmem hσ₂) (hmem hσ₁)
  simpa only [point_sub_norm] using h

/-- A compact-rectangle mean-value theorem near the boundary value. -/
theorem norm_LFunction_sub_one
    (hW : nonPrincipalCharacterGrowth) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {σ τ : ℝ} (hσ : σ ∈ Set.Icc (1 : ℝ) 2) (hτ : |τ| ≤ 1) :
    ‖χ.LFunction (complexPoint σ τ) - χ.LFunction 1‖ ≤
      6 * (q : ℝ) * ‖complexPoint σ τ - 1‖ := by
  let S : Set ℂ := Complex.re ⁻¹' Set.Icc (1 : ℝ) 2 ∩
    Complex.im ⁻¹' Set.Icc (-1 : ℝ) 1
  have hconvex : Convex ℝ S :=
    ((convex_Icc (1 : ℝ) 2).linear_preimage Complex.reLm).inter
      ((convex_Icc (-1 : ℝ) 1).linear_preimage Complex.imLm)
  have hmem : complexPoint σ τ ∈ S := by
    change (complexPoint σ τ).re ∈ Set.Icc (1 : ℝ) 2 ∧
      (complexPoint σ τ).im ∈ Set.Icc (-1 : ℝ) 1
    constructor
    · simpa [complexPoint] using hσ
    · simpa [complexPoint] using abs_le.mp hτ
  have hone : (1 : ℂ) ∈ S := by simp [S]
  have hd : ∀ z ∈ S, DifferentiableAt ℂ χ.LFunction z := by
    intro z _
    exact DirichletCharacter.differentiableAt_LFunction χ z (Or.inr hχ)
  have hb : ∀ z ∈ S, ‖deriv χ.LFunction z‖ ≤ 6 * (q : ℝ) := by
    intro z hz
    have hz' : z.re ∈ Set.Icc (1 : ℝ) 2 ∧ z.im ∈ Set.Icc (-1 : ℝ) 1 := hz
    have him : |z.im| ≤ 1 := abs_le.mpr hz'.2
    have hw : ‖deriv χ.LFunction z‖ ≤ 2 * (q : ℝ) * (|z.im| + 2) := by
      simpa only [point_re_im z] using
        (hW q χ hχ z.re z.im hz'.1.1 hz'.1.2).2
    calc
      _ ≤ 2 * (q : ℝ) * (|z.im| + 2) := hw
      _ ≤ 2 * (q : ℝ) * (1 + 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 6 * (q : ℝ) := by ring
  exact Convex.norm_image_sub_le_of_norm_deriv_le hd hb hconvex hone hmem

/-- All L-specific assumptions except the square factor already occur
in the growth statement and Mathlib's three-four-one theorem. -/
theorem l_quotient_le_of_square_factor
    (hW : nonPrincipalCharacterGrowth) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (τ : ℝ)
    {M : ℝ} (hM : 1 ≤ M)
    (hquad : ∀ σ : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖(χ ^ (2 : ℕ)).LFunction (complexPoint σ (2 * τ))‖ ≤ M)
    {σ : ℝ} (hσ : 1 < σ) (hσ₂ : σ ≤ 2) :
    ‖lQuotient χ σ τ‖ ≤ 128 * (2 * (q : ℝ) * (|τ| + 2)) ^ (4 : ℕ) * M := by
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  let D : ℝ := 2 * (q : ℝ) * (|τ| + 2)
  let F : ℝ → ℂ := fun u => χ.LFunction (complexPoint (1 + u) τ)
  have hQ : (1 : ℝ) ≤ |τ| + 2 := by linarith [abs_nonneg τ]
  have hR : (1 : ℝ) ≤ (q : ℝ) * (|τ| + 2) :=
    one_le_mul_of_one_le_of_one_le hq hQ
  have hD : 1 ≤ D := by dsimp [D]; nlinarith [hR]
  have hLip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      ‖F u - F v‖ ≤ D * |u - v| := by
    intro u hu v hv
    have hh := norm_LFunction_sub_horizontal hW χ hχ
      (σ₁ := 1 + u) (σ₂ := 1 + v) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      ⟨by linarith [hv.1], by linarith [hv.2]⟩ τ
    simpa only [show (1 + u) - (1 + v) = u - v by ring] using hh
  have hProd : ∀ u : ℝ, 0 < u → u ≤ 1 →
      u ^ (3 : ℕ) ≤ 8 * M * ‖F u‖ ^ (4 : ℕ) := by
    intro u hu hu1
    exact l_function_three_four_one_scaled χ hu hu1 τ
      (hquad (1 + u) (by linarith) (by linarith))
  have hu : σ - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hz : ‖deriv χ.LFunction (complexPoint σ τ)‖ ≤ D :=
    (hW q χ hχ σ τ hσ.le hσ₂).2
  have h := three_four_one_quotient_bound F hD hM hLip hProd hu hz
  simpa only [F, D, lQuotient, show 1 + (σ - 1) = σ by ring] using h

/-- Reusing the existing Mellin growth bound. It avoids a new estimate
of finite Euler factors and applies to every χ. -/
theorem norm_l_function_double_le_far {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {σ τ : ℝ}
    (hσ : 1 ≤ σ) (hσ₂ : σ ≤ 2)
    (hτ : 1 / (1152 * (q : ℝ) ^ (2 : ℕ)) ≤ |τ|) :
    ‖χ.LFunction (complexPoint σ (2 * τ))‖ ≤
      1368 * (q : ℝ) ^ (2 : ℕ) * (|τ| + 2) := by
  have hqN : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hqN
  have hqpos : 0 < (q : ℝ) := zero_lt_one.trans_le hq
  have hrpos : 0 < 1 / (1152 * (q : ℝ) ^ (2 : ℕ)) := by positivity
  have hτpos : 0 < |τ| := hrpos.trans_le hτ
  let s : ℂ := complexPoint σ (2 * τ)
  have hsre : s.re = σ := by simp [s, complexPoint]
  have hsim : s.im = 2 * τ := by simp [s, complexPoint]
  have hsre0 : 0 < s.re := by rw [hsre]; linarith
  have hsim0 : s.im ≠ 0 := by
    rw [hsim]
    exact mul_ne_zero (by norm_num) (abs_pos.mp hτpos)
  have hraw : ‖χ.LFunction s‖ ≤
      ‖s‖ * (1 / ‖s - 1‖ + (2 * (q : ℝ) + 1) / σ) := by
    rw [LambertDigits.PrimeInputs.l_function_eq_l_abel_extension hqN χ hsre0 hsim0]
    simpa only [hsre] using LambertDigits.PrimeInputs.norm_l_abel_extension_le hqN χ hsre0
  have hden : 2 * |τ| ≤ ‖s - 1‖ := by
    have hh := Complex.abs_im_le_norm (s - 1)
    simpa [s, complexPoint, abs_mul] using hh
  have hdenpos : 0 < ‖s - 1‖ :=
    (mul_pos (by norm_num : (0 : ℝ) < 2) hτpos).trans_le hden
  have hτmul : 1 ≤ |τ| * (1152 * (q : ℝ) ^ (2 : ℕ)) :=
    (div_le_iff₀ (by positivity : 0 < 1152 * (q : ℝ) ^ (2 : ℕ))).mp hτ
  have hinv : 1 / ‖s - 1‖ ≤ 576 * (q : ℝ) ^ (2 : ℕ) := by
    apply (div_le_iff₀ hdenpos).mpr
    have hm := mul_le_mul_of_nonneg_left hden
      (by positivity : 0 ≤ 576 * (q : ℝ) ^ (2 : ℕ))
    nlinarith
  have hrest : (2 * (q : ℝ) + 1) / σ ≤ 3 * (q : ℝ) := by
    calc
      _ ≤ 2 * (q : ℝ) + 1 := div_le_self (by positivity) hσ
      _ ≤ 3 * (q : ℝ) := by linarith
  have hnorm : ‖s‖ ≤ 2 * (|τ| + 2) := by
    calc
      ‖s‖ ≤ |σ| + |2 * τ| := point_norm_le σ (2 * τ)
      _ = σ + 2 * |τ| := by rw [abs_of_nonneg (by linarith : 0 ≤ σ), abs_mul]; norm_num
      _ ≤ 2 * (|τ| + 2) := by linarith
  have hqsq : (q : ℝ) ≤ (q : ℝ) ^ (2 : ℕ) := by
    nlinarith [mul_nonneg hqpos.le (sub_nonneg.mpr hq)]
  calc
    ‖χ.LFunction (complexPoint σ (2 * τ))‖ ≤
        ‖s‖ * (1 / ‖s - 1‖ + (2 * (q : ℝ) + 1) / σ) := hraw
    _ ≤ (2 * (|τ| + 2)) * (576 * (q : ℝ) ^ (2 : ℕ) + 3 * (q : ℝ)) :=
      mul_le_mul hnorm (add_le_add hinv hrest) (by positivity) (by positivity)
    _ ≤ (2 * (|τ| + 2)) * (579 * (q : ℝ) ^ (2 : ℕ)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = 1158 * ((q : ℝ) ^ (2 : ℕ) * (|τ| + 2)) := by ring
    _ ≤ 1368 * ((q : ℝ) ^ (2 : ℕ) * (|τ| + 2)) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

/-- The real boundary lower bound controls an explicit small neighborhood. -/
theorem norm_l_function_ge_near_one
    (hL1 : realL1LowerBound) (hW : nonPrincipalCharacterGrowth)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hquad : χ ^ (2 : ℕ) = 1) {σ τ : ℝ}
    (hσ : 1 ≤ σ) (hσ₂ : σ ≤ 2)
    (hu : σ - 1 ≤ 1 / (1152 * (q : ℝ) ^ (2 : ℕ)))
    (hτ : |τ| ≤ 1 / (1152 * (q : ℝ) ^ (2 : ℕ))) :
    1 / (72 * (q : ℝ)) ≤ ‖χ.LFunction (complexPoint σ τ)‖ := by
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hqpos : 0 < (q : ℝ) := zero_lt_one.trans_le hq
  let r : ℝ := 1 / (1152 * (q : ℝ) ^ (2 : ℕ))
  have hrle : r ≤ 1 := by
    dsimp [r]
    apply (div_le_one (by positivity : 0 < 1152 * (q : ℝ) ^ (2 : ℕ))).mpr
    have hh : (1 : ℝ) ≤ (q : ℝ) ^ (2 : ℕ) := one_le_pow₀ hq
    nlinarith
  have hτone : |τ| ≤ 1 := hτ.trans hrle
  have hdist : ‖complexPoint σ τ - 1‖ ≤ 2 * r := by
    rw [point_sub_one]
    apply (point_norm_le (σ - 1) τ).trans
    rw [abs_of_nonneg (sub_nonneg.mpr hσ)]
    change σ - 1 + |τ| ≤ 2 * r
    change σ - 1 ≤ r at hu
    change |τ| ≤ r at hτ
    linarith
  have hd := norm_LFunction_sub_one hW χ hχ ⟨hσ, hσ₂⟩ hτone
  have hdiff : ‖χ.LFunction (complexPoint σ τ) - χ.LFunction 1‖ ≤
      1 / (96 * (q : ℝ)) := by
    calc
      _ ≤ 6 * (q : ℝ) * ‖complexPoint σ τ - 1‖ := hd
      _ ≤ 6 * (q : ℝ) * (2 * r) :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = 1 / (96 * (q : ℝ)) := by
        dsimp [r]
        field_simp [hqpos.ne']
        <;> ring
  have htri : ‖χ.LFunction 1‖ ≤ ‖χ.LFunction (complexPoint σ τ)‖ +
      ‖χ.LFunction (complexPoint σ τ) - χ.LFunction 1‖ := by
    calc
      ‖χ.LFunction 1‖ = ‖χ.LFunction (complexPoint σ τ) -
          (χ.LFunction (complexPoint σ τ) - χ.LFunction 1)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  have hconst : 1 / (72 * (q : ℝ)) + 1 / (96 * (q : ℝ)) ≤
      1 / (36 * (q : ℝ)) := by
    calc
      _ = ((1 / 72 : ℝ) + 1 / 96) / (q : ℝ) := by
        field_simp [hqpos.ne']
      _ ≤ (1 / 36 : ℝ) / (q : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) hqpos.le
      _ = _ := by field_simp [hqpos.ne']
  have hlo := hL1 q χ hχ hquad
  linarith

private theorem monomial_seven_bound {x y c : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hc : c ≤ 3000000) {a b : ℕ} (ha : a ≤ 7) (hb : b ≤ 7) :
    c * x ^ a * y ^ b ≤ 3000000 * (x * y) ^ (7 : ℕ) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have hxa : x ^ a ≤ x ^ (7 : ℕ) := pow_le_pow_right₀ hx ha
  have hyb : y ^ b ≤ y ^ (7 : ℕ) := pow_le_pow_right₀ hy hb
  calc
    _ ≤ (3000000 * x ^ (7 : ℕ)) * y ^ (7 : ℕ) :=
      mul_le_mul (mul_le_mul hc hxa (pow_nonneg hx0 _) (by norm_num)) hyb
        (pow_nonneg hy0 _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

private theorem lQuotient_from_lower
    (hW : nonPrincipalCharacterGrowth) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {σ τ a : ℝ} (hσ : 1 ≤ σ) (hσ₂ : σ ≤ 2)
    (ha : 0 < a) (hlo : a ≤ ‖χ.LFunction (complexPoint σ τ)‖) :
    ‖lQuotient χ σ τ‖ ≤ (2 * (q : ℝ) * (|τ| + 2)) / a := by
  rw [lQuotient, norm_div]
  exact (div_le_div_of_nonneg_right (hW q χ hχ σ τ hσ hσ₂).2 (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left (by positivity) ha hlo)

/-- Combining all character cases. The additional larger constant
3000000 pays for reusing the existing Mellin bound. Exactly the boundary
lower bound and nonprincipal growth remain. -/
theorem small_l_quotient_bound_from_l1_and_growth
    (hL1 : realL1LowerBound) (hW : nonPrincipalCharacterGrowth) :
    smallLQuotientBound := by
  refine ⟨3000000, by norm_num, ?_⟩
  intro q _ χ hχ σ τ hσ hσ₂
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hqpos : 0 < (q : ℝ) := zero_lt_one.trans_le hq
  have hQ : (1 : ℝ) ≤ |τ| + 2 := by linarith [abs_nonneg τ]
  let r : ℝ := 1 / (1152 * (q : ℝ) ^ (2 : ℕ))
  by_cases hquad : χ ^ (2 : ℕ) = 1
  · by_cases hτ : |τ| ≤ r
    · by_cases hu : σ - 1 ≤ r
      · have hlo := norm_l_function_ge_near_one hL1 hW χ hχ hquad hσ.le hσ₂ hu hτ
        have h := lQuotient_from_lower hW χ hχ hσ.le hσ₂
          (by positivity : 0 < 1 / (72 * (q : ℝ))) hlo
        calc
          ‖lQuotient χ σ τ‖ ≤ (2 * (q : ℝ) * (|τ| + 2)) / (1 / (72 * (q : ℝ))) := h
          _ = 144 * (q : ℝ) ^ (2 : ℕ) * (|τ| + 2) ^ (1 : ℕ) := by
            field_simp [hqpos.ne']; ring
          _ ≤ _ := monomial_seven_bound hq hQ (by norm_num) (by decide) (by decide)
      · have hur : r ≤ σ - 1 := (lt_of_not_ge hu).le
        have he := norm_LFunction_ge_half_offset χ
          (u := σ - 1) (by linarith) (by linarith) τ
        have hlo : 1 / (2304 * (q : ℝ) ^ (2 : ℕ)) ≤
            ‖χ.LFunction (complexPoint σ τ)‖ := by
          calc
            _ = r / 2 := by dsimp [r]; field_simp [hqpos.ne']; ring
            _ ≤ (σ - 1) / 2 := div_le_div_of_nonneg_right hur (by norm_num)
            _ ≤ _ := by simpa only [show 1 + (σ - 1) = σ by ring] using he
        have h := lQuotient_from_lower hW χ hχ hσ.le hσ₂
          (by positivity : 0 < 1 / (2304 * (q : ℝ) ^ (2 : ℕ))) hlo
        calc
          ‖lQuotient χ σ τ‖ ≤ (2 * (q : ℝ) * (|τ| + 2)) /
              (1 / (2304 * (q : ℝ) ^ (2 : ℕ))) := h
          _ = 4608 * (q : ℝ) ^ (3 : ℕ) * (|τ| + 2) ^ (1 : ℕ) := by
            field_simp [hqpos.ne']; ring
          _ ≤ _ := monomial_seven_bound hq hQ (by norm_num) (by decide) (by decide)
    · have hrτ : r ≤ |τ| := (lt_of_not_ge hτ).le
      have hM : 1 ≤ 1368 * (q : ℝ) ^ (2 : ℕ) * (|τ| + 2) := by
        have hm : (1 : ℝ) ≤ (q : ℝ) ^ (2 : ℕ) * (|τ| + 2) :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq) hQ
        nlinarith
      have hfactor : ∀ v : ℝ, 1 ≤ v → v ≤ 2 →
          ‖(χ ^ (2 : ℕ)).LFunction (complexPoint v (2 * τ))‖ ≤
            1368 * (q : ℝ) ^ (2 : ℕ) * (|τ| + 2) := by
        intro v hv hv₂
        exact norm_l_function_double_le_far (χ ^ (2 : ℕ)) hv hv₂ hrτ
      have h := l_quotient_le_of_square_factor hW χ hχ τ hM hfactor hσ hσ₂
      calc
        ‖lQuotient χ σ τ‖ ≤ 128 * (2 * (q : ℝ) * (|τ| + 2)) ^ (4 : ℕ) *
            (1368 * (q : ℝ) ^ (2 : ℕ) * (|τ| + 2)) := h
        _ = 2801664 * (q : ℝ) ^ (6 : ℕ) * (|τ| + 2) ^ (5 : ℕ) := by ring
        _ ≤ _ := monomial_seven_bound hq hQ (by norm_num) (by decide) (by decide)
  · have hM : 1 ≤ 2 * (q : ℝ) * (|τ| + 2) := by
      have hm := one_le_mul_of_one_le_of_one_le hq hQ
      nlinarith
    have hfactor : ∀ v : ℝ, 1 ≤ v → v ≤ 2 →
        ‖(χ ^ (2 : ℕ)).LFunction (complexPoint v (2 * τ))‖ ≤
          2 * (q : ℝ) * (|τ| + 2) := by
      intro v hv hv₂
      have h := (hW q (χ ^ (2 : ℕ)) hquad v (2 * τ) hv hv₂).1
      apply h.trans
      rw [abs_mul]
      norm_num
      nlinarith
    have h := l_quotient_le_of_square_factor hW χ hχ τ hM hfactor hσ hσ₂
    calc
      ‖lQuotient χ σ τ‖ ≤ 128 * (2 * (q : ℝ) * (|τ| + 2)) ^ (4 : ℕ) *
          (2 * (q : ℝ) * (|τ| + 2)) := h
      _ = 4096 * (q : ℝ) ^ (5 : ℕ) * (|τ| + 2) ^ (5 : ℕ) := by ring
      _ ≤ _ := monomial_seven_bound hq hQ (by norm_num) (by decide) (by decide)

#print axioms three_four_one_norm_lower_bound
#print axioms three_four_one_quotient_bound
#print axioms norm_LFunction_le_one_add_inv
#print axioms norm_l_function_three_four_one
#print axioms norm_LFunction_ge_half_offset
#print axioms norm_LFunction_sub_horizontal
#print axioms norm_LFunction_sub_one
#print axioms l_quotient_le_of_square_factor
#print axioms norm_l_function_double_le_far
#print axioms norm_l_function_ge_near_one
#print axioms small_l_quotient_bound_from_l1_and_growth

end LambertDigits.Primes.SiegelWalfisz
