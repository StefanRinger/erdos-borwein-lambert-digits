module

public import LambertDigits.Primes.SiegelWalfisz.LambertDefinitions
public import LambertDigits.Primes.SiegelWalfisz.AbelKernel
public import LambertDigits.Primes.SiegelWalfisz.CharacterKernel
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
public import Mathlib.Tactic.FieldSimp

/-! # Real L-values at one: regularized Lambert series

Infinite sums are used only in regions of absolute convergence.
Neither the boundary series chi(n)/n nor the unregularized remainder at
sigma=1 is presented as a `tsum`.

Short modified proof patterns come from Mathlib at commit
0df444a360eaa60ab8c11dca51a86af692955474:
* NumberTheory/LSeries/Nonvanishing.lean: Copyright (c) 2024 Michael Stoll;
  Authors: Michael Stoll, David Loeffler. The local transparency option and
  prime-factor reduction in `one_le_zetaMul_prime_even_pow` were adapted.
* NumberTheory/TsumDivisorsAntidiagonal.lean: Copyright (c) 2025 Chris Birkbeck;
  Authors: Chris Birkbeck. Reordering over a sigma type and divisors of
  the Lambert series was adapted.
These portions retain the Apache License 2.0; see THIRD_PARTY.md.
-/

public section

set_option autoImplicit false

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Primes.SiegelWalfisz

open scoped ComplexOrder

theorem l1TestScale_pos (q : ℕ) [NeZero q] : 0 < l1TestScale q := by
  have hq : 0 < (q : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  dsimp [l1TestScale]
  positivity

theorem l1TestScale_eq_sq (q : ℕ) :
    l1TestScale q = (6 * (q : ℝ)) ^ (2 : ℕ) := by
  dsimp [l1TestScale]
  ring

/-- A small adapter to the existing arithmetic convolution in Mathlib. -/
theorem lambertCoeff_eq_zetaMul {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    lambertCoeff χ n = χ.zetaMul n := by
  rw [DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply]
  unfold lambertCoeff
  apply Finset.sum_congr rfl
  intro d hd
  exact χ.apply_eq_toArithmeticFunction_apply (Nat.pos_of_mem_divisors hd).ne'

/-- Nonnegativity is not reproved: Mathlib already provides it. -/
theorem lambert_coeff_positive : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ (2 : ℕ) = 1 →
    ∀ n : ℕ, 0 ≤ (lambertCoeff χ n).re) := by
  intro q _ χ hχ n
  rw [lambertCoeff_eq_zetaMul]
  exact (Complex.nonneg_iff.mp (DirichletCharacter.zetaMul_nonneg hχ n)).1

set_option backward.isDefEq.respectTransparency.types false in
/-- At an even prime exponent, the local factor is at least one.
The three values 0, 1, -1 of a real character are treated separately. -/
theorem one_le_zetaMul_prime_even_pow {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hχ : χ ^ (2 : ℕ) = 1) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (1 : ℂ) ≤ χ.zetaMul (p ^ (2 * k)) := by
  simp only [DirichletCharacter.zetaMul, toArithmeticFunction,
    ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.coe_mk,
    Nat.sum_divisors_prime_pow hp, pow_eq_zero_iff', hp.ne_zero, ne_eq,
    false_and, ↓reduceIte, Nat.cast_pow, map_pow]
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ p with h | h | h
  · rw [h]
    calc
      (1 : ℂ) = (0 : ℂ) ^ (0 : ℕ) := by simp
      _ ≤ ∑ i ∈ Finset.range (2 * k + 1), (0 : ℂ) ^ i := by
        apply Finset.single_le_sum
        · intro i hi
          exact pow_nonneg (le_refl (0 : ℂ)) _
        · simp
  · simp only [h, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    apply Complex.le_def.mpr
    constructor
    · simp only [Complex.one_re, Complex.natCast_re]
      exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
    · simp
  · have hodd : ¬ Even (2 * k + 1) := by
      exact Nat.not_even_iff_odd.mpr ⟨k, by omega⟩
    simp only [h, neg_one_geom_sum, hodd, ↓reduceIte, le_refl]

/-- Multiplicative combination of the even prime exponents of a square. -/
theorem lambert_square_coeff : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ (2 : ℕ) = 1 →
    ∀ m : ℕ, 1 ≤ m → 1 ≤ (lambertCoeff χ (m ^ (2 : ℕ))).re) := by
  intro q _ χ hχ m hm
  rw [lambertCoeff_eq_zetaMul]
  have hm0 : m ≠ 0 := by omega
  have hfull : (1 : ℂ) ≤ χ.zetaMul (m ^ (2 : ℕ)) := by
    rw [χ.isMultiplicative_zetaMul.multiplicative_factorization _
      (pow_ne_zero 2 hm0)]
    change (1 : ℂ) ≤ ∏ p ∈ (m ^ (2 : ℕ)).factorization.support,
      χ.zetaMul (p ^ (m ^ (2 : ℕ)).factorization p)
    apply Finset.one_le_prod₀
    intro p hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors
      (by simpa only [Nat.support_factorization] using hp)
    have he : (m ^ (2 : ℕ)).factorization p = 2 * m.factorization p := by
      simp only [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
    rw [he]
    exact one_le_zetaMul_prime_even_pow hχ hp' _
  exact (Complex.le_def.mp hfull).1

/-- For absolute convergence, the elementary divisor-count bound suffices. -/
theorem norm_lambertCoeff_le {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖lambertCoeff χ n‖ ≤ (n : ℝ) := by
  calc
    ‖lambertCoeff χ n‖ ≤ ∑ d ∈ n.divisors, ‖χ (d : ZMod q)‖ := by
      exact norm_sum_le _ _
    _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := by
      exact Finset.sum_le_sum fun d _ => χ.norm_le_one _
    _ = (n.divisors.card : ℝ) := by simp
    _ ≤ (n : ℝ) := by exact_mod_cast Nat.card_divisors_le_self n

theorem lambertDenominator_pos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < Real.exp (((n + 1 : ℕ) : ℝ) / x) - 1 := by
  apply sub_pos.mpr
  apply Real.one_lt_exp_iff.mpr
  exact div_pos (by positivity) hx

/-- For sigma >= 1, the power factor of the regularized series is at most one. -/
theorem norm_lambertTerm_le_reciprocal {q : ℕ}
    (χ : DirichletCharacter ℂ q) {x σ : ℝ} (hx : 0 < x) (hσ : 1 ≤ σ)
    (n : ℕ) :
    ‖lambertTerm χ x σ n‖ ≤
      1 / (Real.exp (((n + 1 : ℕ) : ℝ) / x) - 1) := by
  have hn0 : 0 ≤ ((n + 1 : ℕ) : ℝ) := by positivity
  have hn1 : 1 ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
  have hd := lambertDenominator_pos hx n
  have hp0 : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ (1 - σ) :=
    Real.rpow_nonneg hn0 _
  have hp1 : ((n + 1 : ℕ) : ℝ) ^ (1 - σ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  rw [lambertTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hp0 hd.le)]
  calc
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ (1 - σ) /
        (Real.exp (((n + 1 : ℕ) : ℝ) / x) - 1) :=
      mul_le_of_le_one_left (div_nonneg hp0 hd.le) (χ.norm_le_one _)
    _ ≤ _ := div_le_div_of_nonneg_right hp1 hd.le

/-- A geometric majorant with the existing exponential weight.

Identity exp(-n/x) exp((n+1)/x) = exp(1/x) makes the denominator comparison
elementary; the index shift by one is retained explicitly.
-/
theorem lambertReciprocal_le_geometric {x : ℝ} (hx : 0 < x) (n : ℕ) :
    1 / (Real.exp (((n + 1 : ℕ) : ℝ) / x) - 1) ≤
      (Real.exp (-(n : ℝ) / x)) / (Real.exp (1 / x) - 1) := by
  have hd := lambertDenominator_pos hx n
  have hd0 : 0 < Real.exp (1 / x) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (one_div_pos.mpr hx))
  have he : Real.exp (-(n : ℝ) / x) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    rw [neg_div]
    exact neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg n) hx.le)
  have hproduct : Real.exp (-(n : ℝ) / x) *
      Real.exp (((n + 1 : ℕ) : ℝ) / x) = Real.exp (1 / x) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  apply (div_le_div_iff₀ hd hd0).mpr
  nlinarith [hproduct, he]

theorem norm_lambertTerm_le_geometric {q : ℕ}
    (χ : DirichletCharacter ℂ q) {x σ : ℝ} (hx : 0 < x) (hσ : 1 ≤ σ)
    (n : ℕ) :
    ‖lambertTerm χ x σ n‖ ≤
      (Real.exp (-(n : ℝ) / x)) / (Real.exp (1 / x) - 1) :=
  (norm_lambertTerm_le_reciprocal χ hx hσ n).trans
    (lambertReciprocal_le_geometric hx n)

/-- Geometric summability as an adapter of an existing Mathlib theorem. -/
theorem lambertGeometricSummable {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ => Real.exp (-(n : ℝ) / x)) := by
  apply (Real.summable_exp_nat_mul_iff.mpr
    (show -1 / x < 0 from div_neg_of_neg_of_pos (by norm_num) hx)).congr
  intro n
  congr 1
  ring

/-- An absolutely convergent regularized Lambert series, also at the boundary sigma=1. -/
theorem lambert_regularized_summable : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (x σ : ℝ),
    0 < x → 1 ≤ σ → Summable (lambertTerm χ x σ)) := by
  intro q _ χ x σ hx hσ
  apply ((lambertGeometricSummable hx).div_const
    (Real.exp (1 / x) - 1)).of_norm_bounded
  exact norm_lambertTerm_le_geometric χ hx hσ

theorem summable_nat_mul_exp_truncation {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ => (n : ℝ) * Real.exp (-(n : ℝ) / x)) := by
  apply (Real.summable_pow_mul_exp_neg_nat_mul 1 (one_div_pos.mpr hx)).congr
  intro n
  simp only [pow_one]
  congr 2
  ring

/-- The convolution coefficients are linearly bounded; the remainder is geometric. -/
theorem lambert_series_summable : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ), 0 < x →
    Summable (fun n : ℕ => lambertCoeff χ (n + 1) *
      (Real.exp (-((n + 1 : ℕ) : ℝ) / x) : ℂ))) := by
  intro q _ χ x hx
  have hs : Summable (fun n : ℕ => ((n : ℝ) + 1) * (Real.exp (-(n : ℝ) / x))) := by
    apply ((summable_nat_mul_exp_truncation hx).add
      (lambertGeometricSummable hx)).congr
    intro n
    ring
  apply hs.of_norm_bounded
  intro n
  have hshift : Real.exp (-((n + 1 : ℕ) : ℝ) / x) ≤
      (Real.exp (-(n : ℝ) / x)) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ hx.le
    push_cast
    linarith
  calc
    ‖lambertCoeff χ (n + 1) * (Real.exp (-((n + 1 : ℕ) : ℝ) / x) : ℂ)‖
        = ‖lambertCoeff χ (n + 1)‖ * Real.exp (-((n + 1 : ℕ) : ℝ) / x) := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (Real.exp_pos _)]
    _ ≤ ((n + 1 : ℕ) : ℝ) * Real.exp (-((n + 1 : ℕ) : ℝ) / x) :=
      mul_le_mul_of_nonneg_right (norm_lambertCoeff_le χ _) (Real.exp_pos _).le
    _ ≤ ((n : ℝ) + 1) * (Real.exp (-(n : ℝ) / x)) := by
      push_cast at hshift ⊢
      exact mul_le_mul_of_nonneg_left hshift (by positivity)

/-- At x=(6q)^2, the first 6q squares already contribute at least 2q. -/
theorem lambert_square_bound : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ (2 : ℕ) = 1 →
    2 * (q : ℝ) ≤ (lambertS χ (l1TestScale q)).re) := by
  intro q _ χ hχ
  let x : ℝ := l1TestScale q
  let r : ℕ → ℝ := fun n => (lambertCoeff χ (n + 1)).re *
    Real.exp (-((n + 1 : ℕ) : ℝ) / x)
  have hx : 0 < x := l1TestScale_pos q
  have hsC := lambert_series_summable q χ x hx
  have hsR : Summable r := by
    simpa only [r, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] using (Complex.hasSum_re hsC.hasSum).summable
  have hreal : (lambertS χ x).re = ∑' n : ℕ, r n := by
    rw [lambertS, Complex.re_tsum hsC]
    congr 1
    funext n
    simp only [r, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  have hr : ∀ n : ℕ, 0 ≤ r n := by
    intro n
    exact mul_nonneg (lambert_coeff_positive q χ hχ _) (Real.exp_pos _).le
  have hindex : ∀ i : ℕ, ((i + 1) ^ (2 : ℕ) - 1) + 1 = (i + 1) ^ (2 : ℕ) := by
    intro i
    apply Nat.sub_add_cancel
    exact one_le_pow₀ (Nat.succ_le_succ (Nat.zero_le i))
  have hinj : Function.Injective (fun i : ℕ => (i + 1) ^ (2 : ℕ) - 1) := by
    intro i j hij
    have hh := congrArg (fun n : ℕ => n + 1) hij
    rw [hindex i, hindex j] at hh
    have hh' := (sq_eq_sq₀ (Nat.zero_le (i + 1)) (Nat.zero_le (j + 1))).mp hh
    omega
  have hexp : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    simpa only [one_div] using
      one_div_le_one_div_of_le (Real.exp_pos 1) Real.exp_one_lt_three.le
  have hterm : ∀ i ∈ Finset.range (6 * q),
      (1 / 3 : ℝ) ≤ r ((i + 1) ^ (2 : ℕ) - 1) := by
    intro i hi
    have hin : i + 1 ≤ 6 * q := Nat.succ_le_iff.mpr (Finset.mem_range.mp hi)
    have hir : ((i + 1 : ℕ) : ℝ) ≤ 6 * (q : ℝ) := by exact_mod_cast hin
    have hsq : ((i + 1 : ℕ) : ℝ) ^ (2 : ℕ) ≤ x := by
      have hh := mul_le_mul hir hir (by positivity : 0 ≤ ((i + 1 : ℕ) : ℝ))
        (by positivity : 0 ≤ 6 * (q : ℝ))
      dsimp only [x]
      rw [l1TestScale_eq_sq]
      nlinarith only [hh]
    have hdiv : (((i + 1) ^ (2 : ℕ) : ℕ) : ℝ) / x ≤ 1 := by
      apply (div_le_one hx).mpr
      simpa only [Nat.cast_pow] using hsq
    have he : Real.exp (-1) ≤
        Real.exp (-(((i + 1) ^ (2 : ℕ) : ℕ) : ℝ) / x) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div]
      linarith
    have hc : 1 ≤ (lambertCoeff χ ((i + 1) ^ (2 : ℕ))).re :=
      lambert_square_coeff q χ hχ (i + 1) (Nat.succ_le_succ (Nat.zero_le i))
    dsimp only [r]
    rw [hindex i]
    exact (hexp.trans he).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le hc)
  have hfinite : 2 * (q : ℝ) ≤
      ∑ i ∈ Finset.range (6 * q), r ((i + 1) ^ (2 : ℕ) - 1) := by
    calc
      2 * (q : ℝ) = ∑ _i ∈ Finset.range (6 * q), (1 / 3 : ℝ) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Nat.cast_mul, Nat.cast_ofNat]
        ring
      _ ≤ _ := Finset.sum_le_sum hterm
  have hsub : (∑ i ∈ Finset.range (6 * q), r ((i + 1) ^ (2 : ℕ) - 1)) ≤
      ∑' n : ℕ, r n := by
    have hh := hsR.sum_le_tsum
      ((Finset.range (6 * q)).image (fun i => (i + 1) ^ (2 : ℕ) - 1))
      (fun n _ => hr n)
    rwa [Finset.sum_image hinj.injOn] at hh
  calc
    2 * (q : ℝ) ≤ ∑' n : ℕ, r n := hfinite.trans hsub
    _ = (lambertS χ (l1TestScale q)).re := hreal.symm

/-- Geometric Lambert convolution. The double series is absolutely
summable; the existing Mathlib equivalence reorders it by the product of indices. -/
theorem lambert_geometric_convolution {q : ℕ} (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' d : ℕ+, χ ((d : ℕ) : ZMod q) * z ^ (d : ℕ) / (1 - z ^ (d : ℕ))) =
      ∑' n : ℕ+, lambertCoeff χ (n : ℕ) * z ^ (n : ℕ) := by
  let F : ℕ+ × ℕ+ → ℂ := fun p =>
    χ ((p.1 : ℕ) : ZMod q) * z ^ ((p.1 : ℕ) * (p.2 : ℕ))
  have hs0 : Summable (fun p : ℕ+ × ℕ+ => z ^ ((p.1 : ℕ) * (p.2 : ℕ))) := by
    simpa only [pow_zero, one_mul] using summable_prod_mul_pow (0 : ℕ) hz
  have hs : Summable F := by
    apply hs0.norm.of_norm_bounded
    intro p
    dsimp only [F]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  have hrow (d : ℕ+) : (∑' m : ℕ+, F (d, m)) =
      χ ((d : ℕ) : ZMod q) * z ^ (d : ℕ) / (1 - z ^ (d : ℕ)) := by
    have hd : ‖z ^ (d : ℕ)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hz d.pos.ne'
    calc
      (∑' m : ℕ+, F (d, m)) =
          ∑' m : ℕ+, χ ((d : ℕ) : ZMod q) * (z ^ (d : ℕ)) ^ (m : ℕ) := by
        apply tsum_congr
        intro m
        simp only [F, pow_mul]
      _ = ∑' m : ℕ, χ ((d : ℕ) : ZMod q) * (z ^ (d : ℕ)) ^ (m + 1) :=
        tsum_pnat_eq_tsum_succ
          (f := fun m : ℕ => χ ((d : ℕ) : ZMod q) * (z ^ (d : ℕ)) ^ m)
      _ = ∑' m : ℕ,
          (χ ((d : ℕ) : ZMod q) * z ^ (d : ℕ)) * (z ^ (d : ℕ)) ^ m := by
        apply tsum_congr
        intro m
        rw [pow_succ']
        ring
      _ = (χ ((d : ℕ) : ZMod q) * z ^ (d : ℕ)) * (1 - z ^ (d : ℕ))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hd]
      _ = _ := by rw [div_eq_mul_inv]
  have hsig : Summable (fun c : (Σ n : ℕ+, Nat.divisorsAntidiagonal (n : ℕ)) =>
      F (sigmaAntidiagonalEquivProd c)) :=
    hs.comp_injective sigmaAntidiagonalEquivProd.injective
  calc
    (∑' d : ℕ+, χ ((d : ℕ) : ZMod q) * z ^ (d : ℕ) / (1 - z ^ (d : ℕ))) =
        ∑' d : ℕ+, ∑' m : ℕ+, F (d, m) := tsum_congr fun d => (hrow d).symm
    _ = ∑' p : ℕ+ × ℕ+, F p := hs.tsum_prod.symm
    _ = ∑' c : (Σ n : ℕ+, Nat.divisorsAntidiagonal (n : ℕ)),
        F (sigmaAntidiagonalEquivProd c) := (sigmaAntidiagonalEquivProd.tsum_eq F).symm
    _ = ∑' n : ℕ+, ∑' c : Nat.divisorsAntidiagonal (n : ℕ),
        F (sigmaAntidiagonalEquivProd ⟨n, c⟩) := hsig.tsum_sigma
    _ = ∑' n : ℕ+, lambertCoeff χ (n : ℕ) * z ^ (n : ℕ) := by
      apply tsum_congr
      intro n
      simp only [F, sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors,
        Equiv.coe_fn_mk, PNat.mk_coe, tsum_fintype, Finset.univ_eq_attach]
      rw [(n : ℕ).divisorsAntidiagonal.sum_attach
        (fun p : ℕ × ℕ => χ (p.1 : ZMod q) * z ^ (p.1 * p.2)),
        Nat.sum_divisorsAntidiagonal (fun d m => χ (d : ZMod q) * z ^ (d * m))]
      rw [lambertCoeff, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]

theorem exp_reciprocal_pow (x : ℝ) (n : ℕ) :
    (Real.exp (-1 / x) : ℂ) ^ n = (Real.exp (-(n : ℝ) / x) : ℂ) := by
  rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
  congr 2
  ring

theorem exp_reciprocal_lambert_ratio {x : ℝ} (hx : 0 < x) {n : ℕ}
    (hn : 0 < n) :
    (Real.exp (-1 / x) : ℂ) ^ n / (1 - (Real.exp (-1 / x) : ℂ) ^ n) =
      ((1 / (Real.exp ((n : ℝ) / x) - 1) : ℝ) : ℂ) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hE : 1 < Real.exp ((n : ℝ) / x) :=
    Real.one_lt_exp_iff.mpr (div_pos hnR hx)
  have hE0 := (Real.exp_pos ((n : ℝ) / x)).ne'
  have hE1 := (sub_pos.mpr hE).ne'
  have hI : 1 - (Real.exp ((n : ℝ) / x))⁻¹ ≠ 0 :=
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ hE)).ne'
  rw [exp_reciprocal_pow]
  have hratio : Real.exp (-(n : ℝ) / x) /
      (1 - Real.exp (-(n : ℝ) / x)) = 1 / (Real.exp ((n : ℝ) / x) - 1) := by
    simp only [neg_div, Real.exp_neg]
    field_simp [hE0, hE1, hI]
  exact_mod_cast hratio

/-- The analytic Lambert input from absolute Fubini and geometric series. -/
theorem lambert_convolution : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ), 0 < x →
    lambertH χ x 1 = lambertS χ x) := by
  intro q _ χ x hx
  have hz : ‖(Real.exp (-1 / x) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hx)
  have h := lambert_geometric_convolution χ hz
  rw [tsum_pnat_eq_tsum_succ (f := fun d : ℕ =>
    χ (d : ZMod q) * (Real.exp (-1 / x) : ℂ) ^ d /
      (1 - (Real.exp (-1 / x) : ℂ) ^ d)),
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ =>
      lambertCoeff χ n * (Real.exp (-1 / x) : ℂ) ^ n)] at h
  calc
    lambertH χ x 1 = ∑' n : ℕ,
        χ ((n + 1 : ℕ) : ZMod q) * (Real.exp (-1 / x) : ℂ) ^ (n + 1) /
          (1 - (Real.exp (-1 / x) : ℂ) ^ (n + 1)) := by
      unfold lambertH
      apply tsum_congr
      intro n
      rw [mul_div_assoc, exp_reciprocal_lambert_ratio hx (Nat.succ_pos n)]
      simp only [lambertTerm, sub_self, Real.rpow_zero]
    _ = ∑' n : ℕ, lambertCoeff χ (n + 1) * (Real.exp (-1 / x) : ℂ) ^ (n + 1) := h
    _ = lambertS χ x := by
      unfold lambertS
      apply tsum_congr
      intro n
      rw [exp_reciprocal_pow]

/-- The adapter from the complex LSeries convention to real powers. -/
theorem lSeriesTerm_real {q : ℕ} (χ : DirichletCharacter ℂ q)
    (σ : ℝ) (n : ℕ) :
    LSeries.term (fun m : ℕ => χ (m : ZMod q)) (σ : ℂ) (n + 1) =
      χ ((n + 1 : ℕ) : ZMod q) * ((((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
  rw [Real.rpow_neg (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ)) σ,
    Complex.ofReal_inv, Complex.ofReal_cpow (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ)) σ]
  simp only [Complex.ofReal_natCast, div_eq_mul_inv]

/-- This L-series is used exclusively in the region sigma>1. -/
theorem hasSum_LFunction_real {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun n : ℕ => χ ((n + 1 : ℕ) : ZMod q) *
      ((((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ)) (χ.LFunction (σ : ℂ)) := by
  have hσC : 1 < (σ : ℂ).re := hσ
  have hb : HasSum (LSeries.term (fun m : ℕ => χ (m : ZMod q)) (σ : ℂ))
      (χ.LFunction (σ : ℂ)) := by
    rw [χ.LFunction_eq_LSeries hσC]
    exact (χ.LSeriesSummable_of_one_lt_re hσC).hasSum
  have ht : HasSum (fun n : ℕ =>
      LSeries.term (fun m : ℕ => χ (m : ZMod q)) (σ : ℂ) (n + 1))
      (χ.LFunction (σ : ℂ)) := by
    apply (hasSum_nat_add_iff 1).mpr
    simpa only [Finset.sum_range_one, LSeries.term_zero, add_zero] using hb
  exact ht.congr_fun fun n => (lSeriesTerm_real χ σ n).symm

/-- The exact finite summand identity before taking any limit. -/
theorem lambertTerm_sub_lSeriesTerm {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 0 < x) (σ : ℝ) (n : ℕ) :
    lambertTerm χ x σ n - (x : ℂ) *
        (χ ((n + 1 : ℕ) : ZMod q) * ((((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ)) =
      -((((n + 1 : ℕ) : ℝ) ^ (1 - σ) *
        lambertKernel (((n + 1 : ℕ) : ℝ) / x)) • χ ((n + 1 : ℕ) : ZMod q)) := by
  have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hd := (lambertDenominator_pos hx n).ne'
  have hp := (Real.rpow_pos_of_pos hn σ).ne'
  have hr : ((n + 1 : ℕ) : ℝ) ^ (1 - σ) /
          (Real.exp (((n + 1 : ℕ) : ℝ) / x) - 1) -
          x * ((n + 1 : ℕ) : ℝ) ^ (-σ) =
        -(((n + 1 : ℕ) : ℝ) ^ (1 - σ) *
          lambertKernel (((n + 1 : ℕ) : ℝ) / x)) := by
    simp only [Real.rpow_sub hn 1 σ, Real.rpow_one,
      Real.rpow_neg hn.le σ, lambertKernel]
    field_simp [hn.ne', hx.ne', hd, hp]
    ring
  rw [Complex.real_smul]
  calc
    lambertTerm χ x σ n - (x : ℂ) *
        (χ ((n + 1 : ℕ) : ZMod q) * ((((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ)) =
        χ ((n + 1 : ℕ) : ZMod q) *
          (((((n + 1 : ℕ) : ℝ) ^ (1 - σ) /
              (Real.exp (((n + 1 : ℕ) : ℝ) / x) - 1) -
              x * ((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ)) := by
      unfold lambertTerm
      push_cast
      ring
    _ = χ ((n + 1 : ℕ) : ZMod q) *
        ((-(((n + 1 : ℕ) : ℝ) ^ (1 - σ) *
          lambertKernel (((n + 1 : ℕ) : ℝ) / x)) : ℝ) : ℂ) := by rw [hr]
    _ = _ := by push_cast; ring

/-- The uniform Abel bound: finite sums first, then two absolute series.
The conditionally convergent remainder series at sigma=1 does not occur
in this proof. -/
theorem lambert_abel_bound_of_partial_sum
    (hPartial : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ N : ℕ, ‖∑ n ∈ Finset.range N, χ ((n + 1 : ℕ) : ZMod q)‖ ≤ (q : ℝ))) : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ x : ℝ, 0 < x → ∀ σ : ℝ, 1 < σ →
      ‖lambertH χ x σ - (x : ℂ) * χ.LFunction (σ : ℂ)‖ ≤ (q : ℝ)) := by
  intro q _ χ hχ x hx σ hσ
  let w : ℕ → ℝ := fun n => (n : ℝ) ^ (1 - σ) * lambertKernel ((n : ℝ) / x)
  have hw : ∀ n : ℕ, 1 ≤ n → 0 ≤ w n := by
    intro n hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact mul_nonneg (Real.rpow_nonneg hnR.le _)
      (lambertKernel_nonneg (div_pos hnR hx))
  have hanti : AntitoneOn w (Set.Ici (1 : ℕ)) := by
    intro m hm n hn hmn
    have hmR : 0 < (m : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
    have hnR : 0 < (n : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    have hp : (n : ℝ) ^ (1 - σ) ≤ (m : ℝ) ^ (1 - σ) :=
      Real.rpow_le_rpow_of_nonpos hmR hmnR (by linarith)
    have hk : lambertKernel ((n : ℝ) / x) ≤ lambertKernel ((m : ℝ) / x) :=
      antitoneOn_lambertKernel (div_pos hmR hx) (div_pos hnR hx)
        (div_le_div_of_nonneg_right hmnR hx.le)
    exact mul_le_mul hp hk (lambertKernel_nonneg (div_pos hnR hx))
      (Real.rpow_nonneg hmR.le _)
  have hfirst : w 1 ≤ 1 := by
    simpa only [w, Nat.cast_one, Real.one_rpow, one_mul] using
      lambertKernel_le_one (one_div_pos.mpr hx)
  have hH : HasSum (lambertTerm χ x σ) (lambertH χ x σ) :=
    (lambert_regularized_summable q χ x σ hx hσ.le).hasSum
  have hL := hasSum_LFunction_real χ hσ
  have hlim := (hH.sub (hL.mul_left (x : ℂ))).tendsto_sum_nat.norm
  apply le_of_tendsto hlim
  apply Filter.Eventually.of_forall
  intro N
  have hfinite := norm_sum_range_smul_le_first_weight
    (fun n : ℕ => χ (n : ZMod q)) w (Nat.cast_nonneg q) hw hanti
    (hPartial q χ hχ) N
  have hid :
      (∑ n ∈ Finset.range N, (lambertTerm χ x σ n - (x : ℂ) *
        (χ ((n + 1 : ℕ) : ZMod q) * ((((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ)))) =
      -(∑ n ∈ Finset.range N, w (n + 1) • χ ((n + 1 : ℕ) : ZMod q)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    exact lambertTerm_sub_lSeriesTerm χ hx σ n
  rw [hid, norm_neg]
  exact hfinite.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hfirst (Nat.cast_nonneg q))

theorem continuous_lambertTerm {q : ℕ} (χ : DirichletCharacter ℂ q)
    (x : ℝ) (n : ℕ) : Continuous (fun σ : ℝ => lambertTerm χ x σ n) := by
  have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hp : Continuous (fun σ : ℝ => ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) := by
    simp_rw [Real.rpow_def_of_pos hn]
    exact Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))
  unfold lambertTerm
  exact continuous_const.mul
    (Complex.continuous_ofReal.comp (hp.div_const _))

/-- The limit from the right uses one fixed summable majorant.
There is no conditionally convergent boundary series here. -/
theorem lambert_limit : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ), 0 < x →
    Tendsto (fun σ : ℝ => lambertH χ x σ) (𝓝[>] (1 : ℝ))
      (𝓝 (lambertH χ x 1))) := by
  intro q _ χ x hx
  have hs : Summable (fun n : ℕ =>
      (Real.exp (-(n : ℝ) / x)) / (Real.exp (1 / x) - 1)) :=
    (lambertGeometricSummable hx).div_const _
  have ht : ∀ n : ℕ,
      Tendsto (fun σ : ℝ => lambertTerm χ x σ n)
        (𝓝[>] (1 : ℝ)) (𝓝 (lambertTerm χ x 1 n)) := by
    intro n
    exact ((continuous_lambertTerm χ x n).tendsto 1).mono_left
      nhdsWithin_le_nhds
  have hb : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), ∀ n : ℕ,
      ‖lambertTerm χ x σ n‖ ≤
        (Real.exp (-(n : ℝ) / x)) / (Real.exp (1 / x) - 1) := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    intro n
    exact norm_lambertTerm_le_geometric χ hx (le_of_lt hσ) n
  simpa only [lambertH] using
    tendsto_tsum_of_dominated_convergence hs ht hb

/-- By continuity at one, the error previously assumed only for sigma>1 also holds there. -/
theorem lambert_error_at_one
    (hAbel : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ x : ℝ, 0 < x → ∀ σ : ℝ, 1 < σ →
      ‖lambertH χ x σ - (x : ℂ) * χ.LFunction (σ : ℂ)‖ ≤ (q : ℝ))) (hGrenz : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ), 0 < x →
    Tendsto (fun σ : ℝ => lambertH χ x σ) (𝓝[>] (1 : ℝ))
      (𝓝 (lambertH χ x 1))))
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {x : ℝ} (hx : 0 < x) :
    ‖lambertH χ x 1 - (x : ℂ) * χ.LFunction 1‖ ≤ (q : ℝ) := by
  have hc : ContinuousAt χ.LFunction (1 : ℂ) :=
    (DirichletCharacter.differentiableAt_LFunction χ (1 : ℂ) (Or.inr hχ)).continuousAt
  have hcast : Tendsto (fun σ : ℝ => (σ : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
    have hh := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
      (show 𝓝[>] (1 : ℝ) ≤ 𝓝 (1 : ℝ) from nhdsWithin_le_nhds)
    simpa only [Complex.ofReal_one] using hh
  have hL : Tendsto (fun σ : ℝ => χ.LFunction (σ : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (χ.LFunction 1)) := hc.tendsto.comp hcast
  have herr : Tendsto
      (fun σ : ℝ => ‖lambertH χ x σ - (x : ℂ) * χ.LFunction (σ : ℂ)‖)
      (𝓝[>] (1 : ℝ)) (𝓝 ‖lambertH χ x 1 - (x : ℂ) * χ.LFunction 1‖) :=
    ((hGrenz q χ x hx).sub (tendsto_const_nhds.mul hL)).norm
  apply le_of_tendsto herr
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact hAbel q χ hχ x hx σ hσ

/-- The purely numerical conclusion of the four Lambert components.

This intermediate statement names the four analytic/combinatorial
propositions explicitly. Subsequent statements gradually insert the
source proofs written out in this file.
-/
theorem real_l1_lower_bound_of_lambert
    (hAbel : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ x : ℝ, 0 < x → ∀ σ : ℝ, 1 < σ →
      ‖lambertH χ x σ - (x : ℂ) * χ.LFunction (σ : ℂ)‖ ≤ (q : ℝ))) (hGrenz : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ), 0 < x →
    Tendsto (fun σ : ℝ => lambertH χ x σ) (𝓝[>] (1 : ℝ))
      (𝓝 (lambertH χ x 1))))
    (hFaltung : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ), 0 < x →
    lambertH χ x 1 = lambertS χ x)) (hQuadrat : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ (2 : ℕ) = 1 →
    2 * (q : ℝ) ≤ (lambertS χ (l1TestScale q)).re)) :
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    χ ^ (2 : ℕ) = 1 → 1 / (36 * (q : ℝ)) ≤ ‖χ.LFunction 1‖) := by
  intro q _ χ hχ hχ2
  let x : ℝ := l1TestScale q
  have hq : 0 < (q : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hx : 0 < x := l1TestScale_pos q
  have herr := lambert_error_at_one hAbel hGrenz χ hχ hx
  have hquad : 2 * (q : ℝ) ≤ (lambertH χ x 1).re := by
    rw [hFaltung q χ x hx]
    exact hQuadrat q χ hχ2
  have hre : (lambertH χ x 1).re - x * (χ.LFunction 1).re ≤ (q : ℝ) := by
    calc
      _ = (lambertH χ x 1 - (x : ℂ) * χ.LFunction 1).re := by simp
      _ ≤ ‖lambertH χ x 1 - (x : ℂ) * χ.LFunction 1‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ ≤ _ := herr
  have hscale : (q : ℝ) ≤ x * (χ.LFunction 1).re := by linarith
  have hlower : 1 / (36 * (q : ℝ)) ≤ (χ.LFunction 1).re := by
    apply (div_le_iff₀ (by positivity : 0 < 36 * (q : ℝ))).mpr
    apply (mul_le_mul_iff_left₀ hq).mp
    dsimp [x, l1TestScale] at hscale
    nlinarith only [hscale]
  exact hlower.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

/-- The real L1 contract with the custom limit passage inserted. -/
theorem real_l1_lower_bound_of_lambert_components
    (hAbel : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ x : ℝ, 0 < x → ∀ σ : ℝ, 1 < σ →
      ‖lambertH χ x σ - (x : ℂ) * χ.LFunction (σ : ℂ)‖ ≤ (q : ℝ))) (hFaltung : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ), 0 < x →
    lambertH χ x 1 = lambertS χ x))
    (hQuadrat : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ (2 : ℕ) = 1 →
    2 * (q : ℝ) ≤ (lambertS χ (l1TestScale q)).re)) : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    χ ^ (2 : ℕ) = 1 → 1 / (36 * (q : ℝ)) ≤ ‖χ.LFunction 1‖) :=
  real_l1_lower_bound_of_lambert hAbel lambert_limit hFaltung hQuadrat

/-- The intermediate statement after inserting convergence and the square bound. -/
theorem real_l1_lower_bound_of_abel_and_convolution
    (hAbel : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ x : ℝ, 0 < x → ∀ σ : ℝ, 1 < σ →
      ‖lambertH χ x σ - (x : ℂ) * χ.LFunction (σ : ℂ)‖ ≤ (q : ℝ))) (hFaltung : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ), 0 < x →
    lambertH χ x 1 = lambertS χ x)) : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    χ ^ (2 : ℕ) = 1 → 1 / (36 * (q : ℝ)) ≤ ‖χ.LFunction 1‖) :=
  real_l1_lower_bound_of_lambert hAbel lambert_limit hFaltung lambert_square_bound

/-- A lower bound for the real L-value at one.
The proof uses finite partial sums and assumes an explicit
bound for the character sums. The remaining estimates are
provided by the Lambert series argument. -/
theorem real_l1_lower_bound_of_partial_sum
    (hPartial : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ N : ℕ, ‖∑ n ∈ Finset.range N, χ ((n + 1 : ℕ) : ZMod q)‖ ≤ (q : ℝ))) : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    χ ^ (2 : ℕ) = 1 → 1 / (36 * (q : ℝ)) ≤ ‖χ.LFunction 1‖) :=
  real_l1_lower_bound_of_abel_and_convolution
    (lambert_abel_bound_of_partial_sum hPartial) lambert_convolution

/-- The finite character partial sum is supplied by the custom public kernel. -/
theorem lambert_abel_bound : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ x : ℝ, 0 < x → ∀ σ : ℝ, 1 < σ →
      ‖lambertH χ x σ - (x : ℂ) * χ.LFunction (σ : ℂ)‖ ≤ (q : ℝ)) :=
  lambert_abel_bound_of_partial_sum character_partial_sum

/-- The real L1 lower bound without an analytic or combinatorial input. -/
theorem real_l1_lower_bound : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    χ ^ (2 : ℕ) = 1 → 1 / (36 * (q : ℝ)) ≤ ‖χ.LFunction 1‖) :=
  real_l1_lower_bound_of_partial_sum character_partial_sum

#print axioms lambert_coeff_positive
#print axioms lambert_square_coeff
#print axioms lambert_series_summable
#print axioms lambert_square_bound
#print axioms lambert_regularized_summable
#print axioms lambert_convolution
#print axioms lambert_abel_bound_of_partial_sum
#print axioms lambert_limit
#print axioms lambert_error_at_one
#print axioms real_l1_lower_bound_of_lambert
#print axioms real_l1_lower_bound_of_lambert_components
#print axioms real_l1_lower_bound_of_abel_and_convolution
#print axioms real_l1_lower_bound_of_partial_sum
#print axioms lambert_abel_bound
#print axioms real_l1_lower_bound

end LambertDigits.Primes.SiegelWalfisz
