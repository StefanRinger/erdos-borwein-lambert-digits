import LambertDigits.Correlation.Logarithmic.FubiniLog
import LambertDigits.Correlation.Logarithmic.PrimeDistanceHalf
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Formal sufficiency of `HStar` for the signed dilation contract

The minimal hypothesis `HStar` used here suffices for Appendix, "The signed
dilation contract", and hence for the circle and digit laws / Theorem.

1. `abs_eq_add_two_negPart` and `integral_abs_div_le_of_signed_and_lower`:
   **Signed dilation reduction (`|B| = B + 2·B_-`):**
   if a real function `B` integrable on `[a, b]` (`0 < a ≤ b`) is uniformly
   bounded below by `-η` (`B(u)_- ≤ η`), and its signed logarithmic integral
   satisfies `∫_{a}^{b} B(u)/u du ≤ δ · log(b/a)`, then
   `∫_{a}^{b} |B(u)|/u du ≤ (δ + 2η) · log(b/a)`.
2. `norm_dyadic_integral_sub_log_correlation_diff_le`:
   for `1 < U ≤ Z`, `FubiniLog` relates the logarithmic dilation integral
   `∫_{U}^{Z} dyadicMean(g₂(·) g₁(· + h), u) / u` exactly (error `≤ 5`)
   to `log Z · logCorrelation g₁ g₂ h Z - log U · logCorrelation g₁ g₂ h U`.
3. `norm_dyadic_integral_one_sub_log_correlation_le`:
   on `[1, Z]` (`1 < Z`), the difference from `log Z · logCorrelation g₁ g₂ h Z`
   is at most `6` (error `≤ 5` from Fubini plus `≤ 1` for the term `n = 1`).
4. `h_star_implies_dyadic_integral_o_lambda_inv_sq` and
   `h_star_implies_sqrt_dyadic_integral_o_lambda_inv_sq`:
   `HStar` directly implies `‖(1 / log X) ∫_{1}^{X} dyadicMean(...) / u‖ = o(λ_X⁻²)`
   and the full dilation bound on the Appendix window `[√X, X]`:
   `‖(1 / log X) ∫_{√X}^{X} dyadicMean(...) / u‖ = o(λ_X⁻²)`.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

namespace LambertDigits.Correlation.Logarithmic

/-! ## 1. The signed dilation trick from Appendix (`|x| = x + 2 · max(0, -x)`)
-/

/-- Elementary decomposition `|x| = x + 2 · max 0 (-x)` for every `x: ℝ`.
-/
theorem abs_eq_add_two_negPart (x : ℝ) :
    |x| = x + 2 * max 0 (-x) := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx, max_eq_left (by linarith)]; ring
  · push Not at hx
    rw [abs_of_neg hx, max_eq_right (by linarith)]; ring

/-- Exact logarithmic integral `∫ u in Icc a b, 1 / u = log(b / a)` for `0 < a ≤ b`. -/
theorem setIntegral_inv_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in Set.Icc a b, (1 : ℝ) / u = Real.log (b / a) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hrew : (fun u : ℝ => (1 : ℝ) / u) = (fun u : ℝ => u⁻¹) := by
    funext u; rw [one_div]
  rw [hrew, integral_inv_of_pos ha (ha.trans_le hab)]

/-- Integrability of `u ↦ 1 / u` on `Icc a b` for `0 < a`. -/
theorem integrableOn_inv_Icc {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => (1 : ℝ) / u) (Set.Icc a b) := by
  apply ContinuousOn.integrableOn_Icc
  intro u hu
  have hu0 : u ≠ 0 := (ha.trans_le hu.1).ne'
  exact (continuousAt_const.div continuousAt_id hu0).continuousWithinAt

/-- **Signed dilation reduction:**
if `u ↦ B(u)/u` and `u ↦ |B(u)|/u` are integrable on `[a, b]` (`0 < a ≤ b`),
the one-sided lower bound `∀ u ∈ [a, b], -η ≤ B u` (`B(u)_- ≤ η`) holds, and
the signed logarithmic bound is `∫_{a}^{b} B(u)/u ≤ δ · log(b/a)`, then
the full absolute-integral bound is `∫_{a}^{b} |B(u)|/u ≤ (δ + 2η) · log(b/a)`.
-/
theorem integral_abs_div_le_of_signed_and_lower
    {a b η δ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hη : 0 ≤ η)
    {B : ℝ → ℝ}
    (hintB : IntegrableOn (fun u => B u / u) (Set.Icc a b))
    (hintAbs : IntegrableOn (fun u => |B u| / u) (Set.Icc a b))
    (hlower : ∀ u ∈ Set.Icc a b, -η ≤ B u)
    (hsigned : (∫ u in Set.Icc a b, B u / u) ≤ δ * Real.log (b / a)) :
    (∫ u in Set.Icc a b, |B u| / u) ≤ (δ + 2 * η) * Real.log (b / a) := by
  have hpoint : ∀ u ∈ Set.Icc a b, |B u| / u ≤ B u / u + (2 * η) * ((1 : ℝ) / u) := by
    intro u hu
    have hu_pos : 0 < u := ha.trans_le hu.1
    have hlow_u := hlower u hu
    have hneg_le : max 0 (-B u) ≤ η := max_le hη (by linarith)
    have habs_le : |B u| ≤ B u + 2 * η := by
      rw [abs_eq_add_two_negPart (B u)]; linarith
    calc
      |B u| / u ≤ (B u + 2 * η) / u := div_le_div_of_nonneg_right habs_le hu_pos.le
      _ = B u / u + (2 * η) * ((1 : ℝ) / u) := by ring
  have hint_rhs : IntegrableOn (fun u => B u / u + (2 * η) * ((1 : ℝ) / u)) (Set.Icc a b) :=
    hintB.add ((integrableOn_inv_Icc ha).const_mul (2 * η))
  have hmono :
      (∫ u in Set.Icc a b, |B u| / u) ≤
      ∫ u in Set.Icc a b, (B u / u + (2 * η) * ((1 : ℝ) / u)) :=
    setIntegral_mono_on hintAbs hint_rhs measurableSet_Icc hpoint
  have hsplit :
      (∫ u in Set.Icc a b, (B u / u + (2 * η) * ((1 : ℝ) / u))) =
      (∫ u in Set.Icc a b, B u / u) + (2 * η) * (∫ u in Set.Icc a b, (1 : ℝ) / u) := by
    rw [integral_add hintB ((integrableOn_inv_Icc ha).const_mul (2 * η)),
        integral_const_mul]
  rw [hsplit, setIntegral_inv_Icc ha hab] at hmono
  linarith

/-! ## 2. Relating `HStar` to the dyadic dilation integral -/

/-- For `1 < U ≤ Z`, `FubiniLog` relates the logarithmic integral over `[U, Z]`
exactly (error `≤ 5`) to `log Z · logCorrelation(Z) - log U · logCorrelation(U)`. -/
theorem norm_dyadic_integral_sub_log_correlation_diff_le
    (g₁ g₂ : ℕ → ℂ) (hg₁ : ∀ n, ‖g₁ n‖ ≤ 1) (hg₂ : ∀ n, ‖g₂ n‖ ≤ 1)
    (h : ℕ) {U Z : ℝ} (hU : 1 < U) (hUZ : U ≤ Z) :
    ‖(∫ u in Set.Icc U Z,
        dyadicMean (fun n => g₂ n * g₁ (n + h)) u / (u : ℂ)) -
      ((Real.log Z : ℂ) * logCorrelation g₁ g₂ h Z -
        (Real.log U : ℂ) * logCorrelation g₁ g₂ h U)‖ ≤ 5 := by
  have ha : ∀ n, ‖g₂ n * g₁ (n + h)‖ ≤ 1 := fun n => by
    rw [norm_mul]
    calc ‖g₂ n‖ * ‖g₁ (n + h)‖ ≤ 1 * 1 := mul_le_mul (hg₂ n) (hg₁ (n + h)) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hZ : 1 < Z := hU.trans_le hUZ
  have hlogU_ne : (Real.log U : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hU).ne'
  have hlogZ_ne : (Real.log Z : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hZ).ne'
  have hdiff :
      (Real.log Z : ℂ) * logCorrelation g₁ g₂ h Z -
        (Real.log U : ℂ) * logCorrelation g₁ g₂ h U =
      ∑ n ∈ Finset.Ioc ⌊U⌋₊ ⌊Z⌋₊, g₂ n * g₁ (n + h) / (n : ℂ) := by
    unfold logCorrelation
    rw [mul_div_cancel₀ _ hlogZ_ne, mul_div_cancel₀ _ hlogU_ne]
    have hfl_ge1 : 1 ≤ ⌊U⌋₊ := Nat.le_floor (by exact_mod_cast hU.le)
    have hfl_le : ⌊U⌋₊ ≤ ⌊Z⌋₊ := Nat.floor_mono hUZ
    have hsplit : Finset.Icc 1 ⌊Z⌋₊ = Finset.Icc 1 ⌊U⌋₊ ∪ Finset.Ioc ⌊U⌋₊ ⌊Z⌋₊ := by
      ext n; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 ⌊U⌋₊) (Finset.Ioc ⌊U⌋₊ ⌊Z⌋₊) := by
      rw [Finset.disjoint_left]; intro n hn1 hn2
      simp only [mem_Icc, mem_Ioc] at hn1 hn2; omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
    apply Finset.sum_congr rfl; intro n _; ring
  rw [hdiff]
  exact norm_integral_dyadic_mean_sub_log_sum_le (fun n => g₂ n * g₁ (n + h)) ha hU.le hUZ

/-- For `1 < Z`, the logarithmic integral over `[1, Z]` differs by at most `6`
from `log Z · logCorrelation g₁ g₂ h Z`. -/
theorem norm_dyadic_integral_one_sub_log_correlation_le
    (g₁ g₂ : ℕ → ℂ) (hg₁ : ∀ n, ‖g₁ n‖ ≤ 1) (hg₂ : ∀ n, ‖g₂ n‖ ≤ 1)
    (h : ℕ) {Z : ℝ} (hZ : 1 < Z) :
    ‖(∫ u in Set.Icc (1 : ℝ) Z,
        dyadicMean (fun n => g₂ n * g₁ (n + h)) u / (u : ℂ)) -
      (Real.log Z : ℂ) * logCorrelation g₁ g₂ h Z‖ ≤ 6 := by
  have ha : ∀ n, ‖g₂ n * g₁ (n + h)‖ ≤ 1 := fun n => by
    rw [norm_mul]
    calc ‖g₂ n‖ * ‖g₁ (n + h)‖ ≤ 1 * 1 := mul_le_mul (hg₂ n) (hg₁ (n + h)) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hfub := norm_integral_dyadic_mean_sub_log_sum_le (fun n => g₂ n * g₁ (n + h)) ha le_rfl hZ.le
  have hlogZ_ne : (Real.log Z : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hZ).ne'
  have hfl1 : ⌊(1 : ℝ)⌋₊ = 1 := by norm_num
  have hflZ : 1 ≤ ⌊Z⌋₊ := Nat.le_floor (by exact_mod_cast hZ.le)
  have hsum_eq :
      (Real.log Z : ℂ) * logCorrelation g₁ g₂ h Z =
      g₂ 1 * g₁ (1 + h) / (1 : ℂ) +
        ∑ n ∈ Finset.Ioc ⌊(1 : ℝ)⌋₊ ⌊Z⌋₊, g₂ n * g₁ (n + h) / (n : ℂ) := by
    unfold logCorrelation
    rw [mul_div_cancel₀ _ hlogZ_ne, hfl1]
    have hsplit : Finset.Icc 1 ⌊Z⌋₊ = insert 1 (Finset.Ioc 1 ⌊Z⌋₊) := by
      ext n; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    congr 1
    · ring
    · apply Finset.sum_congr rfl; intro n _; ring
  rw [hsum_eq]
  have hrew :
      (∫ u in Set.Icc (1 : ℝ) Z,
          dyadicMean (fun n => g₂ n * g₁ (n + h)) u / (u : ℂ)) -
        (g₂ 1 * g₁ (1 + h) / (1 : ℂ) +
          ∑ n ∈ Finset.Ioc ⌊(1 : ℝ)⌋₊ ⌊Z⌋₊, g₂ n * g₁ (n + h) / (n : ℂ)) =
      ((∫ u in Set.Icc (1 : ℝ) Z,
          dyadicMean (fun n => g₂ n * g₁ (n + h)) u / (u : ℂ)) -
        ∑ n ∈ Finset.Ioc ⌊(1 : ℝ)⌋₊ ⌊Z⌋₊, g₂ n * g₁ (n + h) / (n : ℂ)) -
      g₂ 1 * g₁ (1 + h) / (1 : ℂ) := by ring
  rw [hrew]
  have h1 : ‖g₂ 1 * g₁ (1 + h) / (1 : ℂ)‖ ≤ 1 := by
    rw [div_one]; exact ha 1
  exact (norm_sub_le _ _).trans (by linarith)

/-- **`HStar` implies decay of the full logarithmic dilation integral on `[1, X]`:**
if `HStar` holds, then for every `A ≥ 1`, `ε > 0`, and sufficiently large `X`,
uniformly over all pure prime-value pairs `purePrimeValuePair A X g₁ g₂ ϑ`,
all frequencies satisfying `distanceOfIntegers ((1/2) λ_X^(-1/4)) ϑ`,
and all shifts `1 ≤ h ≤ ⌈2 λ_X²⌉₊`, one has
`‖(1 / log X) ∫_{1}^{X} dyadicMean(g₂(·) g₁(· + h), u) / u‖ ≤ ε / λ_X²`. -/
theorem h_star_implies_dyadic_integral_o_lambda_inv_sq
    (hH : hStar) :
    ∀ (A ε : ℝ), 1 ≤ A → 0 < ε →
      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
        ∀ (X : ℝ), X₀ ≤ X →
          ∀ (g₁ g₂ : ℕ → ℂ) (ϑ : ℝ),
            purePrimeValuePair A X g₁ g₂ ϑ →
            LambertDigits.Collision.distanceOfIntegers
              ((1 / 2 : ℝ) * (LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)) ϑ →
            ∀ (h : ℕ), 1 ≤ h → h ≤ ⌈2 * (LambertDigits.Collision.lambda X) ^ (2 : ℕ)⌉₊ →
              ‖(1 / (Real.log X : ℂ)) *
                ∫ u in Set.Icc (1 : ℝ) X,
                  dyadicMean (fun n => g₂ n * g₁ (n + h)) u / (u : ℂ)‖ ≤
                ε / (LambertDigits.Collision.lambda X) ^ (2 : ℕ) := by
  intro A ε hA hε
  obtain ⟨X₁, _hX₁, hHS⟩ := hH A hA (ε / 2) (by positivity)
  have hlim : Tendsto (fun l : ℝ => l ^ (2 : ℕ) * Real.exp (-l)) atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 1 (by norm_num)
    refine h.congr (fun l => ?_)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, neg_one_mul]
  have hev : ∀ᶠ X : ℝ in atTop,
      Real.exp (Real.exp 1) ≤ X ∧ X₁ ≤ X ∧
      (LambertDigits.Collision.lambda X) ^ (2 : ℕ) * Real.exp (-LambertDigits.Collision.lambda X) ≤ ε / 12 := by
    filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1)),
      eventually_ge_atTop X₁,
      (hlim.comp LambertDigits.PrimeInputs.lambda_tendsto).eventually (ge_mem_nhds (by positivity : (0 : ℝ) < ε / 12))]
      with X hX hX1 hdec
    exact ⟨hX, hX1, hdec⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  refine ⟨max (Real.exp (Real.exp 1)) X₀, le_max_left _ _, ?_⟩
  intro X hX g₁ g₂ ϑ hg hgap h hh hh_le
  obtain ⟨hX_ee, hX1_le, hdec⟩ := hX₀ X ((le_max_right _ _).trans hX)
  have hX_gt1 : 1 < X := lt_of_lt_of_le (by
    have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    exact Real.one_lt_exp_iff.mpr (by linarith)) hX_ee
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX_gt1
  have hlogX_eq : Real.log X = Real.exp (LambertDigits.Collision.lambda X) := (Real.exp_log hlogX_pos).symm
  have hcorr := hHS X hX1_le g₁ g₂ ϑ hg hgap h hh hh_le
  have hfub := norm_dyadic_integral_one_sub_log_correlation_le g₁ g₂ hg.1.1 hg.2.1.1 h hX_gt1
  have hsplit :
      (1 / (Real.log X : ℂ)) *
        (∫ u in Set.Icc (1 : ℝ) X,
          dyadicMean (fun n => g₂ n * g₁ (n + h)) u / (u : ℂ)) =
      logCorrelation g₁ g₂ h X +
      (1 / (Real.log X : ℂ)) *
        ((∫ u in Set.Icc (1 : ℝ) X,
          dyadicMean (fun n => g₂ n * g₁ (n + h)) u / (u : ℂ)) -
          (Real.log X : ℂ) * logCorrelation g₁ g₂ h X) := by
    have hne : (Real.log X : ℂ) ≠ 0 := by exact_mod_cast hlogX_pos.ne'
    field_simp [hne]; ring
  rw [hsplit]
  have hnorm_inv : ‖(1 : ℂ) / (Real.log X : ℂ)‖ = 1 / Real.log X := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hlogX_pos.le]
  have herr : 6 / Real.log X ≤ (ε / 2) / (LambertDigits.Collision.lambda X) ^ (2 : ℕ) := by
    have hlam_pos : 0 < LambertDigits.Collision.lambda X := by
      unfold LambertDigits.Collision.lambda
      have h1 : Real.exp 1 ≤ Real.log X := by
        have := Real.log_le_log (Real.exp_pos _) hX_ee
        rwa [Real.log_exp] at this
      have h2 : (1 : ℝ) < Real.log X := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) h1
      exact Real.log_pos h2
    rw [hlogX_eq, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hlam_pos 2)]
    have hmul := mul_le_mul_of_nonneg_right hdec (Real.exp_pos (LambertDigits.Collision.lambda X)).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    linarith
  have htri := norm_add_le (logCorrelation g₁ g₂ h X)
    ((1 / (Real.log X : ℂ)) *
      ((∫ u in Set.Icc (1 : ℝ) X,
        dyadicMean (fun n => g₂ n * g₁ (n + h)) u / (u : ℂ)) -
        (Real.log X : ℂ) * logCorrelation g₁ g₂ h X))
  have hterm2 :
      ‖(1 / (Real.log X : ℂ)) *
        ((∫ u in Set.Icc (1 : ℝ) X,
          dyadicMean (fun n => g₂ n * g₁ (n + h)) u / (u : ℂ)) -
          (Real.log X : ℂ) * logCorrelation g₁ g₂ h X)‖ ≤ 6 / Real.log X := by
    rw [norm_mul, hnorm_inv, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hfub hlogX_pos.le
  have hsum : (ε / 2) / (LambertDigits.Collision.lambda X) ^ (2 : ℕ) +
      (ε / 2) / (LambertDigits.Collision.lambda X) ^ (2 : ℕ) = ε / (LambertDigits.Collision.lambda X) ^ (2 : ℕ) := by ring
  linarith

/-- **`HStar` on the Appendix window `[√X, X]`:**
for every `A ≥ 1`, `ε > 0`, and sufficiently large `X`, `HStar` implies the full
dilation-integral bound on `[√X, X]` for all frequencies satisfying
`distanceOfIntegers (λ_X^(-1/4)) ϑ` and all `1 ≤ h ≤ ⌈2 λ(√X)²⌉₊`
(which includes every `h ≤ λ_X²`, since `λ(√X) = λ_X - log 2`).
-/
theorem h_star_implies_sqrt_dyadic_integral_o_lambda_inv_sq
    (hH : hStar) :
    ∀ (A ε : ℝ), 1 ≤ A → 0 < ε →
      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
        ∀ (X : ℝ), X₀ ≤ X →
          ∀ (g₁ g₂ : ℕ → ℂ) (ϑ : ℝ),
            purePrimeValuePair A X g₁ g₂ ϑ →
            LambertDigits.Collision.distanceOfIntegers ((LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)) ϑ →
            ∀ (h : ℕ), 1 ≤ h → h ≤ ⌈2 * (LambertDigits.Collision.lambda (Real.sqrt X)) ^ (2 : ℕ)⌉₊ →
              ‖(1 / (Real.log X : ℂ)) *
                ∫ u in Set.Icc (Real.sqrt X) X,
                  dyadicMean (fun n => g₂ n * g₁ (n + h)) u / (u : ℂ)‖ ≤
                ε / (LambertDigits.Collision.lambda X) ^ (2 : ℕ) := by
  intro A ε hA hε
  obtain ⟨X₁, _hX₁, hHS1⟩ := hH A hA (ε / 3) (by positivity)
  obtain ⟨X₂, _hX₂, hHS2⟩ := hH (2 * A) (by linarith) (ε / 6) (by positivity)
  have hlim : Tendsto (fun l : ℝ => l ^ (2 : ℕ) * Real.exp (-l)) atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 1 (by norm_num)
    refine h.congr (fun l => ?_)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, neg_one_mul]
  have hev : ∀ᶠ X : ℝ in atTop,
      Real.exp (Real.exp 1) ≤ X ∧ X₁ ≤ X ∧ X₂ ≤ Real.sqrt X ∧
      10 ≤ LambertDigits.Collision.lambda X ∧
      (LambertDigits.Collision.lambda X) ^ (2 : ℕ) * Real.exp (-LambertDigits.Collision.lambda X) ≤ ε / 15 := by
    have hsqrt_ev : ∀ᶠ X : ℝ in atTop, X₂ ≤ Real.sqrt X :=
      Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop X₂)
    filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1)),
      eventually_ge_atTop X₁, hsqrt_ev,
      LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop 10,
      (hlim.comp LambertDigits.PrimeInputs.lambda_tendsto).eventually (ge_mem_nhds (by positivity : (0 : ℝ) < ε / 15))]
      with X hX hX1 hX2 hl10 hdec
    exact ⟨hX, hX1, hX2, hl10, hdec⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  refine ⟨max (Real.exp (Real.exp 1)) X₀, le_max_left _ _, ?_⟩
  intro X hX g₁ g₂ ϑ hg hgap h hh hh_le
  obtain ⟨hX_ee, hX1_le, hX2_le, hl10, hdec⟩ := hX₀ X ((le_max_right _ _).trans hX)
  set l := LambertDigits.Collision.lambda X
  have hl_pos : 0 < l := by linarith
  have hX_gt1 : 1 < X := lt_of_lt_of_le (by
    have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    exact Real.one_lt_exp_iff.mpr (by linarith)) hX_ee
  have hsqrt_gt1 : 1 < Real.sqrt X := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hsqrt_le_X : Real.sqrt X ≤ X := by
    have h1 : Real.sqrt X ≤ Real.sqrt (X ^ (2 : ℕ)) :=
      Real.sqrt_le_sqrt (by rw [sq]; exact le_mul_of_one_le_right (by linarith) hX_gt1.le)
    rwa [Real.sqrt_sq (by linarith)] at h1
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX_gt1
  have hlogX_eq : Real.log X = Real.exp l := (Real.exp_log hlogX_pos).symm
  have hlog_sqrt : Real.log (Real.sqrt X) = Real.log X / 2 := Real.log_sqrt (by linarith)
  
  have hlam_sq_eq : LambertDigits.Collision.lambda (Real.sqrt X) = l - Real.log 2 := by
    unfold LambertDigits.Collision.lambda
    rw [hlog_sqrt, Real.log_div hlogX_pos.ne' two_ne_zero]
    rfl
  have hlam_sq_ge : l / 2 ≤ LambertDigits.Collision.lambda (Real.sqrt X) := by
    rw [hlam_sq_eq]; linarith [Real.log_two_lt_d9]
  have hlam_sq_le : LambertDigits.Collision.lambda (Real.sqrt X) ≤ l := by
    rw [hlam_sq_eq]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hlam_sq_pos : 0 < LambertDigits.Collision.lambda (Real.sqrt X) := by linarith
  
  have hh_le_X : h ≤ ⌈2 * l ^ (2 : ℕ)⌉₊ := by
    refine hh_le.trans (Nat.ceil_mono ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlam_sq_pos.le hlam_sq_le 2) (by norm_num)
  have hgap1 : LambertDigits.Collision.distanceOfIntegers ((1 / 2 : ℝ) * l ^ (-1 / 4 : ℝ)) ϑ := by
    intro k
    have hr_nn : 0 ≤ l ^ (-1 / 4 : ℝ) := Real.rpow_nonneg hl_pos.le _
    linarith [hgap k]
  have hcorrX := hHS1 X hX1_le g₁ g₂ ϑ hg hgap1 h hh hh_le_X
  
  have hg_sq : purePrimeValuePair (2 * A) (Real.sqrt X) g₁ g₂ ϑ := by
    refine ⟨hg.1, hg.2.1, ?_⟩
    intro p hp hplo hphi
    have hpow_ge : l ^ A ≤ (LambertDigits.Collision.lambda (Real.sqrt X)) ^ (2 * A) := by
      have hsq : l ≤ (LambertDigits.Collision.lambda (Real.sqrt X)) ^ (2 : ℕ) := by
        rw [sq]
        have h1 : 2 * LambertDigits.Collision.lambda (Real.sqrt X) ≤
            LambertDigits.Collision.lambda (Real.sqrt X) * LambertDigits.Collision.lambda (Real.sqrt X) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        linarith
      have h1 := Real.rpow_le_rpow hl_pos.le hsq (by linarith : 0 ≤ A)
      rw [← Real.rpow_natCast (LambertDigits.Collision.lambda (Real.sqrt X)) 2,
          ← Real.rpow_mul hlam_sq_pos.le] at h1
      simpa [mul_comm] using h1
    exact hg.2.2 p hp (hpow_ge.trans_lt hplo) (hphi.trans (by linarith))
  have hgap2 : LambertDigits.Collision.distanceOfIntegers
      ((1 / 2 : ℝ) * (LambertDigits.Collision.lambda (Real.sqrt X)) ^ (-1 / 4 : ℝ)) ϑ := by
    intro k
    have h1 : (LambertDigits.Collision.lambda (Real.sqrt X)) ^ (-1 / 4 : ℝ) ≤ (l / 2) ^ (-1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlam_sq_ge (by norm_num)
    have h2 : (l / 2) ^ (-1 / 4 : ℝ) = l ^ (-1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [div_eq_mul_inv, Real.mul_rpow hl_pos.le (by positivity),
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have h2pow : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      have h4 : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num) h4
    have hr_nn : 0 ≤ l ^ (-1 / 4 : ℝ) := Real.rpow_nonneg hl_pos.le _
    have h3 : (LambertDigits.Collision.lambda (Real.sqrt X)) ^ (-1 / 4 : ℝ) ≤ 2 * l ^ (-1 / 4 : ℝ) := by
      calc (LambertDigits.Collision.lambda (Real.sqrt X)) ^ (-1 / 4 : ℝ)
          ≤ l ^ (-1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) := by rw [← h2]; exact h1
        _ ≤ l ^ (-1 / 4 : ℝ) * 2 := mul_le_mul_of_nonneg_left h2pow hr_nn
        _ = 2 * l ^ (-1 / 4 : ℝ) := by ring
    linarith [hgap k]
  have hcorrSq := hHS2 (Real.sqrt X) hX2_le g₁ g₂ ϑ hg_sq hgap2 h hh hh_le
  have hcorrSq_l : ‖logCorrelation g₁ g₂ h (Real.sqrt X)‖ ≤ (2 * ε / 3) / l ^ (2 : ℕ) := by
    have hsq_inv : 1 / (LambertDigits.Collision.lambda (Real.sqrt X)) ^ (2 : ℕ) ≤ 4 / l ^ (2 : ℕ) := by
      rw [div_le_div_iff₀ (pow_pos hlam_sq_pos 2) (pow_pos hl_pos 2)]
      have h1 : (l / 2) ^ (2 : ℕ) ≤ (LambertDigits.Collision.lambda (Real.sqrt X)) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hlam_sq_ge 2
      have h2 : (l / 2) ^ (2 : ℕ) = l ^ (2 : ℕ) / 4 := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsq_inv (by positivity : 0 ≤ ε / 6)
    have hrew1 : (ε / 6) * (1 / (LambertDigits.Collision.lambda (Real.sqrt X)) ^ (2 : ℕ)) =
        (ε / 6) / (LambertDigits.Collision.lambda (Real.sqrt X)) ^ (2 : ℕ) := by ring
    have hrew2 : (ε / 6) * (4 / l ^ (2 : ℕ)) = (2 * ε / 3) / l ^ (2 : ℕ) := by ring
    linarith
  
  have hfub := norm_dyadic_integral_sub_log_correlation_diff_le
    g₁ g₂ hg.1.1 hg.2.1.1 h hsqrt_gt1 hsqrt_le_X
  have hne : (Real.log X : ℂ) ≠ 0 := by exact_mod_cast hlogX_pos.ne'
  have hsplit :
      (1 / (Real.log X : ℂ)) *
        (∫ u in Set.Icc (Real.sqrt X) X,
          dyadicMean (fun n => g₂ n * g₁ (n + h)) u / (u : ℂ)) =
      logCorrelation g₁ g₂ h X - (1 / 2 : ℂ) * logCorrelation g₁ g₂ h (Real.sqrt X) +
      (1 / (Real.log X : ℂ)) *
        ((∫ u in Set.Icc (Real.sqrt X) X,
          dyadicMean (fun n => g₂ n * g₁ (n + h)) u / (u : ℂ)) -
          ((Real.log X : ℂ) * logCorrelation g₁ g₂ h X -
            (Real.log (Real.sqrt X) : ℂ) * logCorrelation g₁ g₂ h (Real.sqrt X))) := by
    rw [hlog_sqrt]; push_cast
    field_simp [hne]; ring
  rw [hsplit]
  have hnorm_inv : ‖(1 : ℂ) / (Real.log X : ℂ)‖ = 1 / Real.log X := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hlogX_pos.le]
  have herr : 5 / Real.log X ≤ (ε / 3) / l ^ (2 : ℕ) := by
    rw [hlogX_eq, div_le_div_iff₀ (Real.exp_pos l) (pow_pos hl_pos 2)]
    have hmul := mul_le_mul_of_nonneg_right hdec (Real.exp_pos l).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    linarith
  have ht1 : ‖logCorrelation g₁ g₂ h X - (1 / 2 : ℂ) * logCorrelation g₁ g₂ h (Real.sqrt X)‖ ≤
      (ε / 3) / l ^ (2 : ℕ) + (ε / 3) / l ^ (2 : ℕ) := by
    have hsub := norm_sub_le (logCorrelation g₁ g₂ h X)
      ((1 / 2 : ℂ) * logCorrelation g₁ g₂ h (Real.sqrt X))
    have hhalf : ‖(1 / 2 : ℂ) * logCorrelation g₁ g₂ h (Real.sqrt X)‖ ≤ (ε / 3) / l ^ (2 : ℕ) := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      have hrew : (1 / 2 : ℝ) * ((2 * ε / 3) / l ^ (2 : ℕ)) = (ε / 3) / l ^ (2 : ℕ) := by ring
      linarith
    linarith
  have ht2 :
      ‖(1 / (Real.log X : ℂ)) *
        ((∫ u in Set.Icc (Real.sqrt X) X,
          dyadicMean (fun n => g₂ n * g₁ (n + h)) u / (u : ℂ)) -
          ((Real.log X : ℂ) * logCorrelation g₁ g₂ h X -
            (Real.log (Real.sqrt X) : ℂ) * logCorrelation g₁ g₂ h (Real.sqrt X)))‖ ≤
      5 / Real.log X := by
    rw [norm_mul, hnorm_inv, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hfub hlogX_pos.le
  have htri := norm_add_le
    (logCorrelation g₁ g₂ h X - (1 / 2 : ℂ) * logCorrelation g₁ g₂ h (Real.sqrt X))
    ((1 / (Real.log X : ℂ)) *
      ((∫ u in Set.Icc (Real.sqrt X) X,
        dyadicMean (fun n => g₂ n * g₁ (n + h)) u / (u : ℂ)) -
        ((Real.log X : ℂ) * logCorrelation g₁ g₂ h X -
          (Real.log (Real.sqrt X) : ℂ) * logCorrelation g₁ g₂ h (Real.sqrt X))))
  have hsum : (ε / 3) / l ^ (2 : ℕ) + (ε / 3) / l ^ (2 : ℕ) + (ε / 3) / l ^ (2 : ℕ) =
      ε / l ^ (2 : ℕ) := by ring
  linarith

#print axioms abs_eq_add_two_negPart
#print axioms integral_abs_div_le_of_signed_and_lower
#print axioms norm_dyadic_integral_sub_log_correlation_diff_le
#print axioms norm_dyadic_integral_one_sub_log_correlation_le
#print axioms h_star_implies_dyadic_integral_o_lambda_inv_sq
#print axioms h_star_implies_sqrt_dyadic_integral_o_lambda_inv_sq

end LambertDigits.Correlation.Logarithmic
