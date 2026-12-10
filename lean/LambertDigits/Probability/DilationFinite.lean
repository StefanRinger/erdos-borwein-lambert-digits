import LambertDigits.Probability.Foundations
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

/-! # The finite interval comparison for Lemma

The averages are normalized by the real interval length. Integer
endpoints are represented exactly using natural floors.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The partial sum over positive integers up to t. -/
def scalesPrefix (a : ℕ → E) (t : ℝ) : E := ∑ m ∈ Ioc 0 ⌊t⌋₊, a m

/-- The unnormalized sum over u<m≤2u. -/
def scalesSum (a : ℕ → E) (u : ℝ) : E := scalesPrefix a (2 * u) - scalesPrefix a u

/-- The paper interval average normalized by length. -/
def scalesMean (a : ℕ → E) (u : ℝ) : E := u⁻¹ • scalesSum a u

theorem scales_prefix_difference (a : ℕ → E) {u v : ℝ} (huv : u ≤ v) :
    scalesPrefix a v - scalesPrefix a u = ∑ m ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, a m := by
  have h := sum_Ioc_consecutive a (Nat.zero_le ⌊u⌋₊) (Nat.floor_mono huv)
  change _ + _ = _ at h
  exact eq_sub_of_add_eq' h |>.symm

theorem scales_sum_eq_ioc (a : ℕ → E) {u : ℝ} (hu : 0 ≤ u) :
    scalesSum a u = ∑ m ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊, a m :=
  scales_prefix_difference a (by linarith)

/-- The floor describes exactly the paper half-open interval. -/
theorem scales_interval_mem {u : ℝ} (hu : 0 ≤ u) (m : ℕ) :
    m ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊ ↔ u < (m : ℝ) ∧ (m : ℝ) ≤ 2 * u := by
  rw [mem_Ioc, Nat.floor_lt hu, Nat.le_floor_iff (by positivity : 0 ≤ 2 * u)]

theorem scales_mean_eq_ioc (a : ℕ → E) {u : ℝ} (hu : 0 ≤ u) :
    scalesMean a u = u⁻¹ • (∑ m ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊, a m) := by
  rw [scalesMean, scales_sum_eq_ioc a hu]

/-- Moving an endpoint changes the sum by at most the displacement length plus one. -/
theorem scales_prefix_norm_difference (a : ℕ → E) (ha : ∀ m, ‖a m‖ ≤ 1)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    ‖scalesPrefix a v - scalesPrefix a u‖ ≤ v - u + 1 := by
  rw [scales_prefix_difference a huv]
  calc
    _ ≤ ∑ m ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, ‖a m‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, (1 : ℝ) := sum_le_sum (fun m _ => ha m)
    _ = (⌊v⌋₊ : ℝ) - ⌊u⌋₊ := by
      simp only [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
      exact Nat.cast_sub (Nat.floor_mono huv)
    _ ≤ v - u + 1 := by
      have hv := Nat.floor_le (hu.trans huv)
      have hu' := Nat.lt_floor_add_one u
      linarith

theorem scales_sum_norm (a : ℕ → E) (ha : ∀ m, ‖a m‖ ≤ 1)
    {u : ℝ} (hu : 0 ≤ u) : ‖scalesSum a u‖ ≤ u + 1 := by
  have h := scales_prefix_norm_difference a ha hu (show u ≤ 2 * u by linarith)
  simpa only [scalesSum, two_mul, add_sub_cancel_right] using h

theorem scales_sum_norm_difference (a : ℕ → E) (ha : ∀ m, ‖a m‖ ≤ 1)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    ‖scalesSum a v - scalesSum a u‖ ≤ 3 * (v - u) + 2 := by
  have h1 := scales_prefix_norm_difference a ha (show 0 ≤ 2 * u by positivity)
    (show 2 * u ≤ 2 * v by linarith)
  have h2 := scales_prefix_norm_difference a ha hu huv
  have he : scalesSum a v - scalesSum a u =
      (scalesPrefix a (2 * v) - scalesPrefix a (2 * u)) -
        (scalesPrefix a v - scalesPrefix a u) := by
    unfold scalesSum
    abel
  rw [he]
  have h := norm_sub_le (scalesPrefix a (2 * v) - scalesPrefix a (2 * u))
    (scalesPrefix a v - scalesPrefix a u)
  linarith

/-- An explicit finite modulus of continuity, without O-notation. -/
theorem scales_mean_norm_difference (a : ℕ → E) (ha : ∀ m, ‖a m‖ ≤ 1)
    {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    ‖scalesMean a v - scalesMean a u‖ ≤ 5 * (v - u) / u + 2 / u := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := hu0.trans_le huv
  have hd : 0 ≤ v - u := sub_nonneg.mpr huv
  have hinv : v⁻¹ ≤ u⁻¹ := inv_anti₀ hu0 huv
  have he : scalesMean a v - scalesMean a u =
      v⁻¹ • (scalesSum a v - scalesSum a u) +
        (v⁻¹ - u⁻¹) • scalesSum a u := by
    simp only [scalesMean, smul_sub, sub_smul]
    abel
  rw [he]
  calc
    _ ≤ ‖v⁻¹ • (scalesSum a v - scalesSum a u)‖ +
        ‖(v⁻¹ - u⁻¹) • scalesSum a u‖ := norm_add_le _ _
    _ = v⁻¹ * ‖scalesSum a v - scalesSum a u‖ +
        (u⁻¹ - v⁻¹) * ‖scalesSum a u‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv0,
        abs_of_nonpos (sub_nonpos.mpr hinv), neg_sub]
    _ ≤ v⁻¹ * (3 * (v - u) + 2) + (u⁻¹ - v⁻¹) * (u + 1) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (scales_sum_norm_difference a ha hu0.le huv)
          (inv_nonneg.mpr hv0.le))
        (mul_le_mul_of_nonneg_left (scales_sum_norm a ha hu0.le) (sub_nonneg.mpr hinv))
    _ ≤ 5 * (v - u) / u + 2 / u := by
      apply (le_of_sub_nonneg ?_)
      have he' : 5 * (v - u) / u + 2 / u -
          (v⁻¹ * (3 * (v - u) + 2) + (u⁻¹ - v⁻¹) * (u + 1)) =
          (v - u) * (5 * (v - u) + u + 1) / (u * v) := by
        field_simp
        ring
      rw [he']
      positivity

/-- Upper dilations change the average by at most 10η+2/u. -/
theorem scales_mean_near_dilation (a : ℕ → E) (ha : ∀ m, ‖a m‖ ≤ 1)
    {u D d eta : ℝ} (hu : 1 ≤ u) (hD : 0 < D) (heta0 : 0 ≤ eta)
    (heta : eta ≤ 1 / 2) (hdD : d ≤ D) (hnahe : (1 - eta) * D ≤ d) :
    ‖scalesMean a (D * u / d) - scalesMean a u‖ ≤ 10 * eta + 2 / u := by
  have hu0 : 0 < u := by linarith
  have hd : 0 < d := by nlinarith
  have hfac : 0 ≤ 1 + 2 * eta := by linarith
  have hratio : D ≤ (1 + 2 * eta) * d := by
    calc
      D ≤ (1 + 2 * eta) * ((1 - eta) * D) := by
        have h := mul_nonneg (mul_nonneg heta0 hD.le)
          (show 0 ≤ 1 - 2 * eta by linarith)
        nlinarith
      _ ≤ (1 + 2 * eta) * d := mul_le_mul_of_nonneg_left hnahe hfac
  have hvu : u ≤ D * u / d := by
    apply (le_div_iff₀ hd).mpr
    nlinarith [mul_le_mul_of_nonneg_right hdD hu0.le]
  have huv : D * u / d - u ≤ 2 * eta * u := by
    have h := mul_le_mul_of_nonneg_right hratio hu0.le
    have hv : D * u / d ≤ (1 + 2 * eta) * u := by
      apply (div_le_iff₀ hd).mpr
      nlinarith
    linarith
  calc
    _ ≤ 5 * (D * u / d - u) / u + 2 / u :=
      scales_mean_norm_difference a ha hu hvu
    _ ≤ 5 * (2 * eta * u) / u + 2 / u := by gcongr
    _ = _ := by field_simp; ring

/-- A finite averaging component: the absolute error is estimated only
after restricting to the nearby subfamily. -/
theorem mean_abs_of_subfamily {ι : Type*} [DecidableEq ι]
    (U V : Finset ι) (hUV : U ⊆ V) (hU : U.Nonempty)
    (f : ι → E) (z b : E) (eps : ℝ)
    (hlocal : ∀ i ∈ U, ‖f i - z‖ ≤ eps) :
    ‖z - b‖ ≤ eps + (∑ i ∈ V, ‖f i - b‖) / (U.card : ℝ) := by
  have hcard : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  have hsum : (U.card : ℝ) * ‖z - b‖ ≤
      (U.card : ℝ) * eps + ∑ i ∈ U, ‖f i - b‖ := by
    calc
      _ = ∑ _i ∈ U, ‖z - b‖ := by simp
      _ ≤ ∑ i ∈ U, (eps + ‖f i - b‖) := by
        apply sum_le_sum
        intro i hi
        have h := dist_triangle z (f i) b
        simp only [dist_eq_norm] at h
        rw [norm_sub_rev z (f i)] at h
        linarith [hlocal i hi]
      _ = _ := by simp [sum_add_distrib]
  have hmono : (∑ i ∈ U, ‖f i - b‖) ≤ ∑ i ∈ V, ‖f i - b‖ :=
    sum_le_sum_of_subset_of_nonneg hUV (fun i _ _ => norm_nonneg _)
  apply (le_of_mul_le_mul_left ?_ hcard)
  rw [mul_add, mul_div_cancel₀ _ hcard.ne']
  linarith

/-- Dilations restricted in advance to the upper eta fraction. -/
def dilationFamily (D : ℕ) (eta : ℝ) : Finset ℕ :=
  Ioc ⌊(1 - eta) * (D : ℝ)⌋₊ D

theorem dilation_family_card_lower {D : ℕ} {eta : ℝ}
    (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1) :
    eta * D ≤ ((dilationFamily D eta).card : ℝ) := by
  have hb0 : 0 ≤ (1 - eta) * (D : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hbD : (1 - eta) * (D : ℝ) ≤ D := by nlinarith [Nat.cast_nonneg (α := ℝ) D]
  have hf : ⌊(1 - eta) * (D : ℝ)⌋₊ ≤ D := Nat.floor_le_of_le hbD
  simp only [dilationFamily, Nat.card_Ioc, Nat.cast_sub hf]
  linarith [Nat.floor_le hb0]

theorem dilation_family_nonempty {D : ℕ} {eta : ℝ}
    (hD : 0 < D) (heta0 : 0 < eta) (heta1 : eta ≤ 1) :
    (dilationFamily D eta).Nonempty := by
  apply Finset.card_pos.mp
  have h := dilation_family_card_lower (D := D) heta0.le heta1
  have hp : (0 : ℝ) < eta * D := mul_pos heta0 (Nat.cast_pos.mpr hD)
  exact_mod_cast hp.trans_le h

theorem dilation_family_mono {D : ℕ} {eta xi : ℝ} (h : eta ≤ xi) :
    dilationFamily D eta ⊆ dilationFamily D xi := by
  apply Ioc_subset_Ioc_left
  apply Nat.floor_mono
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- The absolute error is taken before averaging over the half-dilation family. -/
def dilationError (a : ℕ → E) (D : ℕ) (u : ℝ) (b : E) : ℝ :=
  (∑ d ∈ dilationFamily D (1 / 2),
    ‖scalesMean a ((D : ℝ) * u / d) - b‖) /
      ((dilationFamily D (1 / 2)).card : ℝ)

theorem dilation_error_nonneg (a : ℕ → E) (D : ℕ) (u : ℝ) (b : E) :
    0 ≤ dilationError a D u b := by
  unfold dilationError
  positivity

/-- The finite form of absolute averaging removal from Lemma.
The exact cardinality of the nearby subfamily absorbs every rounding
error; D need only be positive.
-/
theorem dilation_abs_finite (a : ℕ → E) (ha : ∀ m, ‖a m‖ ≤ 1)
    {u : ℝ} {D : ℕ} {eta : ℝ} (hu : 1 ≤ u) (hD : 0 < D)
    (heta0 : 0 < eta) (heta : eta ≤ 1 / 2) (b : E) :
    ‖scalesMean a u - b‖ ≤
      10 * eta + 2 / u + dilationError a D u b / eta := by
  let U := dilationFamily D eta
  let V := dilationFamily D (1 / 2)
  have hU : U.Nonempty := dilation_family_nonempty hD heta0 (by linarith)
  have hV : V.Nonempty := dilation_family_nonempty hD (by norm_num) (by norm_num)
  have hcardV : (0 : ℝ) < V.card := by exact_mod_cast hV.card_pos
  have hUV : U ⊆ V := dilation_family_mono heta
  have hlocal : ∀ d ∈ U,
      ‖scalesMean a ((D : ℝ) * u / d) - scalesMean a u‖ ≤ 10 * eta + 2 / u := by
    intro d hd
    have hd' := mem_Ioc.mp hd
    have hb0 : 0 ≤ (1 - eta) * (D : ℝ) :=
      mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have hnear : (1 - eta) * (D : ℝ) ≤ d := (Nat.floor_lt hb0).mp hd'.1 |>.le
    exact scales_mean_near_dilation a ha hu (Nat.cast_pos.mpr hD) heta0.le heta
      (by exact_mod_cast hd'.2) hnear
  have hmain := mean_abs_of_subfamily U V hUV hU
    (fun d => scalesMean a ((D : ℝ) * u / d)) (scalesMean a u) b
    (10 * eta + 2 / u) hlocal
  have hVle : (V.card : ℝ) ≤ D := by
    dsimp [V, dilationFamily]
    simp only [Nat.card_Ioc]
    exact_mod_cast Nat.sub_le D _
  have hden : (V.card : ℝ) * eta ≤ U.card := by
    have hlow := dilation_family_card_lower (D := D) heta0.le (show eta ≤ 1 by linarith)
    change eta * D ≤ (U.card : ℝ) at hlow
    nlinarith [mul_le_mul_of_nonneg_left hVle heta0.le]
  have hsum : 0 ≤ ∑ d ∈ V, ‖scalesMean a ((D : ℝ) * u / d) - b‖ :=
    sum_nonneg (fun _ _ => norm_nonneg _)
  have herr : (∑ d ∈ V, ‖scalesMean a ((D : ℝ) * u / d) - b‖) / (U.card : ℝ) ≤
      dilationError a D u b / eta := by
    unfold dilationError
    rw [div_div]
    exact div_le_div_of_nonneg_left hsum (mul_pos hcardV heta0) hden
  linarith

/-- The real average over the upper dilation family restricted in advance. -/
def dilationMean (a : ℕ → ℝ) (D : ℕ) (u eta : ℝ) : ℝ :=
  (∑ d ∈ dilationFamily D eta, scalesMean a ((D : ℝ) * u / d)) /
    ((dilationFamily D eta).card : ℝ)

/-- The finite one-sided comparison. Restriction to the upper eta
fraction is part of the definition of the left-hand average. -/
theorem dilation_one_sided_finite (a : ℕ → ℝ) (ha : ∀ m, ‖a m‖ ≤ 1)
    {u : ℝ} {D : ℕ} {eta : ℝ} (hu : 1 ≤ u) (hD : 0 < D)
    (heta0 : 0 < eta) (heta : eta ≤ 1 / 2) :
    dilationMean a D u eta - 10 * eta - 2 / u ≤ scalesMean a u := by
  have hU := dilation_family_nonempty hD heta0 (show eta ≤ 1 by linarith)
  have hc : (0 : ℝ) < (dilationFamily D eta).card := by exact_mod_cast hU.card_pos
  have hlocal : ∀ d ∈ dilationFamily D eta,
      scalesMean a ((D : ℝ) * u / d) ≤ scalesMean a u + 10 * eta + 2 / u := by
    intro d hd
    have hd' := mem_Ioc.mp hd
    have hb0 : 0 ≤ (1 - eta) * (D : ℝ) :=
      mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have hnear : (1 - eta) * (D : ℝ) ≤ d := (Nat.floor_lt hb0).mp hd'.1 |>.le
    have h := scales_mean_near_dilation a ha hu (Nat.cast_pos.mpr hD) heta0.le heta
      (by exact_mod_cast hd'.2) hnear
    rw [Real.norm_eq_abs] at h
    linarith [(le_abs_self (scalesMean a ((D : ℝ) * u / d) - scalesMean a u))]
  have hs : (∑ d ∈ dilationFamily D eta, scalesMean a ((D : ℝ) * u / d)) ≤
      ((dilationFamily D eta).card : ℝ) * (scalesMean a u + 10 * eta + 2 / u) := by
    calc
      _ ≤ ∑ _d ∈ dilationFamily D eta, (scalesMean a u + 10 * eta + 2 / u) :=
        sum_le_sum hlocal
      _ = _ := by simp only [sum_const, nsmul_eq_mul]
  have hm : dilationMean a D u eta ≤ scalesMean a u + 10 * eta + 2 / u := by
    unfold dilationMean
    apply (div_le_iff₀ hc).mpr
    simpa [mul_comm] using hs
  linarith

/-- Every scale average is bounded by two on scales u≥1. -/
theorem scales_mean_norm_le_two (a : ℕ → E) (ha : ∀ m, ‖a m‖ ≤ 1)
    {u : ℝ} (hu : 1 ≤ u) : ‖scalesMean a u‖ ≤ 2 := by
  have hu0 : 0 < u := by linarith
  rw [scalesMean, norm_smul]
  have h := scales_sum_norm a ha hu0.le
  simp only [Real.norm_eq_abs, abs_inv, abs_of_pos hu0]
  calc
    _ ≤ u⁻¹ * (u + 1) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hu0.le)
    _ ≤ 2 := by
      rw [← div_eq_inv_mul]
      apply (div_le_iff₀ hu0).mpr
      linarith

theorem dilation_mean_abs_le_two (a : ℕ → ℝ) (ha : ∀ m, ‖a m‖ ≤ 1)
    {u : ℝ} {D : ℕ} {eta : ℝ} (hu : 1 ≤ u) (hD : 0 < D)
    (heta0 : 0 < eta) (heta1 : eta ≤ 1) :
    |dilationMean a D u eta| ≤ 2 := by
  have hU := dilation_family_nonempty hD heta0 heta1
  have hc : (0 : ℝ) < (dilationFamily D eta).card := by exact_mod_cast hU.card_pos
  have hu0 : 0 < u := by linarith
  have hlocal : ∀ d ∈ dilationFamily D eta,
      |scalesMean a ((D : ℝ) * u / d)| ≤ 2 := by
    intro d hd
    have hd' := mem_Ioc.mp hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (Nat.zero_le _).trans_lt hd'.1
    have hdu : u ≤ (D : ℝ) * u / d := by
      apply (le_div_iff₀ hd0).mpr
      have hle : (d : ℝ) ≤ D := by exact_mod_cast hd'.2
      nlinarith [mul_le_mul_of_nonneg_right hle hu0.le]
    exact scales_mean_norm_le_two a ha (hu.trans hdu)
  unfold dilationMean
  rw [abs_div, abs_of_pos hc]
  apply (div_le_iff₀ hc).mpr
  calc
    _ ≤ ∑ d ∈ dilationFamily D eta, |scalesMean a ((D : ℝ) * u / d)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ dilationFamily D eta, (2 : ℝ) := sum_le_sum hlocal
    _ = _ := by simp [mul_comm]

#print axioms scales_mean_norm_difference
#print axioms dilation_one_sided_finite
#print axioms dilation_abs_finite
#print axioms scales_mean_near_dilation
#print axioms mean_abs_of_subfamily

end LambertDigits.Probability
