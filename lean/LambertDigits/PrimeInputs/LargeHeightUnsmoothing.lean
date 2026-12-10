import LambertDigits.PrimeInputs.Foundations
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Uniform removal of exponential smoothing

For coefficients of norm at most 1/n, a single endpoint causes absolute
error at most 3. The difference of two endpoints therefore costs at most 6.
This step needs no number theory.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.PrimeInputs

def expTruncation (Y : ℝ) (n : ℕ) : ℝ := Real.exp (-(n : ℝ) / Y)

def sharpTruncation (Y : ℝ) (n : ℕ) : ℝ := if (n : ℝ) ≤ Y then 1 else 0

def endpointError (Y : ℝ) (n : ℕ) : ℝ :=
  |expTruncation Y n - sharpTruncation Y n| / (n : ℝ)

private def headMajorant (Y : ℝ) (n : ℕ) : ℝ :=
  if n ∈ Finset.Icc 1 ⌊Y⌋₊ then 1 / Y else 0

theorem summable_exp_truncation {Y : ℝ} (hY : 0 < Y) :
    Summable (expTruncation Y) := by
  have h := summable_geometric_of_lt_one (Real.exp_pos (-1 / Y)).le
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hY))
  apply h.congr
  intro n
  simp only [expTruncation, ← Real.exp_nat_mul]
  congr 1
  ring

theorem tsum_exp_truncation {Y : ℝ} (hY : 0 < Y) :
    (∑' n : ℕ, expTruncation Y n) = (1 - Real.exp (-1 / Y))⁻¹ := by
  convert tsum_geometric_of_lt_one (Real.exp_pos (-1 / Y)).le
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hY)) using 1
  apply tsum_congr
  intro n
  simp only [expTruncation, ← Real.exp_nat_mul]
  congr 1
  ring

theorem exp_geometric_majorant {Y : ℝ} (hY : 1 ≤ Y) :
    (1 - Real.exp (-1 / Y))⁻¹ / Y ≤ 2 := by
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hr0 : 0 < Real.exp (-1 / Y) := Real.exp_pos _
  have hr1 : Real.exp (-1 / Y) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hY0)
  have hm : Real.exp (-1 / Y) * (1 / Y + 1) ≤ 1 := by
    calc
      _ ≤ Real.exp (-1 / Y) * Real.exp (1 / Y) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hr0.le
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hrY : (Y + 1) * Real.exp (-1 / Y) ≤ Y := by
    have hh := mul_le_mul_of_nonneg_right hm hY0.le
    field_simp [hY0.ne'] at hh
    simpa only [neg_div, add_comm, mul_comm] using hh
  rw [div_le_iff₀ hY0, inv_le_iff_one_le_mul₀ (sub_pos.mpr hr1)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hY) (sub_nonneg.mpr hr1.le)]

private theorem summable_head_majorant (Y : ℝ) : Summable (headMajorant Y) := by
  apply summable_of_ne_finset_zero (s := Finset.Icc 1 ⌊Y⌋₊)
  intro n hn
  simp [headMajorant, hn]

private theorem tsum_head_majorant_le {Y : ℝ} (hY : 1 ≤ Y) :
    (∑' n : ℕ, headMajorant Y n) ≤ 1 := by
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊Y⌋₊) (by
    intro n hn; simp [headMajorant, hn])]
  simp only [headMajorant, Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const,
    nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  rw [mul_one_div, div_le_one hY0]
  exact Nat.floor_le hY0.le

theorem endpoint_error_le {Y : ℝ} (hY : 1 ≤ Y) (n : ℕ) :
    endpointError Y n ≤ headMajorant Y n + expTruncation Y n / Y := by
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  by_cases hn : n = 0
  · subst n
    simp [endpointError, expTruncation, headMajorant]
    positivity
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  by_cases hnY : (n : ℝ) ≤ Y
  · have hnF : n ∈ Finset.Icc 1 ⌊Y⌋₊ :=
      Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn,
        (Nat.le_floor_iff hY0.le).mpr hnY⟩
    have he1 : expTruncation Y n ≤ 1 := Real.exp_le_one_iff.mpr (by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn0.le) hY0.le)
    have he : 1 - expTruncation Y n ≤ (n : ℝ) / Y := by
      have h := Real.add_one_le_exp (-(n : ℝ) / Y)
      simp only [expTruncation, neg_div] at *
      linarith
    have hmain : endpointError Y n ≤ 1 / Y := by
      simp only [endpointError, sharpTruncation, if_pos hnY,
        abs_of_nonpos (sub_nonpos.mpr he1)]
      apply (div_le_iff₀ hn0).mpr
      calc
        _ = 1 - expTruncation Y n := by ring
        _ ≤ (n : ℝ) / Y := he
        _ = _ := by ring
    simp only [headMajorant, if_pos hnF]
    exact hmain.trans (le_add_of_nonneg_right
      (div_nonneg (Real.exp_pos _).le hY0.le))
  · have hnF : n ∉ Finset.Icc 1 ⌊Y⌋₊ := by
      intro hnmem
      exact hnY ((Nat.le_floor_iff hY0.le).mp (Finset.mem_Icc.mp hnmem).2)
    simp only [endpointError, expTruncation, sharpTruncation, if_neg hnY, sub_zero,
      abs_of_pos (Real.exp_pos _), headMajorant, if_neg hnF, zero_add]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hY0 (le_of_not_ge hnY)

theorem summable_endpoint_error {Y : ℝ} (hY : 1 ≤ Y) :
    Summable (endpointError Y) := by
  have hb := (summable_head_majorant Y).add
    ((summable_exp_truncation (zero_lt_one.trans_le hY)).div_const Y)
  exact hb.of_nonneg_of_le (fun n => by dsimp [endpointError]; positivity)
    (endpoint_error_le hY)

theorem tsum_endpoint_error_le {Y : ℝ} (hY : 1 ≤ Y) :
    (∑' n : ℕ, endpointError Y n) ≤ 3 := by
  have hs := summable_head_majorant Y
  have ht := (summable_exp_truncation (zero_lt_one.trans_le hY)).div_const Y
  calc
    _ ≤ ∑' n : ℕ, (headMajorant Y n + expTruncation Y n / Y) :=
      (summable_endpoint_error hY).tsum_le_tsum (endpoint_error_le hY) (hs.add ht)
    _ = (∑' n : ℕ, headMajorant Y n) + (1 - Real.exp (-1 / Y))⁻¹ / Y := by
      rw [hs.tsum_add ht, tsum_div_const, tsum_exp_truncation (zero_lt_one.trans_le hY)]
    _ ≤ 3 := by linarith [tsum_head_majorant_le hY, exp_geometric_majorant hY]

/-- The error comparison holds for arbitrary complex coefficients;
the number-theoretic norm bound is inserted only in the application. -/
theorem norm_weighted_endpoint_error_le (a : ℕ → ℂ)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ 1 / (n : ℝ)) (Y : ℝ) (n : ℕ) :
    ‖a n * ((expTruncation Y n - sharpTruncation Y n : ℝ) : ℂ)‖ ≤
      endpointError Y n := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (1 / (n : ℝ)) * |expTruncation Y n - sharpTruncation Y n| :=
      mul_le_mul_of_nonneg_right (ha n) (abs_nonneg _)
    _ = _ := by dsimp [endpointError]; ring

theorem summable_weighted_endpoint_error (a : ℕ → ℂ)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ 1 / (n : ℝ)) {Y : ℝ} (hY : 1 ≤ Y) :
    Summable (fun n : ℕ =>
      a n * ((expTruncation Y n - sharpTruncation Y n : ℝ) : ℂ)) :=
  (summable_endpoint_error hY).of_norm_bounded
    (norm_weighted_endpoint_error_le a ha Y)

theorem norm_tsum_weighted_endpoint_error_le (a : ℕ → ℂ)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ 1 / (n : ℝ)) {Y : ℝ} (hY : 1 ≤ Y) :
    ‖∑' n : ℕ,
      a n * ((expTruncation Y n - sharpTruncation Y n : ℝ) : ℂ)‖ ≤ 3 := by
  have hnorm : Summable (fun n : ℕ =>
      ‖a n * ((expTruncation Y n - sharpTruncation Y n : ℝ) : ℂ)‖) :=
    (summable_endpoint_error hY).of_nonneg_of_le (fun n => norm_nonneg _)
      (norm_weighted_endpoint_error_le a ha Y)
  exact (norm_tsum_le_tsum_norm hnorm).trans
    ((hnorm.tsum_le_tsum (norm_weighted_endpoint_error_le a ha Y)
      (summable_endpoint_error hY)).trans (tsum_endpoint_error_le hY))

theorem norm_tsum_two_endpoint_error_le (a : ℕ → ℂ)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ 1 / (n : ℝ)) {Y₀ Y₁ : ℝ}
    (hY₀ : 1 ≤ Y₀) (hY₁ : 1 ≤ Y₁) :
    ‖∑' n : ℕ, a n * (((expTruncation Y₁ n - expTruncation Y₀ n) -
      (sharpTruncation Y₁ n - sharpTruncation Y₀ n) : ℝ) : ℂ)‖ ≤ 6 := by
  have heq : (fun n : ℕ => a n * (((expTruncation Y₁ n - expTruncation Y₀ n) -
      (sharpTruncation Y₁ n - sharpTruncation Y₀ n) : ℝ) : ℂ)) =
      (fun n : ℕ => a n * ((expTruncation Y₁ n - sharpTruncation Y₁ n : ℝ) : ℂ) -
        a n * ((expTruncation Y₀ n - sharpTruncation Y₀ n : ℝ) : ℂ)) := by
    funext n
    push_cast
    ring
  rw [heq, (summable_weighted_endpoint_error a ha hY₁).tsum_sub
    (summable_weighted_endpoint_error a ha hY₀)]
  exact (norm_sub_le _ _).trans (by
    linarith [norm_tsum_weighted_endpoint_error_le a ha hY₁,
      norm_tsum_weighted_endpoint_error_le a ha hY₀])

theorem sharp_truncation_sub {Y₀ Y₁ : ℝ} (hY : Y₀ ≤ Y₁) (n : ℕ) :
    sharpTruncation Y₁ n - sharpTruncation Y₀ n =
      if Y₀ < (n : ℝ) ∧ (n : ℝ) ≤ Y₁ then 1 else 0 := by
  by_cases hn₀ : (n : ℝ) ≤ Y₀
  · simp [sharpTruncation, hn₀, hn₀.trans hY, not_lt.mpr hn₀]
  · by_cases hn₁ : (n : ℝ) ≤ Y₁ <;>
      simp [sharpTruncation, hn₀, hn₁, lt_of_not_ge hn₀]

theorem norm_harmonic_bounded_le_one (a : ℕ → ℂ)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ 1 / (n : ℝ)) (n : ℕ) : ‖a n‖ ≤ 1 := by
  rcases n with _ | n
  · exact (ha 0).trans (by norm_num)
  · exact (ha (n + 1)).trans (by
      apply (div_le_one (by positivity : (0 : ℝ) < (n + 1 : ℕ))).mpr
      exact_mod_cast Nat.le_add_left 1 n)

theorem summable_weighted_exp_truncation (a : ℕ → ℂ)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ 1 / (n : ℝ)) {Y : ℝ} (hY : 0 < Y) :
    Summable (fun n : ℕ => a n * (expTruncation Y n : ℂ)) := by
  apply (summable_exp_truncation hY).of_norm_bounded
  intro n
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (show 0 < expTruncation Y n from Real.exp_pos _)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le
    (norm_harmonic_bounded_le_one a ha n)

theorem tsum_weighted_sharp_difference (a : ℕ → ℂ) {Y₀ Y₁ : ℝ}
    (hY₁ : 0 ≤ Y₁) (hY : Y₀ ≤ Y₁) :
    (∑' n : ℕ, a n * ((sharpTruncation Y₁ n -
      sharpTruncation Y₀ n : ℝ) : ℂ)) =
      ∑ n ∈ (Finset.range (⌊Y₁⌋₊ + 1)).filter (fun n : ℕ => Y₀ < (n : ℝ)), a n := by
  let P := (Finset.range (⌊Y₁⌋₊ + 1)).filter (fun n : ℕ => Y₀ < (n : ℝ))
  have hmem (n : ℕ) : n ∈ P ↔ Y₀ < (n : ℝ) ∧ (n : ℝ) ≤ Y₁ := by
    simp only [P, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
      Nat.le_floor_iff hY₁, and_comm]
  have hf (n : ℕ) : a n * ((sharpTruncation Y₁ n -
      sharpTruncation Y₀ n : ℝ) : ℂ) = if n ∈ P then a n else 0 := by
    simp only [sharp_truncation_sub hY, ← hmem n]
    split_ifs <;> simp
  simp_rw [hf]
  rw [tsum_eq_sum (s := P) (by intro n hn; simp [hn])]
  apply Finset.sum_congr rfl
  intro n hn
  simp [hn]

/-- The completed comparison needed for the later prime-block application:
a smoothed infinite sum against the finite sharp block. -/
theorem norm_exp_block_sub_sharp_block_le (a : ℕ → ℂ)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ 1 / (n : ℝ)) {Y₀ Y₁ : ℝ}
    (hY₀ : 1 ≤ Y₀) (hY : Y₀ ≤ Y₁) :
    ‖(∑' n : ℕ, a n * ((expTruncation Y₁ n - expTruncation Y₀ n : ℝ) : ℂ)) -
      ∑ n ∈ (Finset.range (⌊Y₁⌋₊ + 1)).filter (fun n : ℕ => Y₀ < (n : ℝ)), a n‖ ≤ 6 := by
  have hY₁ : 1 ≤ Y₁ := hY₀.trans hY
  have hsmooth : Summable (fun n : ℕ =>
      a n * ((expTruncation Y₁ n - expTruncation Y₀ n : ℝ) : ℂ)) := by
    simp_rw [Complex.ofReal_sub, mul_sub]
    exact (summable_weighted_exp_truncation a ha (zero_lt_one.trans_le hY₁)).sub
      (summable_weighted_exp_truncation a ha (zero_lt_one.trans_le hY₀))
  have hsharp : Summable (fun n : ℕ =>
      a n * ((sharpTruncation Y₁ n - sharpTruncation Y₀ n : ℝ) : ℂ)) := by
    apply summable_of_ne_finset_zero (s := Finset.range (⌊Y₁⌋₊ + 1))
    intro n hn
    have hn₁ : ¬(n : ℝ) ≤ Y₁ := by
      contrapose! hn
      exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr
        ((Nat.le_floor_iff (zero_le_one.trans hY₁)).mpr hn))
    have hn₀ : ¬(n : ℝ) ≤ Y₀ := fun hn => hn₁ (hn.trans hY)
    simp [sharpTruncation, hn₁, hn₀]
  rw [← tsum_weighted_sharp_difference a (zero_le_one.trans hY₁) hY,
    ← hsmooth.tsum_sub hsharp]
  simpa only [← mul_sub, ← Complex.ofReal_sub] using
    norm_tsum_two_endpoint_error_le a ha hY₀ hY₁

#print axioms tsum_endpoint_error_le
#print axioms norm_tsum_two_endpoint_error_le
#print axioms norm_exp_block_sub_sharp_block_le

end LambertDigits.PrimeInputs
