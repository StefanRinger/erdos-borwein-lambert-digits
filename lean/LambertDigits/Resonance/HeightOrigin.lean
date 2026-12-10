import LambertDigits.Resonance.HeightScale
import LambertDigits.Resonance.CoverageGood

/-! # One integer origin for the root windows of an entire array -/

noncomputable section
open Filter Real
open scoped Topology
namespace LambertDigits.Resonance.Lattice.Scales
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Normality.Divergence.Exponential.ActiveParameters

variable {a : Fin 1 → ℕ} {d : MultiValueData a} {S : Scales} {Y : ℕ}

theorem Good.window (h : S.Good d Y) {N : ℕ} {w : ℝ}
    (hN : 1 ≤ N) (hw : 0 < w) (he : S.ε ≤ w / 10)
    (hl : 8 * (N : ℝ) ≤ lambda d.majorantModel Y) :
    ∃ n, Origin (S.grid d Y) (mu d.majorantModel Y) (vbar d Y) n N w ∧
      (n : ℝ) ≤ 2 * lambda d.majorantModel Y ∧
      ((n + 5 * S.H d Y : ℕ) : ℝ) ≤ 6 * lambda d.majorantModel Y := by
  let n := ⌊mu d.majorantModel Y + (vbar d Y : ℝ) - 3 * S.H d Y⌋₊
  have hv : (0 : ℝ) ≤ vbar d Y := by exact_mod_cast h.hv
  have hμ := h.hμ
  have hs := h.hsmall
  have hu := h.hsum
  have h0 : 0 ≤ (L0 d.majorantModel Y : ℝ) := Nat.cast_nonneg _
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn := Nat.floor_le (show 0 ≤ mu d.majorantModel Y + (vbar d Y : ℝ) -
    3 * S.H d Y by linarith)
  have hn' : mu d.majorantModel Y + (vbar d Y : ℝ) - 3 * S.H d Y < (n : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hH : (1 : ℝ) ≤ S.H d Y := by
    exact_mod_cast (show 1 ≤ S.H d Y from h.valid.hH)
  have hns : (N : ℝ) ≤ n := by linarith
  have hbig : mu d.majorantModel Y ≤ 4 * (n : ℝ) := by linarith
  have hroot : sqrt (mu d.majorantModel Y) ≤ 2 * sqrt n := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith
  have hue : (S.H d Y : ℝ) ≤ S.ε * sqrt (mu d.majorantModel Y) := by
    have hpos : 0 < S.H d Y := h.valid.hH
    exact Nat.floor_le (Nat.floor_pos.mp hpos |>.trans' zero_le_one)
  change (n : ℝ) ≤ _ at hn
  refine ⟨n, ⟨by exact_mod_cast hns, hn, ?_, ?_⟩, by linarith, ?_⟩
  · change mu d.majorantModel Y + (vbar d Y : ℝ) + S.H d Y ≤ (n : ℝ) + 5 * S.H d Y
    linarith
  · change 5 * (S.H d Y : ℝ) ≤ _
    linarith [mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg (mu d.majorantModel Y)),
      mul_le_mul_of_nonneg_left hroot hw.le]
  · push_cast
    linarith

theorem Good.height_lower (h : S.Good d Y) (he : 0 < S.ε) :
    S.ε / 4 * sqrt (lambda d.majorantModel Y) ≤ S.H d Y := by
  have hh : sqrt (lambda d.majorantModel Y) ≤ 2 * sqrt (mu d.majorantModel Y) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (mu_nonneg d.majorantModel Y)]
    linarith [h.hμ, mu_nonneg d.majorantModel Y]
  linarith [mul_le_mul_of_nonneg_left hh he.le, h.hlo]

end LambertDigits.Resonance.Lattice.Scales
