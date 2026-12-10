import LambertDigits.Pairs.FixedGap.CentralMassScale
import LambertDigits.Pairs.FixedGap.LowParameters
import LambertDigits.Pairs.FixedGap.ExceptionRates

/-! # The finite five-term numerical error budget -/
noncomputable section
open Filter Real
open scoped Topology
namespace LambertDigits.Pairs.FixedGap

/-- Paper: lem:sg-progressions (Lemma C.2), the finite numerical budget preserves all source-mass factors. -/
theorem fiveTermBudgetBound {K R D H L ell ν p μ w q γ : ℝ}
    (hK : 0 < K) (hR : 0 < R) (hD : 0 < D) (hH : 0 < H)
    (hL : 1 ≤ L) (hlam : 1 ≤ ell) (hnu : 1 ≤ ν ^ 2)
    (hp : 0 < p) (hmu : 0 < μ) (hw : 0 ≤ w) (hwbound : w ≤ 2 * ν ^ 2)
    (hq : 0 ≤ q) (hqbound : q ≤ p) (hγ : 0 ≤ γ) (hγbound : γ ≤ 1)
    (hsmall : 1 / ell ^ 4 ≤ p) (hskellam : L ^ 3 / (μ * sqrt μ) ≤ p) :
    (2 * K / L) * (14 / ell ^ 5) +
      (R * D * w / L ^ 2) * (1 + γ) * (p * (1 + 2 * L) + 8 / ell ^ 4) +
      (1 + γ) * (8 * (K / L) / ell ^ 4) +
      q * (K / L) + H * L ^ 2 / (μ * sqrt μ) ≤
      (45 * K + 44 * R * D + H) * p * (ν ^ 2 / L) := by
  have hLp : 0 < L := by linarith
  have hlam0 : 0 < ell := by linarith
  have hden : 0 < μ * sqrt μ := by positivity
  have hpnu : p ≤ p * ν ^ 2 := le_mul_of_one_le_right hp.le hnu
  have hsmall5 : 1 / ell ^ 5 ≤ p :=
    (one_div_le_one_div_of_le (pow_pos hlam0 4)
      (pow_le_pow_right₀ hlam (by decide : 4 ≤ 5))).trans hsmall
  have hfirst : (2 * K / L) * (14 / ell ^ 5) ≤ 28 * K * p * (ν ^ 2 / L) := by
    calc
      _ = (28 * K / L) * (1 / ell ^ 5) := by ring
      _ ≤ (28 * K / L) * p := mul_le_mul_of_nonneg_left hsmall5 (by positivity)
      _ ≤ (28 * K / L) * (p * ν ^ 2) := mul_le_mul_of_nonneg_left hpnu (by positivity)
      _ = _ := by ring
  have hmodel : p * (1 + 2 * L) + 8 / ell ^ 4 ≤ 11 * p * L := by
    have hs : 8 / ell ^ 4 ≤ 8 * p := by
      calc
        _ = 8 * (1 / ell ^ 4) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (by norm_num)
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hL)]
  have hsecond : (R * D * w / L ^ 2) * (1 + γ) *
      (p * (1 + 2 * L) + 8 / ell ^ 4) ≤ 44 * R * D * p * (ν ^ 2 / L) := by
    calc
      _ ≤ (R * D * (2 * ν ^ 2) / L ^ 2) * 2 * (11 * p * L) := by
        gcongr
        · linarith
      _ = _ := by field_simp <;> ring
  have hthird : (1 + γ) * (8 * (K / L) / ell ^ 4) ≤ 16 * K * p * (ν ^ 2 / L) := by
    calc
      _ = (1 + γ) * (8 * K / L) * (1 / ell ^ 4) := by ring
      _ ≤ 2 * (8 * K / L) * p := by gcongr; linarith
      _ ≤ 2 * (8 * K / L) * (p * ν ^ 2) := mul_le_mul_of_nonneg_left hpnu (by positivity)
      _ = _ := by ring
  have hfourth : q * (K / L) ≤ K * p * (ν ^ 2 / L) := by
    calc
      _ ≤ p * (K / L) := mul_le_mul_of_nonneg_right hqbound (by positivity)
      _ ≤ (p * ν ^ 2) * (K / L) := mul_le_mul_of_nonneg_right hpnu (by positivity)
      _ = _ := by ring
  have hfifth : H * L ^ 2 / (μ * sqrt μ) ≤ H * p * (ν ^ 2 / L) := by
    calc
      _ = (H / L) * (L ^ 3 / (μ * sqrt μ)) := by field_simp <;> ring
      _ ≤ (H / L) * p := mul_le_mul_of_nonneg_left hskellam (by positivity)
      _ ≤ (H / L) * (p * ν ^ 2) := mul_le_mul_of_nonneg_left hpnu (by positivity)
      _ = _ := by ring
  linarith

end LambertDigits.Pairs.FixedGap
#print axioms LambertDigits.Pairs.FixedGap.fiveTermBudgetBound
