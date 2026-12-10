import LambertDigits.Rates.Effective.TailAtScale
import LambertDigits.Rates.Effective.ArithmeticTests
import LambertDigits.Rates.Effective.Crossing

/-! # One explicit mass threshold for the common tail

`thm:rate`: every later mass above this numerical threshold satisfies
all common-tail tests. No scale is chosen from an eventual statement.
-/

noncomputable section
open Finset Filter Real LambertDigits.Normality.Divergence LambertDigits.Rates LambertDigits.Rates.Arithmetic
open LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical BigOperators

namespace LambertDigits.Rates.Effective
variable {a : ℕ}

/-- The arithmetic tests, the explicit square-root Mertens window, and
the finite exponential absorption are controlled by one displayed term. -/
def tailMassThreshold (d : MStarDataDiv a) (B : ℕ) : ℝ :=
  max (arithmeticMassThreshold d B)
    (max (sqrtMassWindowThreshold + 2) (max 1 (commonTailConstant d B)))

theorem mass_le_scale_of_arithmeticThreshold (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) : lambda d Y ≤ (Y : ℝ) := by
  have hm := mass_ge_4096 d B Y hmass
  have hp : lambda d Y ≤ lambda d Y^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ lambda d Y)
      (by decide : (1 : ℕ) ≤ 4)
  have hpoly : lambda d Y ≤ 92 * lambda d Y^4 := by
    nlinarith [pow_nonneg (d.activeScale_pos (Y : ℝ)).le 4]
  exact hpoly.trans ((fourth_power_le_log_scale d Y hm).trans
    (log_le_self (Nat.cast_nonneg Y)))

theorem read_length_le_sample_of_mass (d : MStarDataDiv a) {B : ℕ}
    (hB : 2 ≤ B) (Y : ℕ) (hmass : arithmeticMassThreshold d B ≤ lambda d Y) :
    J d B Y ≤ N d Y := by
  have ht := offsets_le_sample d hB Y hmass
  have hmul : J d B Y + 1 ≤ T d B Y := by
    simpa only [T, Nat.succ_eq_add_one, Nat.zero_add, one_mul] using
      Nat.mul_le_mul_right (J d B Y + 1) (Nat.succ_le_of_lt (D_pos d Y))
  exact (Nat.le_succ (J d B Y)).trans (hmul.trans ht)

/-- Every sample mass in the explicit common-tail range differs from
the output mass by at most one. -/
theorem sample_mass_le_of_tailThreshold (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : tailMassThreshold d B ≤ lambda d Y) :
    activeMass d.P₀ (4 * (N d Y : ℝ)) ≤ lambda d Y + 1 := by
  have ha : arithmeticMassThreshold d B ≤ lambda d Y := (le_max_left _ _).trans hmass
  have hD := dilation_le_quarter_mass d B Y ha
  have hm := mass_le_scale_of_arithmeticThreshold d B Y ha
  have hfourD : 4 * (D d Y : ℝ) ≤ Y := by linarith
  have hroot : sqrt (4 * (N d Y : ℝ)) ≤ Y := by
    apply sqrt_le_iff.mpr
    refine ⟨Nat.cast_nonneg Y, ?_⟩
    unfold N
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hfourD (Nat.cast_nonneg Y)]
  have hYN : (Y : ℝ) ≤ N d Y := by exact_mod_cast Y_le_N d Y
  have hYX : (Y : ℝ) ≤ 4 * (N d Y : ℝ) := by linarith [show (0 : ℝ) ≤ N d Y from Nat.cast_nonneg _]
  have ht : sqrtMassWindowThreshold + 2 ≤ lambda d Y :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hmass)
  have hcrude := activeMass_nat_le d.P₀ Y
  change lambda d Y ≤ (Y : ℝ) + 2 at hcrude
  have hX : sqrtMassWindowThreshold ≤ 4 * (N d Y : ℝ) := by linarith
  have hh := (activeMass_sqrt_loss_of_threshold d.P₀ hX hroot hYX).1
  change activeMass d.P₀ (4 * (N d Y : ℝ)) - 1 ≤ lambda d Y at hh
  linarith

/-- `thm:rate`, common-tail test: the actual residue-source tail
probability is at most `1 / nu` at every mass above the explicit threshold.
-/
theorem tailEvent_probability_of_mass (d : MStarDataDiv a) {B : ℕ}
    (hB : 2 ≤ B) (Y : ℕ) (hmass : tailMassThreshold d B ≤ lambda d Y) :
    averageAPBadProbability (fun _ n => tailEvent d B Y n) (N d Y) (Q d Y) ≤
      1 / nu d Y := by
  have ha : arithmeticMassThreshold d B ≤ lambda d Y := (le_max_left _ _).trans hmass
  have hC : commonTailConstant d B ≤ lambda d Y :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hmass))
  have hD := dilation_le_quarter_mass d B Y ha
  have hm := d.activeScale_pos (Y : ℝ)
  exact tailEvent_probability_inv_nu_at d hB Y
    (two_modulus_le_sample d B Y ha) (read_length_le_sample_of_mass d hB Y ha)
    (by change 0 < lambda d Y at hm; linarith)
    (sample_mass_le_of_tailThreshold d B Y hmass) hC

end LambertDigits.Rates.Effective
