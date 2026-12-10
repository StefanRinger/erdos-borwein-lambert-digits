import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AGlobalExceptions
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.CubicRegularityScale

/-! # The displayed regularity error in the closed A bound tends to zero -/

open Finset Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem aRegularityError_nonneg (N J T : ℕ) (e : ℕ → ℕ) :
    0 ≤ aRegularityError N J T e := by
  unfold aRegularityError
  positivity

theorem aRegularityError_le_cubic (J : ℕ → ℕ) {N : ℕ}
    (hT : 0 < cubicSmallCutoff N) :
    aRegularityError N (J N) (cubicSmallCutoff N) (fun _ => linearSmallCap N) ≤
      cubicRegularityError J N := by
  have hp := prime_square_tail_le (z := 3 * N) hT
  have hs := small_overflow_mass_le (T := cubicSmallCutoff N)
    (pow_pos (by decide : 0 < 2) (linearSmallCap N)) (fun _ => linearSmallCap N)
    (fun p hp => Nat.pow_le_pow_left (mem_smallPrimeWindow.mp hp).1.two_le _)
  unfold aRegularityError cubicRegularityError
  apply mul_le_mul_of_nonneg_left (add_le_add hp _) (by positivity)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hs

theorem aRegularityError_cubic_tendsto_zero (J : ℕ → ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hJ : ∀ᶠ N in atTop, (J N : ℝ) ≤ A * farTailLogScale N) :
    Tendsto (fun N => aRegularityError N (J N) (cubicSmallCutoff N)
      (fun _ => linearSmallCap N)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun N => aRegularityError_nonneg _ _ _ _)) _
    (cubicRegularityError_tendsto_zero J hA hJ)
  filter_upwards [farTailLogScale_tendsto_atTop.eventually_ge_atTop 1] with N hN
  have hx : (0 : ℝ) < farTailLogScale N := by linarith
  have hTr : (0 : ℝ) < cubicSmallCutoff N :=
    lt_of_lt_of_le (pow_pos hx 3) (Nat.le_ceil _)
  exact aRegularityError_le_cubic J (by exact_mod_cast hTr)

end LambertDigits.Digits.Foundation.Resonant
