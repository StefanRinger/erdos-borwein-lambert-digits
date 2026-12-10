import LambertDigits.Profiles.Adaptive.OmittedPrimes

/-! # Finite-size conditions for the actual remainder moment -/
noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Window
open LambertDigits.Arithmetic.Model.PaperParameter (lambda nu)

/-- Paper: lem:window (Lemma F.31(b)), the elementary omitted-set cardinality.
-/
theorem omittedPrimesCardLeFloor (Y : ℝ) :
    (omittedPrimes Y).card ≤ ⌊Y ^ (1 / 3 : ℝ)⌋₊ := by
  have hsub : omittedPrimes Y ⊆ Icc 1 ⌊Y ^ (1 / 3 : ℝ)⌋₊ := by
    intro p hp
    have hprime := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
    exact mem_Icc.mpr ⟨hprime.2.one_le, hprime.1⟩
  simpa using Finset.card_le_card hsub

/-- Paper: lem:window (Lemma F.31(b)), the exact condition for the finite
prime-divisor variance estimate.
-/
theorem omittedPrimesCardSquaredBound {Y : ℝ} (hY : 1 ≤ Y) :
    (omittedPrimes Y).card ^ 2 ≤ ⌊5 * Y⌋₊ := by
  have hY0 : 0 ≤ Y := by linarith
  have hcard : ((omittedPrimes Y).card : ℝ) ≤ Y ^ (1 / 3 : ℝ) :=
    (show ((omittedPrimes Y).card : ℝ) ≤ (⌊Y ^ (1 / 3 : ℝ)⌋₊ : ℝ) by
      exact_mod_cast omittedPrimesCardLeFloor Y).trans
        (Nat.floor_le (Real.rpow_nonneg hY0 _))
  have hsquare : (Y ^ (1 / 3 : ℝ)) ^ 2 ≤ Y := by
    calc
      (Y ^ (1 / 3 : ℝ)) ^ 2 = Y ^ ((1 / 3 : ℝ) * (2 : ℝ)) :=
        (Real.rpow_mul_natCast hY0 (1 / 3) 2).symm
      _ = Y ^ (2 / 3 : ℝ) := by congr 1; norm_num
      _ ≤ Y := Real.rpow_le_self_of_one_le hY (by norm_num)
  have hbound : ((omittedPrimes Y).card : ℝ) ^ 2 ≤ 5 * Y := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (omittedPrimes Y).card) hcard 2
    exact hsq.trans (hsquare.trans (by linarith))
  apply Nat.le_floor
  exact_mod_cast hbound

/-- Paper: lem:window (Lemma F.31(b)), all finite remainder conditions
hold simultaneously through every sufficiently large real scale.
-/
theorem remainderScalesEventually :
    ∀ᶠ Y : ℝ in atTop,
      1 ≤ Y ^ (1 / 3 : ℝ) ∧ 0 < ⌊5 * Y⌋₊ ∧
      (⌊5 * Y⌋₊ : ℝ) < (Y ^ (1 / 3 : ℝ)) ^ 4 ∧
      ((omittedPrimes Y).card : ℝ) ^ 2 ≤ (⌊5 * Y⌋₊ : ℝ) ∧
      omittedPrimeMass Y ≤ 21 * nu Y := by
  have hx : Tendsto (fun Y : ℝ => Y ^ (1 / 3 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)
  filter_upwards [omittedPrimeMassBoundEventually, hx.eventually_ge_atTop 6,
    eventually_ge_atTop (1 : ℝ)] with Y hmass hx hY
  have hY0 : 0 < Y := by linarith
  have hX : 1 ≤ ⌊5 * Y⌋₊ := Nat.le_floor (by norm_num only [Nat.cast_one]; linarith)
  have hpower : (Y ^ (1 / 3 : ℝ)) ^ 4 = Y * Y ^ (1 / 3 : ℝ) := by
    calc
      _ = Y ^ ((1 / 3 : ℝ) * 4) := (Real.rpow_mul_natCast hY0.le (1 / 3) 4).symm
      _ = Y ^ (1 + (1 / 3 : ℝ)) := by congr 1; norm_num
      _ = _ := by rw [Real.rpow_add hY0, Real.rpow_one]
  refine ⟨by linarith, by omega, ?_, ?_, hmass⟩
  · rw [hpower]
    have hfloor := Nat.floor_le (show 0 ≤ 5 * Y by positivity)
    have hmul := mul_lt_mul_of_pos_left
      (show (5 : ℝ) < Y ^ (1 / 3 : ℝ) by linarith) hY0
    nlinarith
  · exact_mod_cast omittedPrimesCardSquaredBound hY

end LambertDigits.Profiles.Adaptive.Window
#print axioms LambertDigits.Profiles.Adaptive.Window.omittedPrimesCardLeFloor
#print axioms LambertDigits.Profiles.Adaptive.Window.omittedPrimesCardSquaredBound
#print axioms LambertDigits.Profiles.Adaptive.Window.remainderScalesEventually
