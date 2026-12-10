import LambertDigits.Rates.RealPositions
import LambertDigits.Rates.RateMonotone

/-! # Absorbing the exact real-scale rounding cost in the printed rate -/
noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Rates

/-- A crude bound sufficient for the single-endpoint rounding error. -/
theorem activeMass_nat_le (P : Set ℕ) (n : ℕ) :
    LambertDigits.Normality.Divergence.activeMass P n ≤ (n : ℝ) + 2 := by
  let S := n.primesLE.filter (fun p => p ∈ P)
  have hs : S ⊆ Icc 1 n := by
    intro p hp
    have hp' := (mem_filter.mp hp).1
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp').one_le,
      Nat.le_of_mem_primesLE hp'⟩
  have hc : S.card ≤ n := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hs
  have hsum : ∑ p ∈ S, (p : ℝ)⁻¹ ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _p ∈ S, (1 : ℝ) := by
        apply sum_le_sum
        intro p hp
        have hp1 : (1 : ℝ) ≤ p := by
          exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).one_le
        exact inv_le_one_of_one_le₀ hp1
      _ = S.card := by simp
      _ ≤ _ := by exact_mod_cast hc
  change 2 + LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P n ≤ _
  simpa only [LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum, Nat.floor_natCast, S] using
    (show 2 + ∑ p ∈ S, (p : ℝ)⁻¹ ≤ (n : ℝ) + 2 by linarith)

/-- The corrected rate dominates an inverse logarithmic mass. -/
theorem inv_le_wordRate {ν : ℝ} (hν : Real.exp 1 ≤ ν) :
    1 / ν ≤ wordRate ν := by
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hν1 := he.trans hν
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hl : 1 ≤ log ν := by
    simpa only [log_exp] using log_le_log (exp_pos (1 : ℝ)) hν
  have hβ : wordExponent ≤ 1 := by
    unfold wordExponent
    rw [budgetExponent_eq_one_sub]
    linarith [dilationExponent_pos]
  have hp : ν ^ (-1 : ℝ) ≤ ν ^ (-wordExponent) :=
    rpow_le_rpow_of_exponent_le hν1 (by linarith)
  have hlog : (1 : ℝ) ≤ (log ν) ^ (1 / 3 : ℝ) :=
    Real.one_le_rpow hl (by norm_num)
  calc
    1 / ν = ν ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    _ ≤ ν ^ (-wordExponent) := hp
    _ ≤ wordRate ν := by
      exact le_mul_of_one_le_right (rpow_nonneg hν0.le _) hlog

/-- The literal one-endpoint error is at most twice the corrected rate. -/
theorem floor_rounding_le_wordRate {P : Set ℕ}
    (hP : LambertDigits.Normality.Divergence.ActivePrimeDivergence P) :
    ∀ᶠ Y : ℝ in atTop, 1 / (⌊Y⌋₊ : ℝ) ≤
      2 * wordRate (log (LambertDigits.Normality.Divergence.activeMass P Y)) := by
  have ht := tendsto_log_atTop.comp (LambertDigits.Normality.Divergence.activeMass_tendsto_atTop hP)
  filter_upwards [ht.eventually_ge_atTop (exp 1), eventually_ge_atTop (1 : ℝ)]
    with Y hν hY
  have hn : 1 ≤ ⌊Y⌋₊ := (Nat.one_le_floor_iff Y).mpr hY
  have hnR : (1 : ℝ) ≤ ⌊Y⌋₊ := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < ⌊Y⌋₊ := by linarith
  have hm := activeMass_nat_le P ⌊Y⌋₊
  rw [activeMass_natFloor] at hm
  have hm0 : 0 < LambertDigits.Normality.Divergence.activeMass P Y := by
    linarith [LambertDigits.Normality.Divergence.activeMass_ge_two P Y]
  have hlog := log_le_sub_one_of_pos hm0
  have hν0 : 0 < log (LambertDigits.Normality.Divergence.activeMass P Y) :=
    log_pos (by linarith [LambertDigits.Normality.Divergence.activeMass_ge_two P Y])
  have hcomp : 1 / (⌊Y⌋₊ : ℝ) ≤ 2 / log (LambertDigits.Normality.Divergence.activeMass P Y) := by
    apply (div_le_div_iff₀ hn0 hν0).2
    linarith
  exact hcomp.trans (by simpa only [mul_one_div, Function.comp_apply] using
    mul_le_mul_of_nonneg_left (inv_le_wordRate hν) (by norm_num : (0 : ℝ) ≤ 2))

/-- A natural-scale theorem gives the same corrected rate at every real
scale, with a fixed increase of the coefficient by two. -/
theorem real_word_rate_of_nat_word_rate (a : ℕ → ℕ) {B : ℕ}
    {P : Set ℕ} (hP : LambertDigits.Normality.Divergence.ActivePrimeDivergence P) (C : ℝ)
    (hnat : ∀ᶠ n : ℕ in atTop, ∀ r, 0 < r → ∀ w : Fin r → ℕ,
      (∀ j, w j < B) → |wordFrequency a r n w - 1 / (B : ℝ) ^ r| ≤
        C * wordRate (log (LambertDigits.Normality.Divergence.activeMass P n))) :
    ∀ᶠ Y : ℝ in atTop, ∀ r, 0 < r → ∀ w : Fin r → ℕ,
      (∀ j, w j < B) → |wordFrequency a r Y w - 1 / (B : ℝ) ^ r| ≤
        (C + 2) * wordRate (log (LambertDigits.Normality.Divergence.activeMass P Y)) := by
  filter_upwards [real_word_bound_of_nat a P (fun z => C * wordRate (log z)) hnat,
    floor_rounding_le_wordRate hP] with Y hlocal hround
  intro r hr w hw
  have h := hlocal r hr w hw
  nlinarith

#print axioms floor_rounding_le_wordRate
#print axioms real_word_rate_of_nat_word_rate
end LambertDigits.Rates
