import LambertDigits.Rates.Definitions
import LambertDigits.Rates.UniformSamples
import LambertDigits.Normality.Divergence.Class

/-! # Exact rounding of the arithmetic scale and its position cost

The active reciprocal mass is unchanged by replacing a real scale by its
natural floor. The dyadic position sets differ in at most one right endpoint.
This gives a direct and sharper bridge than a near-scale estimate.
-/

noncomputable section
open scoped BigOperators Classical
open Finset Real Filter LambertDigits.Averages LambertDigits.Foundations.Entropy

namespace LambertDigits.Rates

/-- Dyadic samples are exactly the uniform samples on their literal support. -/
theorem dyadic_law_eq_uniformOn {α : Type*} [DecidableEq α]
    (X : ℕ → α) {Y : ℝ} (hY : 1 ≤ Y) (v : α) :
    (dyadicSample Y hY).law X v =
      (Sample.uniformOn (dyadicSet Y) (dyadicSet_nonempty hY)).law X v := by
  simp [Sample.law, dyadicSample, Sample.ofWeights, Sample.uniformOn]

/-- Real rounding changes every observed event by at most one inverse floor. -/
theorem dyadic_law_natFloor_abs_le {α : Type*} [DecidableEq α]
    (X : ℕ → α) {Y : ℝ} (hY : 1 ≤ Y) (v : α) :
    |(dyadicSample Y hY).law X v -
      (dyadicSample (⌊Y⌋₊ : ℝ) (by exact_mod_cast (Nat.one_le_floor_iff Y).mpr hY)).law X v| ≤
        1 / (⌊Y⌋₊ : ℝ) := by
  let n := ⌊Y⌋₊
  have hn : 1 ≤ n := (Nat.one_le_floor_iff Y).mpr hY
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hfloor : dyadicSet (n : ℝ) = Ioc n (2 * n) := by
    rw [dyadicSet, Nat.floor_natCast,
      show (2 : ℝ) * n = ((2 * n : ℕ) : ℝ) by push_cast; ring,
      Nat.floor_natCast]
  have htwo : 2 * n ≤ ⌊2 * Y⌋₊ := by
    apply Nat.le_floor
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith : 0 ≤ Y)) (by norm_num)
  have htwoUpper : ⌊2 * Y⌋₊ ≤ 2 * n + 1 := by
    have hreal : (⌊2 * Y⌋₊ : ℝ) < (2 * n + 2 : ℕ) := by
      have hlow := Nat.floor_le (by linarith : 0 ≤ 2 * Y)
      have hhigh := Nat.lt_floor_add_one Y
      push_cast
      dsimp [n]
      linarith
    have hnat : ⌊2 * Y⌋₊ < 2 * n + 2 := by exact_mod_cast hreal
    omega
  have hsub : dyadicSet (n : ℝ) ⊆ dyadicSet Y := by
    rw [hfloor]
    intro i hi
    simp only [dyadicSet, mem_Ioc] at *
    exact ⟨hi.1, hi.2.trans htwo⟩
  have hsmall : (dyadicSet Y \ dyadicSet (n : ℝ)).card ≤ 1 := by
    have hss : dyadicSet Y \ dyadicSet (n : ℝ) ⊆ {2 * n + 1} := by
      rw [hfloor]
      intro i hi
      simp only [Finset.mem_sdiff, dyadicSet, mem_Ioc, mem_singleton] at hi ⊢
      dsimp [n] at *
      omega
    exact (card_le_card hss).trans_eq (card_singleton _)
  have hcard : (dyadicSet (n : ℝ)).card = n := by rw [hfloor, Nat.card_Ioc]; omega
  have hbound := uniformSample_law_abs_sub_le
    (dyadicSet Y) (dyadicSet (n : ℝ)) (dyadicSet_nonempty hY) (dyadicSet_nonempty hn1)
    X v (E := 1) (L := n) hn0
    (by exact_mod_cast (hcard ▸ card_le_card hsub)) (by rw [hcard])
    (by exact_mod_cast hsmall) (by rw [sdiff_eq_empty_iff_subset.mpr hsub]; simp)
  rwa [dyadic_law_eq_uniformOn X hY, dyadic_law_eq_uniformOn X hn1]

/-- The corresponding bound for the actual word frequency, with no bound
on the word length. -/
theorem wordFrequency_natFloor_abs_le (a : ℕ → ℕ) (r : ℕ)
    {Y : ℝ} (hY : 1 ≤ Y) (w : Fin r → ℕ) :
    |wordFrequency a r Y w - wordFrequency a r (⌊Y⌋₊ : ℝ) w| ≤
      1 / (⌊Y⌋₊ : ℝ) := by
  rw [wordFrequency_eq_sample a r hY,
    wordFrequency_eq_sample a r (by exact_mod_cast (Nat.one_le_floor_iff Y).mpr hY)]
  exact dyadic_law_natFloor_abs_le (name a r) hY w

/-- The exact active mass is unchanged under natural flooring. -/
theorem activeMass_natFloor (P : Set ℕ) (Y : ℝ) :
    LambertDigits.Normality.Divergence.activeMass P (⌊Y⌋₊ : ℝ) = LambertDigits.Normality.Divergence.activeMass P Y := by
  simp [LambertDigits.Normality.Divergence.activeMass, LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum]

/-- A natural-scale word rate transfers to all real scales with the explicit
single-endpoint cost. No regularity of the active set or rate function is used. -/
theorem real_word_bound_of_nat (a : ℕ → ℕ) {B : ℕ} (P : Set ℕ) (F : ℝ → ℝ)
    (hnat : ∀ᶠ n : ℕ in atTop, ∀ r, 0 < r → ∀ w : Fin r → ℕ,
      (∀ j, w j < B) → |wordFrequency a r n w - 1 / (B : ℝ) ^ r| ≤
        F (LambertDigits.Normality.Divergence.activeMass P n)) :
    ∀ᶠ Y : ℝ in atTop, ∀ r, 0 < r → ∀ w : Fin r → ℕ,
      (∀ j, w j < B) → |wordFrequency a r Y w - 1 / (B : ℝ) ^ r| ≤
        F (LambertDigits.Normality.Divergence.activeMass P Y) + 1 / (⌊Y⌋₊ : ℝ) := by
  filter_upwards [tendsto_nat_floor_atTop.eventually hnat, eventually_ge_atTop (1 : ℝ)]
    with Y hY hY1
  intro r hr w hw
  have h := hY r hr w hw
  rw [activeMass_natFloor] at h
  have ht := (abs_sub_le (wordFrequency a r Y w) (wordFrequency a r (⌊Y⌋₊ : ℝ) w)
    (1 / (B : ℝ) ^ r)).trans (add_le_add (wordFrequency_natFloor_abs_le a r hY1 w) h)
  simpa only [add_comm] using ht

#print axioms dyadic_law_natFloor_abs_le
#print axioms activeMass_natFloor
#print axioms real_word_bound_of_nat

end LambertDigits.Rates
