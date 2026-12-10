import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AFiniteAP
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallGoodClasses

/-!
# The actual preliminary good classes for A

Only the small weighted intensity and the maximum small height are restricted.
The hit-intensity cap is deliberately absent: its later Jensen loss is
`exp(-C)`, and is not paid by a Markov bound.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem good_class_mass_two_conditions {Q : ℕ} (hQ : 0 < Q)
    (V : ℕ → ℝ) (heightGood : ℕ → Prop) [DecidablePred heightGood]
    {Csm mean : ℝ} (hCsm : 0 < Csm)
    (hV : ∀ a ∈ range Q, 0 ≤ V a)
    (hmean : (1 / (Q : ℝ)) * (∑ a ∈ range Q, V a) ≤ mean) :
    1 - mean / Csm - (((range Q).filter (fun a => ¬heightGood a)).card : ℝ) / Q ≤
      (((range Q).filter (fun a => V a ≤ Csm ∧ heightGood a)).card : ℝ) / Q := by
  have hb := residue_bad_mass_le_mean hQ V hV hCsm hmean
  have hpoint (a : ℕ) : (1 : ℝ) ≤
      (if Csm < V a then 1 else 0) + (if ¬heightGood a then 1 else 0) +
        (if V a ≤ Csm ∧ heightGood a then 1 else 0) := by
    by_cases hv : V a ≤ Csm <;> by_cases hh : heightGood a <;> simp [hv, hh, not_lt.mpr]
    all_goals split_ifs <;> norm_num at * <;> linarith
  have hsum := sum_le_sum (fun a (ha : a ∈ range Q) => hpoint a)
  simp only [sum_add_distrib, ← sum_filter, sum_const, card_range, nsmul_eq_mul, mul_one] at hsum
  have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hdiv := div_le_div_of_nonneg_right hsum (show (0 : ℝ) ≤ Q by positivity)
  rw [div_self hQ0] at hdiv
  simp only [add_div, one_div_mul_eq_div] at hb hdiv
  linarith

def aHeightGood (G e : ℕ → ℕ) (c T J heightCap a : ℕ) : Prop :=
  ∀ j ∈ Ioc 0 J, aSmallHeight G e c T a j ≤ heightCap

noncomputable def aPreGoodClasses (G e : ℕ → ℕ)
    (c t r L L₀ Δsm J T z cap Q heightCap : ℕ) (cut Csm : ℝ) : Finset ℕ :=
  (range Q).filter (fun a => aProfileSmallIntensity G e c t r L L₀ Δsm J T z cap cut a ≤ Csm ∧
    aHeightGood G e c T J heightCap a)

theorem aPreGoodClasses_subset (G e : ℕ → ℕ)
    (c t r L L₀ Δsm J T z cap Q heightCap : ℕ) (cut Csm : ℝ) :
    aPreGoodClasses G e c t r L L₀ Δsm J T z cap Q heightCap cut Csm ⊆ range Q := by
  intro a ha
  exact (mem_filter.mp ha).1

theorem mean_aProfileHitIntensity_le (G e : ℕ → ℕ)
    (c t r L L₀ Δ J T z cap Q : ℕ) (cut H : ℝ)
    (hQ : 0 < Q) (ht : 0 < t) (hmodulus : SmallPrimeModulus T e Q)
    (hheight : (1 / (Q : ℝ)) * (∑ a ∈ range Q, (cappedSmallHeight G c T e a : ℝ)) ≤ H) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q,
      aProfileHitIntensity G e c t r L L₀ Δ J T z cap cut a) ≤
        ((t * (L + L₀) : ℕ) : ℝ) / t + 1 + (H + r * Δ) / t :=
  mean_aResidueHitIntensity_le _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun _p hp => (middleWindow_prime hp).one_lt.le) hQ ht
    (cappedSmallExponent_periodic r hmodulus) (cappedSmallHeight_periodic G c hmodulus) hheight

theorem mean_aProfileSmallIntensity_le (G e : ℕ → ℕ)
    (c t r L L₀ Δsm J T z cap Q : ℕ) (cut H : ℝ)
    (hQ : 0 < Q) (hc : 2 ≤ c) (ht : 0 < t) (hmodulus : SmallPrimeModulus T e Q)
    (hheight : (1 / (Q : ℝ)) * (∑ a ∈ range Q, (cappedSmallHeight G c T e a : ℝ)) ≤ H) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q,
      aProfileSmallIntensity G e c t r L L₀ Δsm J T z cap cut a) ≤
        (H + r * Δsm) / t + 2 := by
  exact mean_aResidueSmallIntensity_le _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun _p hp => (middleWindow_prime hp).one_lt.le) hQ (by exact_mod_cast hc) ht
    (cappedSmallExponent_periodic r hmodulus) (cappedSmallHeight_periodic G c hmodulus) hheight

theorem aPreGoodClasses_mass_lower (G e : ℕ → ℕ)
    (c t r L L₀ Δsm J T z cap Q heightCap : ℕ) (cut Csm H : ℝ)
    (hQ : 0 < Q) (hc : 2 ≤ c) (ht : 0 < t) (hCsm : 0 < Csm)
    (hmodulus : SmallPrimeModulus T e Q)
    (hheight : (1 / (Q : ℝ)) * (∑ a ∈ range Q, (cappedSmallHeight G c T e a : ℝ)) ≤ H) :
    1 - ((H + r * Δsm) / t + 2) / Csm -
      (((range Q).filter (fun a => ¬aHeightGood G e c T J heightCap a)).card : ℝ) / Q ≤
      ((aPreGoodClasses G e c t r L L₀ Δsm J T z cap Q heightCap cut Csm).card : ℝ) / Q := by
  classical
  apply good_class_mass_two_conditions hQ _ _ hCsm
  · exact fun a ha => aProfileSmallIntensity_nonneg G e c t r L L₀ Δsm J T z cap cut a (by omega)
  · exact mean_aProfileSmallIntensity_le G e c t r L L₀ Δsm J T z cap Q cut H
      hQ hc ht hmodulus hheight

end LambertDigits.Digits.Foundation.Resonant
