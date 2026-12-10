import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.APAverage
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.Jensen

/-!
# Actual AP averaging followed by finite Jensen

Only the bounded exponential model is compared to a uniform residue average.
The literal exceptional event is averaged with the exact class sizes, so its
global mass is paid once, with no assumed conditional exception estimate.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem dyadic_event_lower_jensen {N Q : ℕ} (hN : 0 < N) (hQ : 0 < Q)
    (G : Finset ℕ) (hG : G ⊆ range Q) (U : ℕ → ℝ)
    (A Bad : ℕ → Prop) [DecidablePred A] [DecidablePred Bad]
    (p moment err : ℝ) (hp : 0 < p) (hmoment0 : 0 ≤ moment) (herr : 0 ≤ err)
    (hU : ∀ a ∈ range Q, 0 ≤ U a)
    (hmass : p ≤ (G.card : ℝ) / Q)
    (hmoment : (1 / (Q : ℝ)) * (∑ a ∈ range Q, U a) ≤ moment)
    (hclass : ∀ a ∈ G, Real.exp (-U a) - err -
      apMean N Q a (fun n => if Bad n then 1 else 0) ≤
        apMean N Q a (fun n => if A n then 1 else 0)) :
    p * Real.exp (-moment / p) - err - (Q : ℝ) / N -
      dyadicMean N (fun n => if Bad n then 1 else 0) ≤
        dyadicMean N (fun n => if A n then 1 else 0) := by
  let w : ℕ → ℝ := fun a => ((apClass N Q a).card : ℝ) / N
  let V : ℕ → ℝ := fun a => if a ∈ G then Real.exp (-U a) else 0
  have hpoint (a : ℕ) : V a - err -
      apMean N Q a (fun n => if Bad n then 1 else 0) ≤
        apMean N Q a (fun n => if A n then 1 else 0) := by
    by_cases ha : a ∈ G
    · simpa only [V, if_pos ha] using hclass a ha
    · have hb : 0 ≤ apMean N Q a (fun n => if Bad n then (1 : ℝ) else 0) :=
        apMean_nonneg (fun n hn => by split_ifs <;> norm_num)
      have ha0 : 0 ≤ apMean N Q a (fun n => if A n then (1 : ℝ) else 0) :=
        apMean_nonneg (fun n hn => by split_ifs <;> norm_num)
      simp only [V, if_neg ha]
      linarith
  have hweights : (∑ a ∈ range Q, w a) = 1 := by
    have hs := sum_apClasses (N := N) hQ (fun _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc, two_mul, Nat.add_sub_cancel_left] at hs
    unfold w
    rw [← sum_div, hs, div_self (by exact_mod_cast hN.ne')]
  have hsum := sum_le_sum (fun a (ha : a ∈ range Q) =>
    mul_le_mul_of_nonneg_left (hpoint a) (show 0 ≤ w a by unfold w; positivity))
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hweights, one_mul] at hsum
  have ha := dyadicMean_eq_weighted_classes (N := N) hQ (fun n => if A n then (1 : ℝ) else 0)
  have hb := dyadicMean_eq_weighted_classes (N := N) hQ (fun n => if Bad n then (1 : ℝ) else 0)
  change _ = ∑ a ∈ range Q, w a * _ at ha hb
  rw [← ha, ← hb] at hsum
  have hV : ∀ a ∈ range Q, |V a| ≤ 1 := by
    intro a ha
    by_cases hg : a ∈ G
    · dsimp only [V]
      rw [if_pos hg, abs_of_pos (Real.exp_pos _)]
      exact (Real.exp_le_one_iff).mpr (by linarith [hU a ha])
    · simp only [V, if_neg hg, abs_zero, zero_le_one]
  have hclose := weighted_ap_classes_close_uniform hN hQ V (A := 1) (by norm_num) hV
  simp only [mul_one] at hclose
  have hlower := (abs_le.mp hclose).1
  have hfilter : (range Q).filter (fun a => a ∈ G) = G := by
    ext a
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hG h, h⟩⟩
  have hVsum : (∑ a ∈ range Q, V a) = ∑ a ∈ G, Real.exp (-U a) := by
    unfold V
    rw [← sum_filter, hfilter]
  have hGmoment : (∑ a ∈ G, (1 / (Q : ℝ)) * U a) ≤ moment := by
    rw [← mul_sum]
    apply le_trans _ hmoment
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hG (fun a ha hnot => hU a ha)) (by positivity)
  have hGmass : p ≤ ∑ _a ∈ G, (1 / (Q : ℝ)) := by
    simpa only [sum_const, nsmul_eq_mul, mul_one_div] using hmass
  have hj := finite_jensen_lower G (fun _ => 1 / (Q : ℝ)) U p moment
    (fun a ha => by positivity) hp hmoment0 hGmass hGmoment
  rw [← mul_sum, ← hVsum] at hj
  change -((Q : ℝ) / N) ≤ (∑ a ∈ range Q, w a * V a) -
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, V a) at hlower
  linarith

/-- A hit-intensity cap costs only its exponential tail.  The preliminary good
classes are retained for Jensen, so no Markov loss `moment / cap` is incurred. -/
theorem dyadic_event_lower_jensen_capped {N Q : ℕ} (hN : 0 < N) (hQ : 0 < Q)
    (G : Finset ℕ) (hG : G ⊆ range Q) (U : ℕ → ℝ)
    (A Bad : ℕ → Prop) [DecidablePred A] [DecidablePred Bad]
    (p moment err cap : ℝ) (hp : 0 < p) (hmoment0 : 0 ≤ moment) (herr : 0 ≤ err)
    (hU : ∀ a ∈ range Q, 0 ≤ U a)
    (hmass : p ≤ (G.card : ℝ) / Q)
    (hmoment : (1 / (Q : ℝ)) * (∑ a ∈ range Q, U a) ≤ moment)
    (hclass : ∀ a ∈ G, U a ≤ cap → Real.exp (-U a) - err -
      apMean N Q a (fun n => if Bad n then 1 else 0) ≤
        apMean N Q a (fun n => if A n then 1 else 0)) :
    p * Real.exp (-moment / p) - Real.exp (-cap) - err - (Q : ℝ) / N -
      dyadicMean N (fun n => if Bad n then 1 else 0) ≤
        dyadicMean N (fun n => if A n then 1 else 0) := by
  have hclass' : ∀ a ∈ G, Real.exp (-U a) - (err + Real.exp (-cap)) -
      apMean N Q a (fun n => if Bad n then 1 else 0) ≤
        apMean N Q a (fun n => if A n then 1 else 0) := by
    intro a ha
    by_cases hcap : U a ≤ cap
    · have he := Real.exp_pos (-cap)
      linarith [hclass a ha hcap]
    · have he : Real.exp (-U a) ≤ Real.exp (-cap) :=
        Real.exp_le_exp.mpr (by linarith)
      have hb : 0 ≤ apMean N Q a (fun n => if Bad n then (1 : ℝ) else 0) :=
        apMean_nonneg (fun n hn => by split_ifs <;> norm_num)
      have ha0 : 0 ≤ apMean N Q a (fun n => if A n then (1 : ℝ) else 0) :=
        apMean_nonneg (fun n hn => by split_ifs <;> norm_num)
      linarith
  have h := dyadic_event_lower_jensen hN hQ G hG U A Bad p moment
    (err + Real.exp (-cap)) hp hmoment0 (by positivity) hU hmass hmoment hclass'
  linarith

end LambertDigits.Digits.Foundation.Resonant
