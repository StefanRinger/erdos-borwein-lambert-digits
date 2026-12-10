import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AActualEvents
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AArithmeticExceptions
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.RegularityCounting
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ProfileFarTail

/-!
# Bounding the literal global A exceptional event

The hit/core overflows are counted after `m=n+j` reversal.  Bad small terms
are paid by their weighted sum, not by a union over all shifts.  Regularity
is counted globally and the far tail is the untouched actual series tail.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

noncomputable def aRegularityError (N J T : ℕ) (e : ℕ → ℕ) : ℝ :=
  3 * (J : ℝ) * ((∑ p ∈ middleWindow T (3 * N), 1 / (p : ℝ) ^ 2) +
    ∑ p ∈ smallPrimeWindow T, 1 / ((p ^ e p : ℕ) : ℝ))

noncomputable def aArithmeticExceptionError (c t r L L₀ Δ Δsm T z N : ℕ)
    (cut η H : ℝ) : ℝ :=
  3 * (((t * (L + L₀) : ℕ) : ℝ) / t + 1) * (1 + H) * primeFactorialTail z (3 * N) Δ +
  3 * (((t * (L + L₀) + r * Δ : ℕ) : ℝ) / t + 1) * (1 + H) *
    Real.exp (primeRankinExponent T z η cut) +
  12 / (c : ℝ) ^ (t * L₀) *
    (primeFactorialTail z (3 * N) Δsm + Real.exp (primeRankinExponent T z η cut))

noncomputable def aFarBadMass (G : ℕ → ℕ) (c t L N J : ℕ) : ℝ :=
  dyadicMean N (fun n => if 1 / (4 * ((c ^ t : ℕ) : ℝ) ^ L) ≤
    aSeriesFarTail (profileProduct G) (c ^ t) n J then 1 else 0)

theorem a_global_bad_union (G e : ℕ → ℕ) (c t r L L₀ Δ Δsm J T z N : ℕ)
    (cut : ℝ) :
    dyadicMean N (fun n => if aGlobalBadEvent G e c t r L L₀ Δ Δsm J T z cut n then 1 else 0) ≤
      dyadicMean N (fun n => if ¬bRegular T e (Ioc 0 J) n then 1 else 0) +
      dyadicMean N (fun n => if ∃ j ∈ Ioc 0 J, Δ < (farFactors (n + j) z).card ∧
        trueHit (t * j) (smallExponent r (n + j) T) r (middleFactors (n + j) T z).card
          (farFactors (n + j) z).card (t * (L + L₀)) (smallHeight G c (n + j) T) then 1 else 0) +
      dyadicMean N (fun n => if ∃ j ∈ Ioc 0 J,
        cut < (primeProduct (middleFactors (n + j) T z) : ℝ) ∧
        bufferedHit (t * j) (smallExponent r (n + j) T) r (middleFactors (n + j) T z).card
          (t * (L + L₀)) (smallHeight G c (n + j) T) Δ then 1 else 0) +
      dyadicMean N (fun n => if 1 / (4 * ((c ^ t : ℕ) : ℝ) ^ L) ≤
        actualSmallBadSum G c t r (t * (L + L₀)) Δsm J T z cut n then 1 else 0) +
      aFarBadMass G c t L N J := by
  unfold dyadicMean aFarBadMass
  simp only [dyadicMean, ← add_div, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply sum_le_sum
  intro n hn
  by_cases hb : aGlobalBadEvent G e c t r L L₀ Δ Δsm J T z cut n
  · rcases hb with hreg | hh | hk | hsm | hfar
    · simp only [if_pos hreg]
      split_ifs <;> norm_num
    · obtain ⟨j, hj, hu, hhit, hF⟩ := hh
      have hex : ∃ j ∈ Ioc 0 J, Δ < (farFactors (n + j) z).card ∧
          trueHit (t * j) (smallExponent r (n + j) T) r (middleFactors (n + j) T z).card
            (farFactors (n + j) z).card (t * (L + L₀)) (smallHeight G c (n + j) T) :=
        ⟨j, hj, hF, hhit⟩
      have hb' : aGlobalBadEvent G e c t r L L₀ Δ Δsm J T z cut n :=
        Or.inr (Or.inl ⟨j, hj, hu, hhit, hF⟩)
      rw [if_pos hb', if_pos hex]
      split_ifs <;> norm_num
    · obtain ⟨j, hj, hu, hhit, hD⟩ := hk
      have hex : ∃ j ∈ Ioc 0 J, cut < (primeProduct (middleFactors (n + j) T z) : ℝ) ∧
          bufferedHit (t * j) (smallExponent r (n + j) T) r (middleFactors (n + j) T z).card
            (t * (L + L₀)) (smallHeight G c (n + j) T) Δ :=
        ⟨j, hj, hD, hhit⟩
      have hb' : aGlobalBadEvent G e c t r L L₀ Δ Δsm J T z cut n :=
        Or.inr (Or.inr (Or.inl ⟨j, hj, hu, hhit, hD⟩))
      rw [if_pos hb', if_pos hex]
      split_ifs <;> norm_num
    · have hb' : aGlobalBadEvent G e c t r L L₀ Δ Δsm J T z cut n :=
        Or.inr (Or.inr (Or.inr (Or.inl hsm)))
      change 1 / (4 * ((c ^ t : ℕ) : ℝ) ^ L) ≤
        actualSmallBadSum G c t r (t * (L + L₀)) Δsm J T z cut n at hsm
      rw [if_pos hb', if_pos hsm]
      split_ifs <;> norm_num
    · have hb' : aGlobalBadEvent G e c t r L L₀ Δ Δsm J T z cut n :=
        Or.inr (Or.inr (Or.inr (Or.inr hfar)))
      rw [if_pos hb', if_pos hfar]
      split_ifs <;> norm_num
  · rw [if_neg hb]
    split_ifs <;> norm_num

theorem aGlobalBad_mass_le {ι : Type*} (I : Finset ι)
    (d : ι → ℕ) (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i) (hd : ∀ i ∈ I, 0 < d i)
    (G e : ℕ → ℕ) (c t r L L₀ Δ Δsm T z : ℕ) {N J : ℕ}
    (hN : 0 < N) (hJ : J ≤ N) (hc : 2 ≤ c) (ht : 0 < t) (hTz : T ≤ z)
    (hcop : ∀ p, Nat.Prime p → T < p → ∀ i ∈ I, Nat.Coprime p (d i))
    (hh : ∀ m ∈ Ioc 0 (3 * N), (smallHeight G c m T : ℝ) ≤ divisorWeight I d w m)
    {η cut H : ℝ} (hη : 0 ≤ η) (hcut : 0 < cut) (hH : divisorWeightMass I d w ≤ H) :
    dyadicMean N (fun n => if aGlobalBadEvent G e c t r L L₀ Δ Δsm J T z cut n then 1 else 0) ≤
      aRegularityError N J T e + aArithmeticExceptionError c t r L L₀ Δ Δsm T z N cut η H +
        aFarBadMass G c t L N J := by
  have hreg := regularity_exception_fraction_le hN T (Ioc 0 J) e
    (fun j hj => (mem_Ioc.mp hj).2.trans hJ)
  simp only [Nat.card_Ioc, Nat.sub_zero] at hreg
  have hhit := actual_hit_overflow_fraction_le I d w hw hd G c t r (t * (L + L₀)) T z Δ
    hN hJ ht (fun p hp i hi => hcop p (middleWindow_prime hp)
      (hTz.trans_lt (mem_Ioc.mp (mem_filter.mp hp).1).1) i hi) hh
  have hcore := actual_core_overflow_fraction_le I d w hw hd G c t r (t * (L + L₀)) T z Δ
    hN hJ ht (fun p hp i hi => hcop p (middleWindow_prime hp)
      (mem_Ioc.mp (mem_filter.mp hp).1).1 i hi) hh hη hcut
  have hsm := actual_small_bad_mass_le G c t r L L₀ Δsm T z hN hJ hc ht hη hcut
  have hhit' := hhit.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show 1 + divisorWeightMass I d w ≤ 1 + H by linarith) (by positivity))
      (primeFactorialTail_nonneg z (3 * N) Δ))
  have hcore' := hcore.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show 1 + divisorWeightMass I d w ≤ 1 + H by linarith) (by positivity))
      (Real.exp_pos _).le)
  have hu := a_global_bad_union G e c t r L L₀ Δ Δsm J T z N cut
  unfold aRegularityError aArithmeticExceptionError
  linarith

end LambertDigits.Digits.Foundation.Resonant
