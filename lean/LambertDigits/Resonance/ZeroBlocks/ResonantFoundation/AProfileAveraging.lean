import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AWindowSums
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallProfileMean
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.Patterns

/-!
# Actual residue averages of the A hit and small-tail intensities

The families may depend arbitrarily on the residue and the read site.
Only literal membership in the buffered hit window, or domination by the
literal positive-branch small-tail weight, is assumed.  The final intensity
bounds are derived by finite periodic Fubini and the exponent-grid counts.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem sum_periodic_shift_kernel (Q : ℕ) (J : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (hperiod : ∀ j ∈ J, ∀ a, f j (a + Q) = f j a) :
    (∑ a ∈ range Q, ∑ j ∈ J, f j (a + j)) =
      ∑ a ∈ range Q, ∑ j ∈ J, f j a := by
  rw [sum_comm, sum_comm (s := range Q)]
  apply sum_congr rfl
  intro j hj
  exact sum_periodic_block Q (f j) (hperiod j hj) j

noncomputable def aHitKernel (P : Finset ℕ) (t r width Δ : ℕ)
    (E h : ℕ → ℕ) (j a : ℕ) : ℝ :=
  ∑ d ∈ P.powerset with bufferedHit (t * j) (E a) r d.card width (h a) Δ,
    coreWeight P d

theorem aHitKernel_periodic (P : Finset ℕ) (t r width Δ Q : ℕ)
    (E h : ℕ → ℕ) (hE : ∀ a, E (a + Q) = E a) (hh : ∀ a, h (a + Q) = h a)
    (j a : ℕ) :
    aHitKernel P t r width Δ E h j (a + Q) = aHitKernel P t r width Δ E h j a := by
  unfold aHitKernel
  rw [hE, hh]

theorem sum_aHitKernel_le (P J : Finset ℕ) (t r width Δ : ℕ)
    (E h : ℕ → ℕ) (hP : ∀ p ∈ P, 1 ≤ p) (ht : 0 < t) (a : ℕ) :
    (∑ j ∈ J, aHitKernel P t r width Δ E h j a) ≤
      ((width + h a + r * Δ : ℕ) : ℝ) / t + 1 := by
  unfold aHitKernel
  simp only [sum_filter]
  rw [sum_comm]
  have hinner (d : Finset ℕ) :
      (∑ j ∈ J, if bufferedHit (t * j) (E a) r d.card width (h a) Δ
        then coreWeight P d else 0) =
      (((J.filter (fun j => bufferedHit (t * j) (E a) r d.card width (h a) Δ)).card : ℕ) : ℝ) *
        coreWeight P d := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  simp_rw [hinner]
  calc
    _ ≤ ∑ d ∈ P.powerset,
        (((width + h a + r * Δ : ℕ) : ℝ) / t + 1) * coreWeight P d := by
      apply sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_right
        (bufferedHit_grid_card_le J t (E a) r d.card width (h a) Δ ht)
        (coreWeight_nonneg hP)
    _ = (((width + h a + r * Δ : ℕ) : ℝ) / t + 1) *
        (∑ d ∈ P.powerset, coreWeight P d) := by rw [mul_sum]
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (sum_coreWeight_le_one P hP)
        (show 0 ≤ ((width + h a + r * Δ : ℕ) : ℝ) / t + 1 by positivity)

theorem family_hit_intensity_le_kernel (P : Finset ℕ) (F : Finset (Finset ℕ))
    (t r width Δ : ℕ) (E h : ℕ → ℕ) (j a : ℕ)
    (hP : ∀ p ∈ P, 1 ≤ p)
    (hF : ∀ d ∈ F, d ⊆ P ∧ bufferedHit (t * j) (E a) r d.card width (h a) Δ) :
    (∑ d ∈ F, coreWeight P d) ≤ aHitKernel P t r width Δ E h j a := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    exact mem_filter.mpr ⟨mem_powerset.mpr (hF d hd).1, (hF d hd).2⟩
  · intro d hd hnot
    exact coreWeight_nonneg hP

theorem mean_family_hit_intensity_le (P J : Finset ℕ) (Q t r width Δ : ℕ)
    (E h : ℕ → ℕ) (F : ℕ → ℕ → Finset (Finset ℕ))
    (hP : ∀ p ∈ P, 1 ≤ p) (hQ : 0 < Q) (ht : 0 < t)
    (hE : ∀ a, E (a + Q) = E a) (hh : ∀ a, h (a + Q) = h a)
    (hF : ∀ a ∈ range Q, ∀ j ∈ J, ∀ d ∈ F a j,
      d ⊆ P ∧ bufferedHit (t * j) (E (a + j)) r d.card width (h (a + j)) Δ) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, ∑ j ∈ J, ∑ d ∈ F a j, coreWeight P d) ≤
      (width : ℝ) / t + 1 +
        ((1 / (Q : ℝ)) * (∑ a ∈ range Q, (h a : ℝ)) + r * Δ) / t := by
  have hmajor : (∑ a ∈ range Q, ∑ j ∈ J, ∑ d ∈ F a j, coreWeight P d) ≤
      ∑ a ∈ range Q, ∑ j ∈ J, aHitKernel P t r width Δ E h j (a + j) := by
    exact sum_le_sum fun a ha => sum_le_sum fun j hj =>
      family_hit_intensity_le_kernel P (F a j) t r width Δ E h j (a + j) hP
        (hF a ha j hj)
  rw [sum_periodic_shift_kernel Q J (aHitKernel P t r width Δ E h)
    (fun j hj a => aHitKernel_periodic P t r width Δ Q E h hE hh j a)] at hmajor
  have hsum := hmajor.trans (sum_le_sum fun a ha => sum_aHitKernel_le P J t r width Δ E h hP ht a)
  have hb := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / (Q : ℝ) by positivity)
  have heq : (1 / (Q : ℝ)) *
      (∑ a ∈ range Q, (((width + h a + r * Δ : ℕ) : ℝ) / t + 1)) =
      (width : ℝ) / t + 1 +
        ((1 / (Q : ℝ)) * (∑ a ∈ range Q, (h a : ℝ)) + r * Δ) / t := by
    simp only [Nat.cast_add, Nat.cast_mul, add_div, sum_add_distrib,
      ← sum_div, sum_const, card_range, nsmul_eq_mul, mul_one]
    have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
    have htr : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp
    ring
  exact hb.trans_eq heq

noncomputable def aSmallKernel (P : Finset ℕ) (c : ℝ) (t r width Δ : ℕ)
    (E h : ℕ → ℕ) (j a : ℕ) : ℝ :=
  ∑ d ∈ P.powerset, aSmallTailWeight c t (E a) r d.card width (h a) Δ j * coreWeight P d

theorem aSmallKernel_periodic (P : Finset ℕ) (c : ℝ) (t r width Δ Q : ℕ)
    (E h : ℕ → ℕ) (hE : ∀ a, E (a + Q) = E a) (hh : ∀ a, h (a + Q) = h a)
    (j a : ℕ) :
    aSmallKernel P c t r width Δ E h j (a + Q) = aSmallKernel P c t r width Δ E h j a := by
  unfold aSmallKernel
  rw [hE, hh]

theorem sum_aSmallKernel_le (P J : Finset ℕ) (c : ℝ) (t r width Δ : ℕ)
    (E h : ℕ → ℕ) (hP : ∀ p ∈ P, 1 ≤ p) (hc : 2 ≤ c) (ht : 0 < t) (a : ℕ) :
    (∑ j ∈ J, aSmallKernel P c t r width Δ E h j a) ≤
      ((h a + r * Δ : ℕ) : ℝ) / t + 2 := by
  unfold aSmallKernel
  rw [sum_comm]
  simp_rw [← sum_mul]
  calc
    _ ≤ ∑ d ∈ P.powerset, (((h a + r * Δ : ℕ) : ℝ) / t + 2) * coreWeight P d := by
      exact sum_le_sum fun d hd => mul_le_mul_of_nonneg_right
        (aSmallTailWeight_sum_le J t (E a) r d.card width (h a) Δ hc ht)
        (coreWeight_nonneg hP)
    _ = (((h a + r * Δ : ℕ) : ℝ) / t + 2) * (∑ d ∈ P.powerset, coreWeight P d) := by
      rw [mul_sum]
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (sum_coreWeight_le_one P hP)
        (show 0 ≤ ((h a + r * Δ : ℕ) : ℝ) / t + 2 by positivity)

theorem family_small_intensity_le_kernel (P : Finset ℕ) (F : Finset (Finset ℕ))
    (β : Finset ℕ → ℝ) (c : ℝ) (t r width Δ : ℕ) (E h : ℕ → ℕ) (j a : ℕ)
    (hP : ∀ p ∈ P, 1 ≤ p) (hc : 1 ≤ c)
    (hF : ∀ d ∈ F, d ⊆ P)
    (hβ : ∀ d ∈ F, β d ≤ aSmallTailWeight c t (E a) r d.card width (h a) Δ j) :
    (∑ d ∈ F, β d * coreWeight P d) ≤ aSmallKernel P c t r width Δ E h j a := by
  calc
    _ ≤ ∑ d ∈ F, aSmallTailWeight c t (E a) r d.card width (h a) Δ j * coreWeight P d :=
      sum_le_sum fun d hd => mul_le_mul_of_nonneg_right (hβ d hd) (coreWeight_nonneg hP)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun d hd => mem_powerset.mpr (hF d hd)) (by
      intro d hd hnot
      exact mul_nonneg (aSmallTailWeight_bounds hc t (E a) r d.card width (h a) Δ j).1
        (coreWeight_nonneg hP))

theorem mean_family_small_intensity_le (P J : Finset ℕ) (Q t r width Δ : ℕ)
    (c : ℝ) (E h : ℕ → ℕ) (F : ℕ → ℕ → Finset (Finset ℕ))
    (β : ℕ → ℕ → Finset ℕ → ℝ)
    (hP : ∀ p ∈ P, 1 ≤ p) (hQ : 0 < Q) (hc : 2 ≤ c) (ht : 0 < t)
    (hE : ∀ a, E (a + Q) = E a) (hh : ∀ a, h (a + Q) = h a)
    (hF : ∀ a ∈ range Q, ∀ j ∈ J, ∀ d ∈ F a j, d ⊆ P)
    (hβ : ∀ a ∈ range Q, ∀ j ∈ J, ∀ d ∈ F a j,
      β a j d ≤ aSmallTailWeight c t (E (a + j)) r d.card width (h (a + j)) Δ j) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, ∑ j ∈ J, ∑ d ∈ F a j, β a j d * coreWeight P d) ≤
      ((1 / (Q : ℝ)) * (∑ a ∈ range Q, (h a : ℝ)) + r * Δ) / t + 2 := by
  have hmajor : (∑ a ∈ range Q, ∑ j ∈ J, ∑ d ∈ F a j, β a j d * coreWeight P d) ≤
      ∑ a ∈ range Q, ∑ j ∈ J, aSmallKernel P c t r width Δ E h j (a + j) := by
    exact sum_le_sum fun a ha => sum_le_sum fun j hj =>
      family_small_intensity_le_kernel P (F a j) (β a j) c t r width Δ E h j (a + j)
        hP (by linarith) (hF a ha j hj) (hβ a ha j hj)
  rw [sum_periodic_shift_kernel Q J (aSmallKernel P c t r width Δ E h)
    (fun j hj a => aSmallKernel_periodic P c t r width Δ Q E h hE hh j a)] at hmajor
  have hsum := hmajor.trans (sum_le_sum fun a ha =>
    sum_aSmallKernel_le P J c t r width Δ E h hP hc ht a)
  have hb := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / (Q : ℝ) by positivity)
  have heq : (1 / (Q : ℝ)) *
      (∑ a ∈ range Q, (((h a + r * Δ : ℕ) : ℝ) / t + 2)) =
      ((1 / (Q : ℝ)) * (∑ a ∈ range Q, (h a : ℝ)) + r * Δ) / t + 2 := by
    simp only [Nat.cast_add, Nat.cast_mul, add_div, sum_add_distrib,
      ← sum_div, sum_const, card_range, nsmul_eq_mul]
    have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
    have htr : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp
  exact hb.trans_eq heq

theorem mean_family_hit_intensity_le_of_height_mean (P J : Finset ℕ) (Q t r width Δ : ℕ)
    (E h : ℕ → ℕ) (F : ℕ → ℕ → Finset (Finset ℕ)) (H : ℝ)
    (hP : ∀ p ∈ P, 1 ≤ p) (hQ : 0 < Q) (ht : 0 < t)
    (hE : ∀ a, E (a + Q) = E a) (hh : ∀ a, h (a + Q) = h a)
    (hF : ∀ a ∈ range Q, ∀ j ∈ J, ∀ d ∈ F a j,
      d ⊆ P ∧ bufferedHit (t * j) (E (a + j)) r d.card width (h (a + j)) Δ)
    (hH : (1 / (Q : ℝ)) * (∑ a ∈ range Q, (h a : ℝ)) ≤ H) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, ∑ j ∈ J, ∑ d ∈ F a j, coreWeight P d) ≤
      (width : ℝ) / t + 1 + (H + r * Δ) / t := by
  apply (mean_family_hit_intensity_le P J Q t r width Δ E h F hP hQ ht hE hh hF).trans
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add hH le_rfl)
    (Nat.cast_nonneg t))

theorem mean_family_small_intensity_le_of_height_mean (P J : Finset ℕ) (Q t r width Δ : ℕ)
    (c : ℝ) (E h : ℕ → ℕ) (F : ℕ → ℕ → Finset (Finset ℕ))
    (β : ℕ → ℕ → Finset ℕ → ℝ) (H : ℝ)
    (hP : ∀ p ∈ P, 1 ≤ p) (hQ : 0 < Q) (hc : 2 ≤ c) (ht : 0 < t)
    (hE : ∀ a, E (a + Q) = E a) (hh : ∀ a, h (a + Q) = h a)
    (hF : ∀ a ∈ range Q, ∀ j ∈ J, ∀ d ∈ F a j, d ⊆ P)
    (hβ : ∀ a ∈ range Q, ∀ j ∈ J, ∀ d ∈ F a j,
      β a j d ≤ aSmallTailWeight c t (E (a + j)) r d.card width (h (a + j)) Δ j)
    (hH : (1 / (Q : ℝ)) * (∑ a ∈ range Q, (h a : ℝ)) ≤ H) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, ∑ j ∈ J, ∑ d ∈ F a j, β a j d * coreWeight P d) ≤
      (H + r * Δ) / t + 2 := by
  apply (mean_family_small_intensity_le P J Q t r width Δ c E h F β hP hQ hc ht hE hh hF hβ).trans
  exact add_le_add (div_le_div_of_nonneg_right (add_le_add hH le_rfl)
    (Nat.cast_nonneg t)) le_rfl

theorem cappedSmallSingles_periodic {T Q : ℕ} {e : ℕ → ℕ}
    (hQ : SmallPrimeModulus T e Q) (a : ℕ) :
    cappedSmallSingles T e (a + Q) = cappedSmallSingles T e a := by
  unfold cappedSmallSingles
  apply filter_congr
  intro p hp
  rw [cappedValuation_periodic (hQ p hp).2]

theorem cappedSmallRepeated_periodic {T Q : ℕ} {e : ℕ → ℕ}
    (hQ : SmallPrimeModulus T e Q) (a : ℕ) :
    cappedSmallRepeated T e (a + Q) = cappedSmallRepeated T e a := by
  unfold cappedSmallRepeated
  apply filter_congr
  intro p hp
  rw [cappedValuation_periodic (hQ p hp).2]

theorem cappedSmallRemainder_periodic (G : ℕ → ℕ) {T Q : ℕ} {e : ℕ → ℕ}
    (hQ : SmallPrimeModulus T e Q) (a : ℕ) :
    cappedSmallRemainder G T e (a + Q) = cappedSmallRemainder G T e a := by
  unfold cappedSmallRemainder
  rw [cappedSmallRepeated_periodic hQ a]
  apply prod_congr rfl
  intro p hp
  rw [cappedValuation_periodic (hQ p (mem_filter.mp hp).1).2]

theorem cappedSmallExponent_periodic (r : ℕ) {T Q : ℕ} {e : ℕ → ℕ}
    (hQ : SmallPrimeModulus T e Q) (a : ℕ) :
    cappedSmallExponent r T e (a + Q) = cappedSmallExponent r T e a := by
  unfold cappedSmallExponent
  rw [cappedSmallSingles_periodic hQ a]

theorem cappedSmallHeight_periodic (G : ℕ → ℕ) (c : ℕ) {T Q : ℕ} {e : ℕ → ℕ}
    (hQ : SmallPrimeModulus T e Q) (a : ℕ) :
    cappedSmallHeight G c T e (a + Q) = cappedSmallHeight G c T e a := by
  unfold cappedSmallHeight
  rw [cappedSmallRemainder_periodic G hQ a]

theorem mean_capped_family_hit_intensity_le (P J : Finset ℕ) (Q t r width Δ T c : ℕ)
    (G e : ℕ → ℕ) (F : ℕ → ℕ → Finset (Finset ℕ))
    (hP : ∀ p ∈ P, 1 ≤ p) (hQpos : 0 < Q) (hQ : SmallPrimeModulus T e Q) (ht : 0 < t)
    (hF : ∀ a ∈ range Q, ∀ j ∈ J, ∀ d ∈ F a j,
      d ⊆ P ∧ bufferedHit (t * j) (cappedSmallExponent r T e (a + j)) r d.card width
        (cappedSmallHeight G c T e (a + j)) Δ) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, ∑ j ∈ J, ∑ d ∈ F a j, coreWeight P d) ≤
      (width : ℝ) / t + 1 +
        ((1 / (Q : ℝ)) * (∑ a ∈ range Q, (cappedSmallHeight G c T e a : ℝ)) + r * Δ) / t := by
  exact mean_family_hit_intensity_le P J Q t r width Δ
    (cappedSmallExponent r T e) (cappedSmallHeight G c T e) F hP hQpos ht
    (cappedSmallExponent_periodic r hQ) (cappedSmallHeight_periodic G c hQ) hF

theorem mean_capped_family_small_intensity_le (P J : Finset ℕ) (Q t r width Δ T c : ℕ)
    (G e : ℕ → ℕ) (F : ℕ → ℕ → Finset (Finset ℕ)) (β : ℕ → ℕ → Finset ℕ → ℝ)
    (hP : ∀ p ∈ P, 1 ≤ p) (hQpos : 0 < Q) (hQ : SmallPrimeModulus T e Q)
    (hc : 2 ≤ c) (ht : 0 < t)
    (hF : ∀ a ∈ range Q, ∀ j ∈ J, ∀ d ∈ F a j, d ⊆ P)
    (hβ : ∀ a ∈ range Q, ∀ j ∈ J, ∀ d ∈ F a j,
      β a j d ≤ aSmallTailWeight c t (cappedSmallExponent r T e (a + j)) r d.card width
        (cappedSmallHeight G c T e (a + j)) Δ j) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, ∑ j ∈ J, ∑ d ∈ F a j, β a j d * coreWeight P d) ≤
      ((1 / (Q : ℝ)) * (∑ a ∈ range Q, (cappedSmallHeight G c T e a : ℝ)) + r * Δ) / t + 2 := by
  exact mean_family_small_intensity_le P J Q t r width Δ c
    (cappedSmallExponent r T e) (cappedSmallHeight G c T e) F β hP hQpos
    (by exact_mod_cast hc) ht (cappedSmallExponent_periodic r hQ)
    (cappedSmallHeight_periodic G c hQ) hF hβ

end LambertDigits.Digits.Foundation.Resonant
