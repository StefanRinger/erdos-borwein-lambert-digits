import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AArithmeticData

/-!
# Binding the actual A core families to residue Fubini

These are the literal finite core intensities, including the zero-coefficient
mask, the prime-product cutoff, and the positive-branch small mark.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

noncomputable def aResidueHitIntensity (P J : Finset ℕ) (cap : ℕ) (cut : ℝ)
    (t r width Δ : ℕ) (u E h : ℕ → ℕ) (a : ℕ) : ℝ :=
  ∑ j ∈ J, ∑ d ∈ aHitFamily P cap cut t r width Δ
    (fun j => u (a + j)) (fun j => E (a + j)) (fun j => h (a + j)) j, coreWeight P d

noncomputable def aResidueSmallIntensity (P J : Finset ℕ) (cap : ℕ) (cut c : ℝ)
    (t r width Δ : ℕ) (u E h : ℕ → ℕ) (a : ℕ) : ℝ :=
  ∑ j ∈ J, ∑ d ∈ aCoreFamily P cap cut,
    aSmallMark c t r width Δ (fun j => u (a + j)) (fun j => E (a + j))
      (fun j => h (a + j)) j d * coreWeight P d

theorem aResidueHitIntensity_nonneg (P J : Finset ℕ) (cap : ℕ) (cut : ℝ)
    (t r width Δ : ℕ) (u E h : ℕ → ℕ) (a : ℕ) (hP : ∀ p ∈ P, 1 ≤ p) :
    0 ≤ aResidueHitIntensity P J cap cut t r width Δ u E h a := by
  apply sum_nonneg
  intro j hj
  exact sum_nonneg fun d hd => coreWeight_nonneg hP

theorem aResidueSmallIntensity_nonneg (P J : Finset ℕ) (cap : ℕ) (cut c : ℝ)
    (t r width Δ : ℕ) (u E h : ℕ → ℕ) (a : ℕ)
    (hc : 1 ≤ c) (hP : ∀ p ∈ P, 1 ≤ p) :
    0 ≤ aResidueSmallIntensity P J cap cut c t r width Δ u E h a := by
  apply sum_nonneg
  intro j hj
  exact sum_nonneg fun d hd => mul_nonneg
    (aSmallMark_bounds hc _ _ _ _ _ _ _ _ _).1 (coreWeight_nonneg hP)

theorem mean_aResidueHitIntensity_le (P J : Finset ℕ) (cap Q t r width Δ : ℕ)
    (cut H : ℝ) (u E h : ℕ → ℕ)
    (hP : ∀ p ∈ P, 1 ≤ p) (hQ : 0 < Q) (ht : 0 < t)
    (hE : ∀ a, E (a + Q) = E a) (hh : ∀ a, h (a + Q) = h a)
    (hH : (1 / (Q : ℝ)) * (∑ a ∈ range Q, (h a : ℝ)) ≤ H) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q,
      aResidueHitIntensity P J cap cut t r width Δ u E h a) ≤
        (width : ℝ) / t + 1 + (H + r * Δ) / t := by
  apply mean_family_hit_intensity_le_of_height_mean P J Q t r width Δ E h _ H
    hP hQ ht hE hh _ hH
  intro a ha j hj d hd
  have hm := mem_aHitFamily.mp hd
  exact ⟨(mem_aCoreFamily.mp hm.2.1).1, hm.2.2⟩

theorem mean_aResidueSmallIntensity_le (P J : Finset ℕ) (cap Q t r width Δ : ℕ)
    (cut c H : ℝ) (u E h : ℕ → ℕ)
    (hP : ∀ p ∈ P, 1 ≤ p) (hQ : 0 < Q) (hc : 2 ≤ c) (ht : 0 < t)
    (hE : ∀ a, E (a + Q) = E a) (hh : ∀ a, h (a + Q) = h a)
    (hH : (1 / (Q : ℝ)) * (∑ a ∈ range Q, (h a : ℝ)) ≤ H) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q,
      aResidueSmallIntensity P J cap cut c t r width Δ u E h a) ≤
        (H + r * Δ) / t + 2 := by
  apply mean_family_small_intensity_le_of_height_mean P J Q t r width Δ c E h
    (fun _ _ => aCoreFamily P cap cut)
    (fun a j d => aSmallMark c t r width Δ (fun j => u (a + j)) (fun j => E (a + j))
      (fun j => h (a + j)) j d) H hP hQ hc ht hE hh
    (fun _a _ha _j _hj _d hd => (mem_aCoreFamily.mp hd).1) _ hH
  intro a ha j hj d hd
  unfold aSmallMark
  split_ifs
  · exact (aSmallTailWeight_bounds (by linarith : 1 ≤ c) _ _ _ _ _ _ _ _).1
  · exact le_rfl

end LambertDigits.Digits.Foundation.Resonant
