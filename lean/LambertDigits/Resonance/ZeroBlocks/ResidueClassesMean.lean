import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AProfileAveraging

/-!
# Retaining support in the residue-class average

This is the support-aware finite averaging argument for the original
squarefree coreWeight model. Those weights have total mass at most one;
they are not the paper's independent Bernoulli law. The literal arbitrary
finite-law version is in the residue-class probability module.
The support indicator is retained on the principal window length. No
independence between support, height and active-prime shift is assumed.
-/

noncomputable section
open Finset
open scoped BigOperators Classical
namespace LambertDigits.Resonance.ZeroBlocks
open LambertDigits.Digits.Foundation.Resonant

/-- Proportion of active small-prime residues. -/
def supportResidueProportion (Q : ℕ) (alive : ℕ → Prop) : ℝ :=
  (((range Q).filter alive).card : ℝ) / Q

/-- The literal buffered hit kernel, set to zero at a zero coefficient. -/
def supportedHitKernel (P : Finset ℕ) (t r width Δ : ℕ)
    (alive : ℕ → Prop) (E h : ℕ → ℕ) (j a : ℕ) : ℝ :=
  if alive a then aHitKernel P t r width Δ E h j a else 0

/-- The support-aware mean estimate. The leading coefficient is the support
proportion, while the height contribution is averaged without requiring
independence of any of the residue variables. -/
theorem mean_supportedHitKernel_le
    (P J : Finset ℕ) (Q t r width Δ : ℕ)
    (alive : ℕ → Prop) (E h : ℕ → ℕ)
    (hP : ∀ p ∈ P, 1 ≤ p) (hQ : 0 < Q) (ht : 0 < t)
    (halive : ∀ a, alive (a + Q) ↔ alive a)
    (hE : ∀ a, E (a + Q) = E a) (hh : ∀ a, h (a + Q) = h a) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, ∑ j ∈ J,
      supportedHitKernel P t r width Δ alive E h j (a + j)) ≤
      supportResidueProportion Q alive * (((width : ℝ) + r * Δ) / t) +
        ((1 / (Q : ℝ)) * (∑ a ∈ range Q, (h a : ℝ))) / t + 1 := by
  have hperiod : ∀ j ∈ J, ∀ a,
      supportedHitKernel P t r width Δ alive E h j (a + Q) =
        supportedHitKernel P t r width Δ alive E h j a := by
    intro j hj a
    simp only [supportedHitKernel, halive a,
      aHitKernel_periodic P t r width Δ Q E h hE hh j a]
  rw [sum_periodic_shift_kernel Q J
    (supportedHitKernel P t r width Δ alive E h) hperiod]
  have hpoint (a : ℕ) :
      (∑ j ∈ J, supportedHitKernel P t r width Δ alive E h j a) ≤
        (if alive a then (((width : ℝ) + r * Δ) / t) else 0) + (h a : ℝ) / t + 1 := by
    by_cases ha : alive a
    · simp only [supportedHitKernel, if_pos ha]
      have hs := sum_aHitKernel_le P J t r width Δ E h hP ht a
      convert hs using 1 <;> push_cast <;> ring
    · simp only [supportedHitKernel, if_neg ha, sum_const_zero, zero_add]
      positivity
  have hsum := mul_le_mul_of_nonneg_left
    (sum_le_sum (s := range Q) (fun a _ => hpoint a)) (by positivity : 0 ≤ 1 / (Q : ℝ))
  have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hid : (1 / (Q : ℝ)) *
      (∑ a ∈ range Q,
        ((if alive a then (((width : ℝ) + r * Δ) / t) else 0) + (h a : ℝ) / t + 1)) =
      supportResidueProportion Q alive * (((width : ℝ) + r * Δ) / t) +
        ((1 / (Q : ℝ)) * (∑ a ∈ range Q, (h a : ℝ))) / t + 1 := by
    simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul,
      card_range, mul_one, ← sum_div, supportResidueProportion]
    field_simp
    <;> ring
  exact hsum.trans_eq hid

/-- The form used after the mean-height estimate, Step 5(a).
-/
theorem mean_supportedHitKernel_le_of_height_mean
    (P J : Finset ℕ) (Q t r width Δ : ℕ)
    (alive : ℕ → Prop) (E h : ℕ → ℕ) (H : ℝ)
    (hP : ∀ p ∈ P, 1 ≤ p) (hQ : 0 < Q) (ht : 0 < t)
    (halive : ∀ a, alive (a + Q) ↔ alive a)
    (hE : ∀ a, E (a + Q) = E a) (hh : ∀ a, h (a + Q) = h a)
    (hH : (1 / (Q : ℝ)) * (∑ a ∈ range Q, (h a : ℝ)) ≤ H) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, ∑ j ∈ J,
      supportedHitKernel P t r width Δ alive E h j (a + j)) ≤
      supportResidueProportion Q alive * (((width : ℝ) + r * Δ) / t) + H / t + 1 := by
  apply (mean_supportedHitKernel_le P J Q t r width Δ alive E h hP hQ ht halive hE hh).trans
  have hdiv := div_le_div_of_nonneg_right hH (Nat.cast_nonneg t)
  linarith

end LambertDigits.Resonance.ZeroBlocks
