import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.ArithmeticPrimePowerSupport

/-!
# The finite reciprocal tail of actual repeated prime powers

The power sum for each p telescopes to at most 1/(p(p-1)). Summing over
any finite set of integers p>D then telescopes to at most 1/D. Prime
membership is unnecessary for this numerical estimate. The application
to the exact bounded prime-power support removes impossible events
before the AP boundary term is counted.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset
open scoped Classical
noncomputable section

theorem sum_Icc_inverse_powers_eq {p : ℝ} (hp : 1 < p) {L : ℕ} (hL : 1 ≤ L) :
    (∑ r ∈ Icc 2 L, (1 : ℝ)/p^r) = (1/p-1/p^L)/(p-1) := by
  have hp0 : p ≠ 0 := by linarith
  have hpm : p-1 ≠ 0 := by linarith
  induction L, hL using Nat.le_induction with
  | base => simp
  | succ L hL ih =>
      rw [sum_Icc_succ_top (by omega : 2 ≤ L+1), ih, pow_succ]
      field_simp
      ring

theorem sum_Icc_inverse_powers_le {p : ℝ} (hp : 1 < p) (L : ℕ) :
    (∑ r ∈ Icc 2 L, (1 : ℝ)/p^r) ≤ 1/(p*(p-1)) := by
  have hp0 : 0 < p := by linarith
  have hpm : 0 < p-1 := by linarith
  by_cases hL : 1 ≤ L
  · rw [sum_Icc_inverse_powers_eq hp hL]
    calc
      _ ≤ (1/p)/(p-1) := div_le_div_of_nonneg_right
        (sub_le_self _ (by positivity)) hpm.le
      _ = _ := by field_simp
  · have hzero : L = 0 := by omega
    subst L
    simp only [show Icc (2 : ℕ) 0 = ∅ by decide, sum_empty]
    positivity

theorem sum_Ioc_inverse_consecutive_eq {D U : ℕ} (hD : 0 < D) (hDU : D ≤ U) :
    (∑ p ∈ Ioc D U, (1 : ℝ)/((p : ℝ)*((p : ℝ)-1))) =
      1/(D : ℝ)-1/(U : ℝ) := by
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  induction U, hDU using Nat.le_induction with
  | base => simp
  | succ U hDU ih =>
      rw [sum_Ioc_succ_top hDU, ih]
      have hU0 : (0 : ℝ) < U := by exact_mod_cast hD.trans_le hDU
      push_cast
      simp only [add_sub_cancel_right]
      field_simp
      ring

/-- This finite tail bound is stronger than the needed prime-only bound. -/
theorem sum_inverse_consecutive_tail_le (P : Finset ℕ) (D : ℕ)
    (hD : 0 < D) (hlarge : ∀ p ∈ P, D < p) :
    (∑ p ∈ P, (1 : ℝ)/((p : ℝ)*((p : ℝ)-1))) ≤ 1/(D : ℝ) := by
  let U := max D (P.sup id)
  have hDU : D ≤ U := le_max_left _ _
  have hsub : P ⊆ Ioc D U := by
    intro p hp
    have hpmax : p ≤ P.sup id := Finset.le_sup (f := id) hp
    exact mem_Ioc.mpr ⟨hlarge p hp, hpmax.trans (le_max_right D (P.sup id))⟩
  calc
    _ ≤ ∑ p ∈ Ioc D U, (1 : ℝ)/((p : ℝ)*((p : ℝ)-1)) := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro p hp hnot
      have hpNat : 1 < p := by have h := (mem_Ioc.mp hp).1; omega
      have hpR : (1 : ℝ) < p := by exact_mod_cast hpNat
      positivity
    _ = 1/(D : ℝ)-1/(U : ℝ) := sum_Ioc_inverse_consecutive_eq hD hDU
    _ ≤ _ := sub_le_self _ (by positivity)

theorem primePower_reciprocal_tail_le (P : Finset ℕ) (D L : ℕ)
    (hD : 0 < D) (hlarge : ∀ p ∈ P, D < p) :
    (∑ p ∈ P, ∑ r ∈ Icc 2 L, (1 : ℝ)/(p : ℝ)^r) ≤ 1/(D : ℝ) := by
  apply (sum_le_sum (fun p hp =>
    sum_Icc_inverse_powers_le (by
      have hpNat : 1 < p := by have h := hlarge p hp; omega
      exact_mod_cast hpNat) L)).trans
  exact sum_inverse_consecutive_tail_le P D hD hlarge

/-- The exact support used in the arithmetic expectation expansion has
the same reciprocal budget; no additional truncation error is paid. -/
theorem boundedPrimePowerPairs_reciprocal_le (P : Finset ℕ) (D L X : ℕ)
    (hD : 0 < D) (hlarge : ∀ p ∈ P, D < p) :
    (∑ pr ∈ boundedPrimePowerPairs P L X, (1 : ℝ)/((pr.1^pr.2 : ℕ) : ℝ)) ≤
      1/(D : ℝ) := by
  calc
    _ ≤ ∑ pr ∈ P ×ˢ Icc 2 L, (1 : ℝ)/((pr.1^pr.2 : ℕ) : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = ∑ p ∈ P, ∑ r ∈ Icc 2 L, (1 : ℝ)/(p : ℝ)^r := by
      rw [sum_product]
      simp only [Nat.cast_pow]
    _ ≤ _ := primePower_reciprocal_tail_le P D L hD hlarge

end
end LambertDigits.Digits.Foundation.EntropyTransfer
