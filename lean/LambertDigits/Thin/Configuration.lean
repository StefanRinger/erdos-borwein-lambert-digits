import LambertDigits.Thin.SparseConstruction

/-!
# The deterministic meaning of the three exceptional events

The statements in this module are entirely finite. They show that the
coefficient difference outside the three events is exactly c_b. Neither
rationality nor a sign condition is used.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Thin

/-- The full divisor sum on every sufficiently long positive prefix. -/
theorem fullDivisorSum_eq_prefix_indicator (c : ℕ → ℤ) {n X : ℕ}
    (hn : 1 ≤ n) (hnX : n ≤ X) :
    LambertDigits.Pisot.Geometry.fullDivisorSum c n = ∑ a ∈ Icc 1 X, if a ∣ n then c a else 0 := by
  calc
    _ = ∑ a ∈ n.divisors, if a ∣ n then c a else 0 := by
      apply sum_congr rfl
      intro a ha
      simp only [Nat.dvd_of_mem_divisors ha, if_true]
    _ = _ := by
      apply sum_subset
      · intro a ha
        exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha, (Nat.divisor_le ha).trans hnX⟩
      · intro a _ ha
        apply if_neg
        intro had
        exact ha (Nat.mem_divisors.mpr ⟨had, by omega⟩)

theorem fullDivisorSum_eq_of_support_dvd_iff (c : ℕ → ℤ) {n n' : ℕ}
    (hn : 1 ≤ n) (hn' : 1 ≤ n')
    (h : ∀ a : ℕ, 1 ≤ a → c a ≠ 0 → (a ∣ n ↔ a ∣ n')) :
    LambertDigits.Pisot.Geometry.fullDivisorSum c n = LambertDigits.Pisot.Geometry.fullDivisorSum c n' := by
  rw [fullDivisorSum_eq_prefix_indicator c hn (le_max_left n n'),
    fullDivisorSum_eq_prefix_indicator c hn' (le_max_right n n')]
  apply sum_congr rfl
  intro a ha
  by_cases hc : c a = 0
  · simp [hc]
  · simp only [h a (mem_Icc.mp ha).1 hc]

/-- A single different divisibility decision gives exactly its coefficient. -/
theorem fullDivisorSum_sub_eq_single (c : ℕ → ℤ) {n n' b : ℕ}
    (hn : 1 ≤ n) (hn' : 1 ≤ n') (hb : 1 ≤ b) (hbn : b ∣ n) (hbn' : ¬ b ∣ n')
    (h : ∀ a : ℕ, 1 ≤ a → a ≠ b → c a ≠ 0 → (a ∣ n ↔ a ∣ n')) :
    LambertDigits.Pisot.Geometry.fullDivisorSum c n - LambertDigits.Pisot.Geometry.fullDivisorSum c n' = c b := by
  rw [fullDivisorSum_eq_prefix_indicator c hn (le_max_left n n'),
    fullDivisorSum_eq_prefix_indicator c hn' (le_max_right n n'), ← sum_sub_distrib]
  have hbmem : b ∈ Icc 1 (max n n') :=
    mem_Icc.mpr ⟨hb, (Nat.le_of_dvd hn hbn).trans (le_max_left n n')⟩
  rw [sum_eq_single b]
  · simp [hbn, hbn']
  · intro a ha hab
    by_cases hc : c a = 0
    · simp [hc]
    · simp only [h a (mem_Icc.mp ha).1 hab hc, sub_self]
  · exact fun hnot => (hnot hbmem).elim

theorem dvd_iff_of_modEq_dvd {M a n n' : ℕ} (hM : n ≡ n' [MOD M]) (ha : a ∣ M) :
    a ∣ n ↔ a ∣ n' := by
  have h := Nat.ModEq.of_dvd ha hM
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
  exact congrArg (fun r : ℕ => r = 0) h |>.to_iff

/-- Outside E₁ and the noncentral part of E₃, the values agree. -/
theorem configuration_window_eq (c : ℕ → ℤ) {M n n' : ℕ}
    (hn : 1 ≤ n) (hn' : 1 ≤ n') (hM : n ≡ n' [MOD M])
    (hleft : ∀ a ∈ residualSupport c M, ¬ a ∣ n)
    (hright : ∀ a ∈ residualSupport c M, ¬ a ∣ n') :
    LambertDigits.Pisot.Geometry.fullDivisorSum c n = LambertDigits.Pisot.Geometry.fullDivisorSum c n' := by
  apply fullDivisorSum_eq_of_support_dvd_iff c hn hn'
  intro a ha hca
  by_cases haM : a ∣ M
  · exact dvd_iff_of_modEq_dvd hM haM
  · have hS : a ∈ residualSupport c M := ⟨ha, hca, haM⟩
    exact iff_of_false (hleft a hS) (hright a hS)

/-- Outside E₂ and the central part of E₃, the central difference is c_b. -/
theorem configuration_center_difference (c : ℕ → ℤ) {M n n' b : ℕ}
    (hn : 1 ≤ n) (hn' : 1 ≤ n') (hM : n ≡ n' [MOD M])
    (hb : b ∈ residualSupport c M) (hbn : b ∣ n)
    (hleft : ∀ a ∈ residualSupport c M, a ≠ b → ¬ a ∣ n)
    (hright : ∀ a ∈ residualSupport c M, ¬ a ∣ n') :
    LambertDigits.Pisot.Geometry.fullDivisorSum c n - LambertDigits.Pisot.Geometry.fullDivisorSum c n' = c b := by
  apply fullDivisorSum_sub_eq_single c hn hn' hb.1 hbn (hright b hb)
  intro a ha hab hca
  by_cases haM : a ∣ M
  · exact dvd_iff_of_modEq_dvd hM haM
  · have hS : a ∈ residualSupport c M := ⟨ha, hca, haM⟩
    exact iff_of_false (hleft a hS hab) (hright a hS)

end LambertDigits.Thin
