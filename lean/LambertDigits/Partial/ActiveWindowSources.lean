

import LambertDigits.Partial.PeriodicSourceWeights
import LambertDigits.Partial.ActivePairCounts
import LambertDigits.Binary.ProxyHeights

/-! # Complete active height fibers and a common source prefix -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology
namespace LambertDigits.NumberFields.Galois.PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem fullProxyHeight_le_active (r : ℕ) (hr : 0 < r) (n : ℕ) :
    LambertDigits.Binary.proxyHeight 1 t n ≤ d.activeProxyHeight r n := by
  have hω : (d.activeOmega n : ℤ) ≤ LambertDigits.Digits.Laws.omega n := by
    exact_mod_cast d.activeOmega_le_omega n
  have hrI : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have hn : (n : ℤ) ≤ (r : ℤ) * n := le_mul_of_one_le_left (by positivity) hrI
  have ht := mul_le_mul_of_nonneg_left hω (by positivity : (0 : ℤ) ≤ t)
  unfold LambertDigits.Binary.proxyHeight activeProxyHeight
  simp only [Nat.div_one, Nat.cast_mul]
  linarith

theorem finite_active_height_fiber (r : ℕ) (hr : 0 < r) (z : ℤ) :
    Set.Finite {n : ℕ | 0 < n ∧ d.activeProxyHeight r n = z} := by
  apply (LambertDigits.Binary.finite_proxyHeight_le 1 t z).subset
  intro n hn
  exact (d.fullProxyHeight_le_active r hr n).trans_eq hn.2

theorem source_active_window_le_six_scale (r : ℕ) (hr : 0 < r)
    (m n : ℕ) (j : ℤ) {Y : ℝ}
    (hsmall : (LambertDigits.Binary.proxySourceThreshold t : ℝ) ≤ 6 * r * Y)
    (hm : (m : ℝ) ≤ 2 * Y) (hj : (j : ℝ) ≤ (r : ℝ) * Y)
    (hh : d.activeProxyHeight r n = ((r * m : ℕ) : ℤ) + j) :
    n ≤ ⌊6 * (r : ℝ) * Y⌋₊ := by
  apply Nat.le_floor
  by_cases hn : n < LambertDigits.Binary.proxySourceThreshold t
  · exact (Nat.cast_le.mpr hn.le).trans hsmall
  · have hb := (LambertDigits.Binary.source_le_two_proxyHeight 1 t n (by omega)).trans
      (mul_le_mul_of_nonneg_left (d.fullProxyHeight_le_active r hr n) (by norm_num))
    rw [hh] at hb
    have hbR : (n : ℝ) ≤ 2 * ((r : ℝ) * m + j) := by exact_mod_cast hb
    have hmR := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
    nlinarith

/-- All sources in every fixed physical window are eventually in the same finite prefix. -/
theorem active_window_sources_eventually (r : ℕ) (hr : 0 < r) (J : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ m : ℕ, (m : ℝ) ≤ 2 * Y →
      ∀ j : ℤ, j ≤ (J : ℤ) → ∀ n : ℕ,
        d.activeProxyHeight r n = ((r * m : ℕ) : ℤ) + j →
          n ≤ ⌊6 * (r : ℝ) * Y⌋₊ := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (LambertDigits.Binary.proxySourceThreshold t : ℝ),
    eventually_ge_atTop (J : ℝ)] with Y hY hsmall hJ
  intro m hm j hj n hh
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hY0 : 0 ≤ Y := by linarith
  have hYmul : Y ≤ (r : ℝ) * Y := le_mul_of_one_le_left hY0 hrR
  apply d.source_active_window_le_six_scale r hr m n j _ hm _ hh
  · nlinarith
  · exact (Int.cast_le.mpr hj).trans (hJ.trans hYmul)

#print axioms finite_active_height_fiber
#print axioms active_window_sources_eventually
end LambertDigits.NumberFields.Galois.PartiallyActiveData
