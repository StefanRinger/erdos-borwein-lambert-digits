import LambertDigits.Binary.ProxyIdentity

/-!
# Properness and finite fibres of the actual proxy height

The elementary exponential bound 2^omega(n) ≤ n makes every fixed multiple
of omega(n) smaller than n/2 outside an explicit finite range. No local
limit theorem or correlation input is needed for finiteness of source counts.
-/

noncomputable section
open Finset Filter
open scoped Topology

namespace LambertDigits.Binary

private theorem square_le_two_pow {n : ℕ} (hn : 4 ≤ n) : n * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      rw [pow_succ]
      nlinarith

def proxySourceThreshold (t : ℕ) : ℕ := max 1 (2 * t * max 4 (2 * t))

theorem two_mul_scaled_omega_le {t n : ℕ} (hn : proxySourceThreshold t ≤ n) :
    2 * t * LambertDigits.Digits.Laws.omega n ≤ n := by
  have hnpos : 0 < n := by have := le_trans (le_max_left 1 _) hn; omega
  let K := max 4 (2 * t)
  have hK4 : 4 ≤ K := le_max_left _ _
  have hKt : 2 * t ≤ K := le_max_right _ _
  have hN : 2 * t * K ≤ n := (le_max_right 1 _).trans hn
  by_cases hk : LambertDigits.Digits.Laws.omega n < K
  · exact (Nat.mul_le_mul_left (2 * t) hk.le).trans hN
  · have hk4 : 4 ≤ LambertDigits.Digits.Laws.omega n := hK4.trans (by omega)
    have hkt : 2 * t ≤ LambertDigits.Digits.Laws.omega n := hKt.trans (by omega)
    calc
      2 * t * LambertDigits.Digits.Laws.omega n ≤ LambertDigits.Digits.Laws.omega n * LambertDigits.Digits.Laws.omega n :=
        Nat.mul_le_mul_right _ hkt
      _ ≤ 2 ^ LambertDigits.Digits.Laws.omega n := square_le_two_pow hk4
      _ ≤ n := LambertDigits.Digits.Laws.two_pow_omega_le hnpos.ne'

theorem source_le_two_proxyHeight (r t n : ℕ) (hn : proxySourceThreshold t ≤ n) :
    (n : ℤ) ≤ 2 * proxyHeight r t n := by
  have hb := two_mul_scaled_omega_le hn
  have hd := Nat.div_le_self (t * LambertDigits.Digits.Laws.omega n) r
  have hbZ : 2 * (t : ℤ) * LambertDigits.Digits.Laws.omega n ≤ n := by exact_mod_cast hb
  have hdZ : ((t * LambertDigits.Digits.Laws.omega n / r : ℕ) : ℤ) ≤ (t : ℤ) * LambertDigits.Digits.Laws.omega n := by
    exact_mod_cast hd
  unfold proxyHeight
  linarith

theorem source_bound_of_proxyHeight_le (r t : ℕ) (z : ℤ) {n : ℕ}
    (hz : proxyHeight r t n ≤ z) :
    n ≤ max (proxySourceThreshold t) (2 * z.toNat) := by
  by_cases hn : n < proxySourceThreshold t
  · exact hn.le.trans (le_max_left _ _)
  · have hs := source_le_two_proxyHeight r t n (by omega)
    have hpos : 0 ≤ z := by have := Int.natCast_nonneg n; linarith
    have hle : (n : ℤ) ≤ 2 * (z.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hpos]
      linarith
    exact (by exact_mod_cast hle : n ≤ 2 * z.toNat).trans (le_max_right _ _)

theorem finite_proxyHeight_le (r t : ℕ) (z : ℤ) :
    Set.Finite {n : ℕ | proxyHeight r t n ≤ z} := by
  apply (Set.finite_Iic (max (proxySourceThreshold t) (2 * z.toNat))).subset
  intro n hn
  exact source_bound_of_proxyHeight_le r t z hn

theorem finite_proxyHeight_fiber (r t : ℕ) (z : ℤ) :
    Set.Finite {n : ℕ | 0 < n ∧ proxyHeight r t n = z} := by
  apply (finite_proxyHeight_le r t z).subset
  intro n hn
  exact hn.2.le

theorem proxyHeight_tendsto (r t : ℕ) : Tendsto (proxyHeight r t) atTop atTop := by
  rw [tendsto_atTop]
  intro z
  filter_upwards [eventually_gt_atTop (max (proxySourceThreshold t) (2 * z.toNat))] with n hn
  by_contra h
  have hb := source_bound_of_proxyHeight_le r t z (le_of_not_ge h)
  omega

#print axioms two_mul_scaled_omega_le
#print axioms finite_proxyHeight_fiber
#print axioms proxyHeight_tendsto

end LambertDigits.Binary
