import LambertDigits.Rates.MangoldtSharp
import LambertDigits.Rates.ErdosExponent
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A table-free explicit Mertens product bound

We compare a finite Euler product with the absolutely convergent product
at `1 + u`, and use the elementary integral test for its full series.
The resulting bound is sufficient for the Erdős divisor-density bound.
-/

noncomputable section
open Finset Filter Real MeasureTheory
open scoped Topology

namespace LambertDigits.Rates

/-- The reciprocal finite Mertens product. -/
def primeEulerProduct (N : ℕ) : ℝ :=
  ∏ p ∈ N.primesLE, (1 - 1 / (p : ℝ))⁻¹

/-- The absolutely convergent shifted finite Euler product. -/
def shiftedPrimeEulerProduct (N : ℕ) (u : ℝ) : ℝ :=
  ∏ p ∈ N.primesLE, (1 - (p : ℝ) ^ (-(1 + u)))⁻¹

theorem primeEulerProduct_pos (N : ℕ) : 0 < primeEulerProduct N := by
  apply prod_pos
  intro p hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
  exact inv_pos.mpr (sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith)))

theorem shiftedPrimeEulerProduct_pos (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 < shiftedPrimeEulerProduct N u := by
  apply prod_pos
  intro p hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
  apply inv_pos.mpr
  apply sub_pos.mpr
  exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)

/-- The elementary integral-test bound for the real zeta series. -/
theorem nat_rpow_sum_le {s : ℝ} (hs : 1 < s) :
    (∑' n : ℕ, (n : ℝ) ^ (-s)) ≤ 1 + 1 / (s - 1) := by
  have hsumm : Summable (fun n : ℕ => (n : ℝ) ^ (-s)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-s)) (Set.Ici (1 : ℝ)) := by
    intro x hx y hy hxy
    change 1 ≤ x at hx
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx]) hxy (by linarith)
  have ht := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ => x ^ (-s)) 1
    (by simpa only [Nat.cast_one] using hanti)
    (integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) (by norm_num))
    (fun t ht => Real.rpow_nonneg (by
      norm_num only [Nat.cast_one, Set.mem_Ioi] at ht
      linarith) _)
  rw [integral_Ioi_rpow_of_lt (by linarith : -s < -1) (by norm_num)] at ht
  have hsplit := hsumm.sum_add_tsum_nat_add 2
  norm_num [Finset.sum_range_succ, Real.zero_rpow (by linarith : -s ≠ 0)] at hsplit
  have hi : -(1 : ℝ) / (-s + 1) = 1 / (s - 1) := by
    apply (div_eq_div_iff (by linarith : -s + 1 ≠ 0) (by linarith : s - 1 ≠ 0)).mpr
    ring
  norm_num only [Nat.cast_add, Nat.cast_one, Real.one_rpow] at ht
  rw [hi] at ht
  simp only [add_assoc, one_add_one_eq_two] at ht
  linarith

def natRpowHom (s : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-s)
  map_one' := by simp
  map_mul' m n := by simp [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]

/-- A shifted finite Euler product is bounded by the full zeta series. -/
theorem shiftedPrimeEulerProduct_le {N : ℕ} {u : ℝ} (hu : 0 < u) :
    shiftedPrimeEulerProduct N u ≤ 1 + 1 / u := by
  have hprime {p : ℕ} (hp : p.Prime) : ‖natRpowHom (1 + u) p‖ < 1 := by
    change ‖(p : ℝ) ^ (-(1 + u))‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have hgeom := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := natRpowHom (1 + u)) (fun hp => hprime hp) N.primesLE
  have hf : {p ∈ N.primesLE | p.Prime} = N.primesLE :=
    filter_true_of_mem fun p hp => Nat.prime_of_mem_primesLE hp
  have hhas : HasSum
      (fun n : Nat.factoredNumbers N.primesLE => (n : ℝ) ^ (-(1 + u)))
      (shiftedPrimeEulerProduct N u) := by
    simpa only [hf, shiftedPrimeEulerProduct, natRpowHom, MonoidHom.coe_mk,
      OneHom.coe_mk] using hgeom.2
  have hsumm : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + u))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  calc
    shiftedPrimeEulerProduct N u =
        ∑' n : Nat.factoredNumbers N.primesLE, (n : ℝ) ^ (-(1 + u)) := hhas.tsum_eq.symm
    _ ≤ ∑' n : ℕ, (n : ℝ) ^ (-(1 + u)) :=
      hsumm.tsum_subtype_le _ _ (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
    _ ≤ 1 + 1 / u := by simpa using nat_rpow_sum_le (by linarith : 1 < 1 + u)

/-- The logarithmic comparison of one local Euler factor with its shift. -/
theorem local_euler_log_difference {p u : ℝ} (hp : 1 < p) (hu : 0 ≤ u) :
    Real.log (1 - p ^ (-(1 + u))) - Real.log (1 - 1 / p) ≤
      u * Real.log p / (p - 1) := by
  have hp0 : 0 < p := by linarith
  have ha : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hb : 0 < 1 - p ^ (-(1 + u)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith))
  have hl := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hl
  have heq : p ^ (-(1 + u)) = p⁻¹ * Real.exp (-u * Real.log p) := by
    rw [Real.rpow_def_of_pos hp0]
    rw [show Real.log p * -(1 + u) = -Real.log p + -u * Real.log p by ring,
      Real.exp_add, Real.exp_neg, Real.exp_log hp0]
  have hexp := Real.add_one_le_exp (-u * Real.log p)
  have hdiff : 1 / p - p ^ (-(1 + u)) ≤ u * Real.log p / p := by
    rw [heq]
    have h := mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hp0.le)
    simp only [one_div, div_eq_mul_inv] at *
    nlinarith
  calc
    Real.log (1 - p ^ (-(1 + u))) - Real.log (1 - 1 / p) ≤
        (1 - p ^ (-(1 + u))) / (1 - 1 / p) - 1 := hl
    _ = (1 / p - p ^ (-(1 + u))) / (1 - 1 / p) := by
      field_simp [ha.ne', hp0.ne', show p - 1 ≠ 0 by linarith] <;> ring
    _ ≤ (u * Real.log p / p) / (1 - 1 / p) := div_le_div_of_nonneg_right hdiff ha.le
    _ = u * Real.log p / (p - 1) := by field_simp <;> ring

/-- The logarithm of the finite Mertens product is controlled by one
absolutely convergent shift and an explicit prime logarithm sum. -/
theorem primeEulerProduct_log_le {N : ℕ} (hN : 0 < N) {u : ℝ} (hu : 0 < u) :
    Real.log (primeEulerProduct N) ≤
      Real.log (1 + 1 / u) + u * (Real.log N + 3 * Real.log 4) := by
  have hshift := shiftedPrimeEulerProduct_le (N := N) hu
  have hlogshift := Real.log_le_log (shiftedPrimeEulerProduct_pos N hu.le) hshift
  have hlocal := sum_le_sum (fun p (hp : p ∈ N.primesLE) =>
    local_euler_log_difference (p := (p : ℝ))
      (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt) hu.le)
  have hlogN : Real.log (primeEulerProduct N) =
      ∑ p ∈ N.primesLE, -Real.log (1 - 1 / (p : ℝ)) := by
    rw [primeEulerProduct, Real.log_prod]
    · simp only [Real.log_inv]
    · intro p hp
      have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
      exact inv_ne_zero (ne_of_gt (sub_pos.mpr ((div_lt_one (by linarith)).mpr hp1)))
  have hlogS : Real.log (shiftedPrimeEulerProduct N u) =
      ∑ p ∈ N.primesLE, -Real.log (1 - (p : ℝ) ^ (-(1 + u))) := by
    rw [shiftedPrimeEulerProduct, Real.log_prod]
    · simp only [Real.log_inv]
    · intro p hp
      exact inv_ne_zero (ne_of_gt (sub_pos.mpr
        (Real.rpow_lt_one_of_one_lt_of_neg
          (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt) (by linarith))))
  have hsumid : (∑ p ∈ N.primesLE,
      (Real.log (1 - (p : ℝ) ^ (-(1 + u))) - Real.log (1 - 1 / (p : ℝ)))) =
      Real.log (primeEulerProduct N) - Real.log (shiftedPrimeEulerProduct N u) := by
    rw [hlogN, hlogS, sum_sub_distrib, sum_neg_distrib, sum_neg_distrib]
    ring
  have hright : (∑ p ∈ N.primesLE, u * Real.log (p : ℝ) / (p - 1)) =
      u * (∑ p ∈ N.primesLE, Real.log (p : ℝ) / (p - 1)) := by
    simp only [mul_div_assoc, mul_sum]
  rw [hsumid, hright] at hlocal
  have hprime := mul_le_mul_of_nonneg_left (prime_log_div_sub_one_le hN) hu.le
  linarith

/-- The explicit Mertens product bound used by the corrected effective
Erdős argument; its proof does not consult finite prime tables. -/
theorem primeEulerProduct_le_three_log {N : ℕ} (hN : 100 ≤ Real.log N) :
    primeEulerProduct N ≤ 3 * Real.log N := by
  have hl : 0 < Real.log (N : ℝ) := by linarith
  have hN0 : 0 < N := by
    by_contra h
    have : N = 0 := by omega
    norm_num [this] at hN
  have hmain := primeEulerProduct_log_le hN0 (u := (Real.log N)⁻¹) (inv_pos.mpr hl)
  have hlog : Real.log (1 + Real.log N) ≤
      Real.log (Real.log N) + (Real.log N)⁻¹ := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + (Real.log N)⁻¹ by positivity)
    have heq : 1 + Real.log N = Real.log N * (1 + (Real.log N)⁻¹) := by
      field_simp
      ring
    rw [heq, Real.log_mul hl.ne' (by positivity)]
    linarith
  have hfour : Real.log 4 < (1388 / 1000 : ℝ) := by
    rw [log_four_eq_two_log_two]
    linarith [erdos_log_two_upper]
  have hthree : (13 / 12 : ℝ) ≤ Real.log 3 := by
    have h := Real.sum_range_le_log_div (x := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) 2
    norm_num [Finset.sum_range_succ] at h
    linarith
  have hsmall : (3 * Real.log 4 + 1) / Real.log N ≤ (3 / 50 : ℝ) := by
    rw [div_le_iff₀ hl]
    nlinarith
  have hid : (Real.log N)⁻¹ + (Real.log N)⁻¹ * (Real.log N + 3 * Real.log 4) =
      1 + (3 * Real.log 4 + 1) / Real.log N := by field_simp; ring
  simp only [one_div, inv_inv] at hmain
  apply (Real.log_le_log_iff (primeEulerProduct_pos N) (mul_pos (by norm_num) hl)).mp
  rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hl.ne']
  linarith

end LambertDigits.Rates
