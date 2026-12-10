import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A uniform prime family for classical conditioning

The existing Chebyshev bounds replace a prime number theorem. The larger
interval `(m,16m]` is harmless for the degree constants. All constants
are chosen before the degree.
-/

noncomputable section

open Filter Finset
open scoped BigOperators Topology

namespace LambertDigits.Primes.ShortSums

theorem log_nat_le_mul_log_two {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ (n : ℝ) * Real.log 2 := by
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.le_of_lt n.lt_two_pow_self)
  have h := Real.log_le_log (by positivity : 0 < (n : ℝ)) hpow
  simpa only [Real.log_pow] using h

theorem log_sixteen_mul_nat_add_one_le {n : ℕ} (hn : 2 ≤ n) :
    Real.log (16 * (n : ℝ) + 1) ≤ 4 * Real.log 2 * n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := log_nat_le_mul_log_two (by omega : 1 ≤ n)
  have hbound : Real.log (16 * (n : ℝ) + 1) ≤ Real.log (32 * (n : ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  have h32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    norm_num
  rw [Real.log_mul (by norm_num) (by positivity), h32] at hbound
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

theorem log_sixteen_mul_nat_le {n : ℕ} (hn : 16 ≤ n) :
    Real.log (16 * (n : ℝ)) ≤ 2 * Real.log n := by
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.log_mul (by norm_num) (by positivity)]
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hnR
  linarith

/-- A useful lower bound at `16n`, directly from Chebyshev. -/
theorem primeCounting_sixteen_mul_lower {n : ℕ} (hn : 16 ≤ n) :
    6 * Real.log 2 * (n : ℝ) / Real.log n ≤ (Nat.primeCounting (16 * n) : ℝ) := by
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hl16 : 0 < Real.log (16 * (n : ℝ)) := Real.log_pos (by nlinarith)
  have hc := Chebyshev.pi_ge (16 * n)
  push_cast at hc
  have hnum := log_sixteen_mul_nat_add_one_le (by omega : 2 ≤ n)
  have hden := log_sixteen_mul_nat_le hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply le_trans ?_ hc
  apply (div_le_div_iff₀ hln hl16).mpr
  have hmul := mul_le_mul_of_nonneg_left hden
    (show 0 ≤ 6 * Real.log 2 * (n : ℝ) by positivity)
  have hmul2 := mul_le_mul_of_nonneg_right hnum hln.le
  nlinarith

/-- The primes in the fixed enlarged interval. -/
def primesBetweenSixteen (n : ℕ) : Finset ℕ :=
  Nat.primesLE (16 * n) \ Nat.primesLE n

theorem mem_primesBetweenSixteen {n p : ℕ} :
    p ∈ primesBetweenSixteen n ↔ n < p ∧ p ≤ 16 * n ∧ p.Prime := by
  simp only [primesBetweenSixteen, Finset.mem_sdiff, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpn, hp⟩, hnot⟩
    exact ⟨lt_of_not_ge (fun h => hnot ⟨h, hp⟩), hpn, hp⟩
  · rintro ⟨hnp, hpn, hp⟩
    exact ⟨⟨hpn, hp⟩, fun h => (not_le_of_gt hnp) h.1⟩

theorem primesBetweenSixteen_card (n : ℕ) :
    (primesBetweenSixteen n).card = Nat.primeCounting (16 * n) - Nat.primeCounting n := by
  rw [primesBetweenSixteen, Finset.card_sdiff_of_subset
    (Nat.primesLE_mono (by omega : n ≤ 16 * n))]
  simp

/-- A qualitative absolute threshold, independent of the later
degree, gives at least `sqrt n` primes in the interval. -/
theorem eventually_primesBetweenSixteen_card_ge_sqrt :
    ∀ᶠ n : ℕ in atTop, (Nat.sqrt n) ≤ (primesBetweenSixteen n).card := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfour : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hup : ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ) ≤ 3 * Real.log 2 * n / Real.log n := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (Chebyshev.eventually_primeCounting_le hlog2)
    filter_upwards [h] with n hn
    simpa [hfour, show 2 * Real.log 2 + Real.log 2 = 3 * Real.log 2 by ring] using hn
  have hsmall : ∀ᶠ n : ℕ in atTop,
      Real.log (n : ℝ) ≤ Real.log 2 * Real.sqrt n := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound hlog2)
    filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hnR),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (1 / 2 : ℝ)),
      ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg (n : ℝ))] using hn
  filter_upwards [hup, hsmall, eventually_ge_atTop (16 : ℕ)] with n hnup hnsmall hn16
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hnlow := primeCounting_sixteen_mul_lower hn16
  have hsqrt : Real.sqrt n ≤ 3 * Real.log 2 * n / Real.log n := by
    apply (le_div_iff₀ hln).mpr
    have hmul := mul_le_mul_of_nonneg_right hnsmall (Real.sqrt_nonneg (n : ℝ))
    have hs := Real.sq_sqrt (Nat.cast_nonneg n)
    nlinarith
  have hdiff : Real.sqrt n ≤
      (Nat.primeCounting (16 * n) : ℝ) - Nat.primeCounting n := by
    have htwo : 6 * Real.log 2 * (n : ℝ) / Real.log n =
        2 * (3 * Real.log 2 * n / Real.log n) := by ring
    rw [htwo] at hnlow
    linarith
  have hnsqrt : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' n
  have hcard : (Nat.sqrt n : ℝ) ≤ ((primesBetweenSixteen n).card : ℝ) := by
    rw [primesBetweenSixteen_card, Nat.cast_sub
      (Nat.monotone_primeCounting (by omega : n ≤ 16 * n))]
    exact hnsqrt.trans hdiff
  exact_mod_cast hcard

/-- **Uniform prime family.** A single absolute natural-number
threshold exponent suffices for all degrees. The family has exactly `k³`
elements; its members lie between `m` and `16m`. -/
theorem exists_primeFamily_sixteen :
    ∃ C : ℕ, 6 ≤ C ∧ ∀ k m : ℕ, 2 ≤ k → k ^ C ≤ m →
      ∃ P : Finset ℕ, P.card = k ^ 3 ∧
        ∀ p ∈ P, m < p ∧ p ≤ 16 * m ∧ p.Prime := by
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp
    eventually_primesBetweenSixteen_card_ge_sqrt
  refine ⟨m₀ + 6, by omega, ?_⟩
  intro k m hk hm
  have hm₀m : m₀ ≤ m := by
    calc
      m₀ ≤ 2 ^ m₀ := Nat.le_of_lt m₀.lt_two_pow_self
      _ ≤ k ^ m₀ := Nat.pow_le_pow_left hk m₀
      _ ≤ k ^ (m₀ + 6) := Nat.pow_le_pow_right (by omega : 0 < k) (by omega)
      _ ≤ m := hm
  have h6 : k ^ 6 ≤ m :=
    (Nat.pow_le_pow_right (by omega : 0 < k) (by omega : 6 ≤ m₀ + 6)).trans hm
  have hsqrt : k ^ 3 ≤ Nat.sqrt m := by
    apply Nat.le_sqrt'.mpr
    simpa only [← pow_mul] using h6
  have hcard := hsqrt.trans (hm₀ m hm₀m)
  obtain ⟨P, hP, hPc⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨P, hPc, fun p hp => ?_⟩
  exact mem_primesBetweenSixteen.mp (hP hp)

end LambertDigits.Primes.ShortSums
