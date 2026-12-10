import LambertDigits.Primes.ShortSums.KorobovDoubleHoelder
import LambertDigits.Primes.ShortSums.FejerMajorant
import LambertDigits.Primes.ShortSums.FejerKorobovFactor
import LambertDigits.Primes.ShortSums.PowerFrequencyBounds
import LambertDigits.Primes.ShortSums.KorobovNormalization
import LambertDigits.Primes.ShortSums.ShortSumsProduct

/-! # The complete Korobov kernel with two unchanged mean values

The absolute constant is 64. The entire Fourier majorization is finite;
geometric decay is summed through a finite dyadic decomposition.
-/

noncomputable section
open Finset Complex
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

theorem korobov_second_frequency_sum_le {k m r s : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (γ : Fin k → ℝ) (hγ : ∀ j, γ j ≠ 0)
    (ε : Fin m → ℂ) (hε : ∀ i, ‖ε i‖ ≤ 1) :
    (∑ c ∈ tupleFrequencies (powerFrequency k m) r,
      ‖∑ i : Fin m, ε i * UnitAddTorus.mFourier c
        (torusProduct γ (powerFrequency k m i))‖ ^ (2 * s)) ≤
      (64 * (r : ℝ)) ^ k * (m : ℝ) ^ (k * (k + 1) / 2) *
        (frequencyEnergy (powerFrequency k m) s : ℝ) *
          ∏ j : Fin k, korobovFactor m r s γ j := by
  classical
  let R : Fin k → ℕ := fun j => r * m ^ (j.val + 1)
  let Q : Fin k → Finset ℤ := fun j =>
    integerWindow ((s * (m ^ (j.val + 1) - 1) : ℕ) : ℝ)
  let F : Fin k → ℤ → ℝ := fun j d =>
    fejerKernel (2 * R j) (((γ j * (d : ℝ)) : ℝ) : UnitAddCircle)
  have hR (j : Fin k) : 1 ≤ R j := Nat.one_le_iff_ne_zero.mpr
    (mul_ne_zero (by omega : r ≠ 0) (pow_ne_zero _ (by omega : m ≠ 0)))
  have hT0 (c : Fin k → ℤ) (hc : c ∈ tupleFrequencies (powerFrequency k m) r)
      (j : Fin k) : 0 ≤ c j :=
    (Nat.cast_nonneg r).trans (mem_tuple_power_frequency_bounds hc j).1
  have hTR (c : Fin k → ℤ) (hc : c ∈ tupleFrequencies (powerFrequency k m) r)
      (j : Fin k) : c j ≤ (R j : ℤ) := (mem_tuple_power_frequency_bounds hc j).2
  have hmajor := fejer_frequency_sum_le (powerFrequency k m) ε hε s γ R hR
    (tupleFrequencies (powerFrequency k m) r) hT0 hTR
  have hQ (d : Fin k → ℤ) (hd : d ∈ differenceFrequencies (powerFrequency k m) s)
      (j : Fin k) : d j ∈ Q j := by
    apply mem_integer_window.mpr
    exact_mod_cast mem_difference_power_frequency_bounds hm hd j
  have hprod := sum_difference_prod_le (powerFrequency k m) s Q F
    (fun j d => fejer_kernel_nonneg _ _) hQ
  have hone (j : Fin k) : (∑ d ∈ Q j, F j d) ≤
      (32 * (r : ℝ) * (m : ℝ) ^ (j.val + 1)) * korobovFactor m r s γ j :=
    sum_fejer_kernel_le_korobov_factor hm hr hs γ hγ j
  have hproducts := Finset.prod_le_prod₀ (s := (univ : Finset (Fin k)))
    (fun j _ => sum_nonneg fun d _ => fejer_kernel_nonneg _ _) (fun j _ => hone j)
  have hpow : (2 : ℝ) ^ k * (32 * (r : ℝ)) ^ k = (64 * (r : ℝ)) ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  calc
    _ ≤ (2 : ℝ) ^ k * (frequencyEnergy (powerFrequency k m) s : ℝ) *
        ∑ d ∈ differenceFrequencies (powerFrequency k m) s, ∏ j : Fin k, F j (d j) := by
      simpa only [Fintype.card_fin] using hmajor
    _ ≤ (2 : ℝ) ^ k * (frequencyEnergy (powerFrequency k m) s : ℝ) *
        ∏ j : Fin k, ∑ d ∈ Q j, F j d :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ (2 : ℝ) ^ k * (frequencyEnergy (powerFrequency k m) s : ℝ) *
        ∏ j : Fin k, (32 * (r : ℝ) * (m : ℝ) ^ (j.val + 1)) * korobovFactor m r s γ j :=
      mul_le_mul_of_nonneg_left hproducts (by positivity)
    _ = (2 : ℝ) ^ k * (frequencyEnergy (powerFrequency k m) s : ℝ) *
        ((32 * (r : ℝ)) ^ k * (m : ℝ) ^ (k * (k + 1) / 2) *
          ∏ j : Fin k, korobovFactor m r s γ j) := by
      simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
        prod_fin_degree_powers, mul_pow]
    _ = ((2 : ℝ) ^ k * (32 * (r : ℝ)) ^ k) *
        (m : ℝ) ^ (k * (k + 1) / 2) * (frequencyEnergy (powerFrequency k m) s : ℝ) *
          ∏ j : Fin k, korobovFactor m r s γ j := by ring
    _ = _ := by rw [hpow]

theorem korobov_polynomial_sums : korobovPolynomialSums := by
  refine ⟨64, by norm_num, ?_⟩
  intro k m r s _hk hm hr hs γ hγ
  letI : NeZero m := ⟨by omega⟩
  obtain ⟨ε, hε, hdouble⟩ := korobov_double_hoelder (powerFrequency k m)
    (fun i : Fin m => torusProduct γ (powerFrequency k m i)) hr hs
  have hsecond := korobov_second_frequency_sum_le hm hr hs γ hγ ε (fun i => (hε i).le)
  rw [← korobov_double_sum_eq_fourier] at hdouble
  simp only [Fintype.card_fin, frequency_energy_power_eq] at hdouble hsecond
  apply hdouble.trans
  calc
    _ ≤ (m : ℝ) ^ ((r - 1) * (2 * s)) * (m : ℝ) ^ (r * (2 * s - 2)) *
        (vinogradovCount r k m : ℝ) *
        ((64 * (r : ℝ)) ^ k * (m : ℝ) ^ (k * (k + 1) / 2) *
          (vinogradovCount s k m : ℝ) * ∏ j : Fin k, korobovFactor m r s γ j) :=
      mul_le_mul_of_nonneg_left hsecond (by positivity)
    _ = _ := by rw [pow_add, pow_add]; ring

#print axioms korobov_second_frequency_sum_le
#print axioms korobov_polynomial_sums

end LambertDigits.Primes.ShortSums
