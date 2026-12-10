import LambertDigits.Primes.Shifted.SieveWeights
import LambertDigits.Primes.Shifted.TwoShiftSieve
import Mathlib.Data.Int.Basic

/-! # Removing the modulus primes from the two-dimensional sieve product -/

noncomputable section
open Finset Real
open scoped Classical

namespace LambertDigits.Primes.Shifted

/-- The square reciprocal local Mertens factor. -/
def inverseSieveSquare (p : ℕ) : ℝ := ((1 - 1 / (p : ℝ))⁻¹) ^ 2

theorem inverseSieveSquare_one_le {p : ℕ} (hp : p.Prime) :
    1 ≤ inverseSieveSquare p := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have ha : 0 < 1 - 1 / (p : ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr hp1)
  have hb : 1 ≤ (1 - 1 / (p : ℝ))⁻¹ := (one_le_inv₀ ha).mpr (by have := div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt (by linarith : (0 : ℝ) < p)); linarith)
  exact one_le_pow₀ hb

theorem inverseSieveSquare_cancel {p : ℕ} (hp : p.Prime) :
    (1 - 1 / (p : ℝ)) ^ 2 * inverseSieveSquare p = 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have ha : 1 - 1 / (p : ℝ) ≠ 0 :=
    ne_of_gt (sub_pos.mpr ((div_lt_one (by linarith)).mpr hp1))
  rw [inverseSieveSquare, ← mul_pow, mul_inv_cancel₀ ha, one_pow]

theorem inverseSieveSquare_le {p : ℕ} (hp : 3 ≤ p) :
    inverseSieveSquare p ≤ 1 + 4 / (p : ℝ) := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p : ℝ) := by linarith
  have hm : 0 < (p : ℝ) - 1 := by linarith
  have he : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / p := by field_simp
  rw [inverseSieveSquare, he, inv_div, div_pow, div_le_iff₀ (sq_pos_of_pos hm)]
  rw [show (1 + 4 / (p : ℝ)) * ((p : ℝ) - 1) ^ 2 =
    (((p : ℝ) + 4) * ((p : ℝ) - 1) ^ 2) / p by field_simp [hp0.ne']]
  apply (le_div_iff₀ hp0).mpr
  have h := mul_nonneg (show 0 ≤ (p : ℝ) - 3 by linarith)
    (show 0 ≤ 2 * (p : ℝ) - 1 by linarith)
  nlinarith

/-- All local factors at primes dividing a fixed modulus. -/
def modulusSieveWeight (b : ℕ) : ℝ := ∏ p ∈ b.primeFactors, inverseSieveSquare p

theorem modulusSieveWeight_pos (b : ℕ) : 0 < modulusSieveWeight b := by
  apply prod_pos
  intro p hp
  exact lt_of_lt_of_le zero_lt_one (inverseSieveSquare_one_le (Nat.prime_of_mem_primeFactors hp))

theorem modulusSieveWeight_le (b : ℕ) : modulusSieveWeight b ≤ 4 * sieveWeight b := by
  calc
    modulusSieveWeight b ≤
        ∏ p ∈ b.primeFactors, ((if p = 2 then (4 : ℝ) else 1) * (1 + 4 / (p : ℝ))) := by
      apply prod_le_prod₀
      · intro p hp; exact (zero_le_one.trans (inverseSieveSquare_one_le (Nat.prime_of_mem_primeFactors hp)))
      · intro p hp
        by_cases hp2 : p = 2
        · subst p; norm_num [inverseSieveSquare]
        · rw [ite_eq_right hp2, one_mul]
          exact inverseSieveSquare_le (by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega)
    _ = (∏ p ∈ b.primeFactors, (if p = 2 then (4 : ℝ) else 1)) * sieveWeight b := by
      rw [prod_mul_distrib]; rfl
    _ ≤ 4 * sieveWeight b := by
      apply mul_le_mul_of_nonneg_right _ (sieveWeight_nonneg b)
      simp only [prod_ite_eq']
      split_ifs <;> norm_num

/-- The primes available for the simultaneous sieve at zero and the fixed shift. -/
def shiftedSievePrimes (L T b : ℕ) (s : ℤ) : Finset ℕ :=
  T.primesLE.filter fun p => L < p ∧ ¬ p ∣ b ∧ ¬ (p : ℤ) ∣ s

theorem shiftedSievePrimes_product_le (L T b : ℕ) (s : ℤ)
    (hL : 4 ≤ L) (hb : 0 < b) (hs : s ≠ 0) :
    (∏ p ∈ shiftedSievePrimes L T b s, (1 - 2 / (p : ℝ))) ≤
      (LambertDigits.Rates.primeEulerProduct T)⁻¹ ^ 2 *
        ((LambertDigits.Rates.primeEulerProduct L) ^ 2 * modulusSieveWeight b * modulusSieveWeight s.natAbs) := by
  let u := fun p : ℕ => if p ≤ L then inverseSieveSquare p else 1
  let v := fun p : ℕ => if p ∣ b then inverseSieveSquare p else 1
  let w := fun p : ℕ => if (p : ℤ) ∣ s then inverseSieveSquare p else 1
  have hu (p : ℕ) (hp : p.Prime) : 1 ≤ u p := by dsimp [u]; split_ifs <;> simpa using inverseSieveSquare_one_le hp
  have hv (p : ℕ) (hp : p.Prime) : 1 ≤ v p := by dsimp [v]; split_ifs <;> simpa using inverseSieveSquare_one_le hp
  have hw (p : ℕ) (hp : p.Prime) : 1 ≤ w p := by dsimp [w]; split_ifs <;> simpa using inverseSieveSquare_one_le hp
  have hterm (p : ℕ) (hp : p ∈ T.primesLE) :
      (if L < p ∧ ¬ p ∣ b ∧ ¬ (p : ℤ) ∣ s then 1 - 2 / (p : ℝ) else 1) ≤
        (1 - 1 / (p : ℝ)) ^ 2 * (u p * v p * w p) := by
    have hpP := Nat.prime_of_mem_primesLE hp
    split_ifs with hgood
    · obtain ⟨hpL, hpb, hps⟩ := hgood
      simp only [u, v, w, ite_eq_right (not_le_of_gt hpL), ite_eq_right hpb, ite_eq_right hps, one_mul, mul_one]
      simp only [div_eq_mul_inv, one_mul]
      nlinarith [sq_nonneg ((p : ℝ)⁻¹)]
    · have hD0 := zero_le_one.trans (inverseSieveSquare_one_le hpP)
      have hu0 := zero_le_one.trans (hu p hpP)
      have hv0 := zero_le_one.trans (hv p hpP)
      have hw0 := zero_le_one.trans (hw p hpP)
      have hD : inverseSieveSquare p ≤ u p * v p * w p := by
        by_cases hpL : p ≤ L
        · dsimp [u]
          rw [ite_eq_left hpL]
          calc
            inverseSieveSquare p = inverseSieveSquare p * 1 * 1 := by ring
            _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (hv p hpP) hD0)
              (hw p hpP) (by norm_num) (mul_nonneg hD0 hv0)
        · have hpL' : L < p := lt_of_not_ge hpL
          by_cases hpb : p ∣ b
          · dsimp [v]
            rw [ite_eq_left hpb]
            calc
              inverseSieveSquare p = 1 * inverseSieveSquare p * 1 := by ring
              _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (hu p hpP) hD0)
                (hw p hpP) (by norm_num) (mul_nonneg hu0 hD0)
          · have hps : (p : ℤ) ∣ s := by tauto
            dsimp [w]
            rw [ite_eq_left hps]
            calc
              inverseSieveSquare p = 1 * 1 * inverseSieveSquare p := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right
                (mul_le_mul (hu p hpP) (hv p hpP) (by norm_num) hu0) hD0
      calc
        (1 : ℝ) = (1 - 1 / (p : ℝ)) ^ 2 * inverseSieveSquare p := (inverseSieveSquare_cancel hpP).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hD (sq_nonneg _)
  have hsmall : (∏ p ∈ T.primesLE, u p) ≤ (LambertDigits.Rates.primeEulerProduct L) ^ 2 := by
    rw [show (∏ p ∈ T.primesLE, u p) = ∏ p ∈ T.primesLE with p ≤ L, inverseSieveSquare p by rw [prod_filter]]
    rw [LambertDigits.Rates.primeEulerProduct, ← prod_pow]
    apply prod_le_prod_of_subset_of_one_le₀
    · intro p hp
      exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2, Nat.prime_of_mem_primesLE (mem_filter.mp hp).1⟩
    · intro p hp; exact (zero_le_one.trans (inverseSieveSquare_one_le (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)))
    · intro p hp _; exact inverseSieveSquare_one_le (Nat.prime_of_mem_primesLE hp)
  have hmod : (∏ p ∈ T.primesLE, v p) ≤ modulusSieveWeight b := by
    rw [show (∏ p ∈ T.primesLE, v p) = ∏ p ∈ T.primesLE with p ∣ b, inverseSieveSquare p by rw [prod_filter]]
    apply prod_le_prod_of_subset_of_one_le₀
    · intro p hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hp).1, (mem_filter.mp hp).2, hb.ne'⟩
    · intro p hp; exact zero_le_one.trans (inverseSieveSquare_one_le (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1))
    · intro p hp _; exact inverseSieveSquare_one_le (Nat.prime_of_mem_primeFactors hp)
  have hshift : (∏ p ∈ T.primesLE, w p) ≤ modulusSieveWeight s.natAbs := by
    rw [show (∏ p ∈ T.primesLE, w p) = ∏ p ∈ T.primesLE.filter (fun p : ℕ => (p : ℤ) ∣ s), inverseSieveSquare p by rw [prod_filter]]
    apply prod_le_prod_of_subset_of_one_le₀
    · intro p hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hp).1,
        Int.natCast_dvd.mp (mem_filter.mp hp).2, Int.natAbs_ne_zero.mpr hs⟩
    · intro p hp; exact zero_le_one.trans (inverseSieveSquare_one_le (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1))
    · intro p hp _; exact inverseSieveSquare_one_le (Nat.prime_of_mem_primeFactors hp)
  have hbase : (∏ p ∈ T.primesLE, (1 - 1 / (p : ℝ)) ^ 2) =
      (LambertDigits.Rates.primeEulerProduct T)⁻¹ ^ 2 := by
    simp only [LambertDigits.Rates.primeEulerProduct, ← prod_inv_distrib, inv_inv, prod_pow]
  calc
    _ = ∏ p ∈ T.primesLE,
        (if L < p ∧ ¬ p ∣ b ∧ ¬ (p : ℤ) ∣ s then 1 - 2 / (p : ℝ) else 1) := by
      rw [shiftedSievePrimes, prod_filter]
    _ ≤ ∏ p ∈ T.primesLE, ((1 - 1 / (p : ℝ)) ^ 2 * (u p * v p * w p)) := by
      apply prod_le_prod₀ _ hterm
      intro p hp
      split_ifs with hg
      · have hp4 : (4 : ℝ) < p := by exact_mod_cast (hL.trans_lt hg.1)
        exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
      · norm_num
    _ = (LambertDigits.Rates.primeEulerProduct T)⁻¹ ^ 2 *
        ((∏ p ∈ T.primesLE, u p) * (∏ p ∈ T.primesLE, v p) * ∏ p ∈ T.primesLE, w p) := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, hbase]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact mul_le_mul
        (mul_le_mul hsmall hmod (prod_nonneg (fun p hp => zero_le_one.trans (hv p (Nat.prime_of_mem_primesLE hp)))) (sq_nonneg _))
        hshift (prod_nonneg (fun p hp => zero_le_one.trans (hw p (Nat.prime_of_mem_primesLE hp))))
        (mul_nonneg (sq_nonneg _) (modulusSieveWeight_pos b).le)

/-- `lem:shifted-omega`: only the modulus correction remains
after the two powers of the logarithm have been extracted.
-/
theorem exists_shiftedSievePrimes_log_bound (L : ℕ) (hL : 4 ≤ L) (s : ℤ) (hs : s ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ T b : ℕ, 2 ≤ T → 0 < b →
      (∏ p ∈ shiftedSievePrimes L T b s, (1 - 2 / (p : ℝ))) ≤
        C * sieveWeight b / (Real.log (T : ℝ)) ^ 2 := by
  let C := 4 * (LambertDigits.Rates.primeEulerProduct L) ^ 2 * modulusSieveWeight s.natAbs
  have hC : 0 < C := by dsimp [C]; positivity [LambertDigits.Rates.primeEulerProduct_pos L, modulusSieveWeight_pos s.natAbs]
  refine ⟨C, hC, ?_⟩
  intro T b hT hb
  have hl : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  have hM : (LambertDigits.Rates.primeEulerProduct T)⁻¹ ≤ (Real.log (T : ℝ))⁻¹ :=
    by simpa only [one_div] using one_div_le_one_div_of_le hl (log_le_primeEulerProduct (by omega : 1 ≤ T))
  have h := shiftedSievePrimes_product_le L T b s hL hb hs
  have hw := modulusSieveWeight_le b
  have hb0 := (modulusSieveWeight_pos b).le
  have hs0 := (modulusSieveWeight_pos s.natAbs).le
  have hMT0 := (LambertDigits.Rates.primeEulerProduct_pos T).le
  calc
    _ ≤ (LambertDigits.Rates.primeEulerProduct T)⁻¹ ^ 2 *
      ((LambertDigits.Rates.primeEulerProduct L) ^ 2 * modulusSieveWeight b * modulusSieveWeight s.natAbs) := h
    _ ≤ (Real.log (T : ℝ))⁻¹ ^ 2 *
      ((LambertDigits.Rates.primeEulerProduct L) ^ 2 * (4 * sieveWeight b) * modulusSieveWeight s.natAbs) := by
        gcongr
    _ = C * sieveWeight b / (Real.log (T : ℝ)) ^ 2 := by dsimp [C]; ring

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.inverseSieveSquare_one_le
#print axioms LambertDigits.Primes.Shifted.inverseSieveSquare_cancel
#print axioms LambertDigits.Primes.Shifted.inverseSieveSquare_le
#print axioms LambertDigits.Primes.Shifted.modulusSieveWeight_pos
#print axioms LambertDigits.Primes.Shifted.modulusSieveWeight_le
#print axioms LambertDigits.Primes.Shifted.shiftedSievePrimes_product_le
#print axioms LambertDigits.Primes.Shifted.exists_shiftedSievePrimes_log_bound
