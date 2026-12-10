import LambertDigits.Primes.Shifted.SmoothPart
import LambertDigits.Rates.MertensReciprocalExplicit
import LambertDigits.Rates.MertensExplicit

/-! # A reciprocal Rankin tail for complete smooth parts

The exponent in the logarithmic factor is an absolute constant. Its
precise value is immaterial for the superpolynomial logarithmic saving.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace LambertDigits.Primes.Shifted

/-- A fixed positive denominator controls every local factor used below. -/
def smoothRankinDenominator : ℝ := 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))

theorem smoothRankinDenominator_pos : 0 < smoothRankinDenominator := by
  apply sub_pos.mpr
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

/-- `lem:shifted-omega`: one absolute logarithmic exponent for the Rankin tail.
-/
def smoothRankinExponent : ℝ := Real.exp 1 / smoothRankinDenominator

theorem smoothRankinExponent_pos : 0 < smoothRankinExponent :=
  div_pos (Real.exp_pos _) smoothRankinDenominator_pos

/-- The finite Euler product for the reciprocal Rankin tilt. -/
def smoothRankinProduct (T : ℕ) (σ : ℝ) : ℝ :=
  ∏ p ∈ T.primesLE, (1 - (p : ℝ) ^ (σ - 1))⁻¹

theorem smoothRankinProduct_le {T : ℕ} (hT : 3 ≤ T) {σ : ℝ}
    (hσ0 : 0 < σ) (hσhalf : σ ≤ 1 / 2) (hσlog : σ * Real.log (T : ℝ) ≤ 1) :
    smoothRankinProduct T σ ≤
      Real.exp (96 * smoothRankinExponent) * (Real.log (T : ℝ)) ^ smoothRankinExponent := by
  have hlT : 0 < Real.log (T : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  have hlocal (p : ℕ) (hp : p ∈ T.primesLE) :
      Real.log ((1 - (p : ℝ) ^ (σ - 1))⁻¹) ≤
        smoothRankinExponent / (p : ℝ) := by
    have hpP := Nat.prime_of_mem_primesLE hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
    have hp0 : 0 < (p : ℝ) := by linarith
    have hpu0 : 0 ≤ (p : ℝ) ^ (σ - 1) := Real.rpow_nonneg hp0.le _
    have hpu : (p : ℝ) ^ (σ - 1) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      calc
        _ ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
    have hd : 0 < 1 - (p : ℝ) ^ (σ - 1) := by
      have hh := smoothRankinDenominator_pos
      unfold smoothRankinDenominator at hh
      linarith
    have hpp : (p : ℝ) ^ (σ - 1) ≤ Real.exp 1 / (p : ℝ) := by
      rw [Real.rpow_sub_one hp0.ne']
      apply div_le_div_of_nonneg_right _ hp0.le
      rw [Real.rpow_def_of_pos hp0]
      apply Real.exp_le_exp.mpr
      have hlogp : Real.log (p : ℝ) ≤ Real.log (T : ℝ) :=
        Real.log_le_log hp0 (by exact_mod_cast (Nat.le_of_mem_primesLE hp))
      nlinarith
    calc
      Real.log ((1 - (p : ℝ) ^ (σ - 1))⁻¹) ≤
          (1 - (p : ℝ) ^ (σ - 1))⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr hd)
      _ = (p : ℝ) ^ (σ - 1) / (1 - (p : ℝ) ^ (σ - 1)) := by
        field_simp; ring
      _ ≤ (p : ℝ) ^ (σ - 1) / smoothRankinDenominator := by
        apply div_le_div_of_nonneg_left hpu0 smoothRankinDenominator_pos
        unfold smoothRankinDenominator
        linarith
      _ ≤ (Real.exp 1 / (p : ℝ)) / smoothRankinDenominator :=
        div_le_div_of_nonneg_right hpp smoothRankinDenominator_pos.le
      _ = smoothRankinExponent / (p : ℝ) := by unfold smoothRankinExponent; ring
  have hprime : (∑ p ∈ T.primesLE, (1 / (p : ℝ))) ≤ Real.log (Real.log (T : ℝ)) + 96 := by
    have hh := LambertDigits.Rates.primeReciprocal_abs_sub_loglog_le
      (x := (T : ℝ)) (by exact_mod_cast hT)
    have h := (le_abs_self (LambertDigits.Arithmetic.Model.primeReciprocal (T : ℝ) -
      Real.log (Real.log (T : ℝ)))).trans hh
    simp only [LambertDigits.Arithmetic.Model.primeReciprocal, Nat.floor_natCast,
      PrimeGapNormality.Prime.mertensPrimeReciprocalSum, one_div] at h ⊢
    linarith
  have hlog : Real.log (smoothRankinProduct T σ) ≤
      smoothRankinExponent * (Real.log (Real.log (T : ℝ)) + 96) := by
    rw [smoothRankinProduct, Real.log_prod]
    · calc
        _ ≤ ∑ p ∈ T.primesLE, smoothRankinExponent / (p : ℝ) := sum_le_sum hlocal
        _ = smoothRankinExponent * ∑ p ∈ T.primesLE, 1 / (p : ℝ) := by rw [mul_sum]; congr 1; funext p; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hprime smoothRankinExponent_pos.le
    · intro p hp
      apply inv_ne_zero
      apply ne_of_gt
      apply sub_pos.mpr
      exact Real.rpow_lt_one_of_one_lt_of_neg
        (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt) (by linarith)
  calc
    smoothRankinProduct T σ ≤
        Real.exp (smoothRankinExponent * (Real.log (Real.log (T : ℝ)) + 96)) :=
      Real.le_exp_of_log_le hlog
    _ = _ := by
      rw [show smoothRankinExponent * (Real.log (Real.log (T : ℝ)) + 96) =
        96 * smoothRankinExponent + Real.log (Real.log (T : ℝ)) * smoothRankinExponent by ring,
        Real.exp_add, Real.rpow_def_of_pos hlT]

/-- Every finite reciprocal tail of smooth integers satisfies Rankin's estimate. -/
theorem smooth_reciprocal_tail_le {T : ℕ} {σ B : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B)
    (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ Nat.factoredNumbers T.primesLE)
    (hlarge : ∀ a ∈ A, B ≤ (a : ℝ)) :
    (∑ a ∈ A, 1 / (a : ℝ)) ≤ B ^ (-σ) * smoothRankinProduct T σ := by
  have hf : ∀ {p : ℕ}, p.Prime → ‖LambertDigits.Rates.natRpowHom (1 - σ) p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ) ^ (-(1 - σ))‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have he := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    hf T.primesLE
  have hfilter : {p ∈ T.primesLE | p.Prime} = T.primesLE :=
    filter_true_of_mem fun p hp => Nat.prime_of_mem_primesLE hp
  have hhas : HasSum
      (fun a : Nat.factoredNumbers T.primesLE => (a : ℝ) ^ (σ - 1))
      (smoothRankinProduct T σ) := by
    simpa only [hfilter, LambertDigits.Rates.natRpowHom, MonoidHom.coe_mk, OneHom.coe_mk,
      neg_sub, smoothRankinProduct] using he.2
  let t := A.subtype (fun a => a ∈ Nat.factoredNumbers T.primesLE)
  have hmap : t.map (Function.Embedding.subtype _) = A := subtype_map_of_mem hA
  have hs := sum_le_hasSum t (fun a _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) hhas
  have hs' : (∑ a ∈ A, (a : ℝ) ^ (σ - 1)) ≤ smoothRankinProduct T σ := by
    simpa only [← hmap, sum_map, Function.Embedding.coe_subtype] using hs
  calc
    (∑ a ∈ A, 1 / (a : ℝ)) ≤ ∑ a ∈ A, B ^ (-σ) * (a : ℝ) ^ (σ - 1) := by
      apply sum_le_sum
      intro a ha
      have ha0 : 0 < (a : ℝ) := hB.trans_le (hlarge a ha)
      rw [Real.rpow_sub_one ha0.ne', ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ ha0.le
      rw [Real.rpow_neg hB.le, ← div_eq_inv_mul]
      exact (one_le_div (Real.rpow_pos_of_pos hB _)).mpr
        (Real.rpow_le_rpow hB.le (hlarge a ha) hσ0.le)
    _ = B ^ (-σ) * ∑ a ∈ A, (a : ℝ) ^ (σ - 1) := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hs' (Real.rpow_nonneg hB.le _)

/-- `lem:shifted-omega`: the natural smoothness parameter gives
a reciprocal tail with only a fixed logarithmic loss.
-/
theorem smooth_reciprocal_tail_log_bound {T : ℕ} (hT : 3 ≤ T)
    (hlog : 2 ≤ Real.log (T : ℝ)) {B : ℝ} (hB : 0 < B)
    (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ Nat.factoredNumbers T.primesLE)
    (hlarge : ∀ a ∈ A, B ≤ (a : ℝ)) :
    (∑ a ∈ A, 1 / (a : ℝ)) ≤
      Real.exp (96 * smoothRankinExponent) * B ^ (-(Real.log (T : ℝ))⁻¹) *
        (Real.log (T : ℝ)) ^ smoothRankinExponent := by
  have hl : 0 < Real.log (T : ℝ) := by linarith
  have hs0 : 0 < (Real.log (T : ℝ))⁻¹ := inv_pos.mpr hl
  have hs : (Real.log (T : ℝ))⁻¹ ≤ 1 / 2 := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hlog
  have hh := smooth_reciprocal_tail_le hs0 (by linarith : (Real.log (T : ℝ))⁻¹ < 1)
    hB A hA hlarge
  have he := smoothRankinProduct_le hT hs0 hs (by rw [inv_mul_cancel₀ hl.ne'])
  calc
    _ ≤ B ^ (-(Real.log (T : ℝ))⁻¹) * smoothRankinProduct T ((Real.log (T : ℝ))⁻¹) := hh
    _ ≤ B ^ (-(Real.log (T : ℝ))⁻¹) *
      (Real.exp (96 * smoothRankinExponent) * (Real.log (T : ℝ)) ^ smoothRankinExponent) :=
      mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hB.le _)
    _ = _ := by ring

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.smoothRankinDenominator_pos
#print axioms LambertDigits.Primes.Shifted.smoothRankinExponent_pos
#print axioms LambertDigits.Primes.Shifted.smoothRankinProduct_le
#print axioms LambertDigits.Primes.Shifted.smooth_reciprocal_tail_le
#print axioms LambertDigits.Primes.Shifted.smooth_reciprocal_tail_log_bound
