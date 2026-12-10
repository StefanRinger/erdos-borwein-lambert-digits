import LambertDigits.Pisot.Transfer.QuadraticRecurrence
import LambertDigits.Pisot.Transfer.LambertIdentity

/-! # Convergent reciprocal identities used in Corollary

The positive-sign full U-series and the normalized even U-series for
both signs are identified with differences of literal Lambert series.
No normality or measure-theoretic assumption enters these identities.
-/

noncomputable section

namespace LambertDigits.Pisot.Transfer

def quadraticUSeries (k ε : ℤ) : ℝ :=
  ∑' n : ℕ+, 1 / (quadraticU k ε (n : ℕ) : ℝ)

def quadraticVSeries (k ε : ℤ) : ℝ :=
  ∑' n : ℕ+, 1 / (quadraticV k ε (n : ℕ) : ℝ)

def quadraticNormalizedEvenU (k ε : ℤ) : ℝ :=
  (Real.sqrt (quadraticDiscriminant k ε))⁻¹ *
    ∑' n : ℕ+, 1 / (quadraticU k ε (2 * (n : ℕ)) : ℝ)

theorem summable_erdosBorweinBeta {β : ℝ} (hβ : 1 < β) :
    Summable (fun n : ℕ+ => (1 : ℝ) / (β ^ (n : ℕ) - 1)) := by
  have hs := summable_lambert_product hβ (c := fun _ => 1) (C := 1)
    (fun n hn => by norm_num; exact_mod_cast hn)
  simp only [Int.cast_one, one_mul] at hs
  apply hs.prod.congr
  intro b
  calc
    (∑' a : ℕ+, (β⁻¹) ^ ((b : ℕ) * (a : ℕ))) =
        ∑' a : ℕ+, 1 / (β ^ (b : ℕ)) ^ (a : ℕ) := by
      apply tsum_congr
      intro a
      simp only [one_div, inv_pow, ← pow_mul]
    _ = 1 / (β ^ (b : ℕ) - 1) :=
      tsum_inv_pow_pnat (one_lt_pow₀ hβ b.pos.ne')

theorem reciprocal_quadratic_kernel {x : ℝ} (hx : 1 < x) :
    1 / (x - x⁻¹) = 1 / (x - 1) - 1 / (x ^ 2 - 1) := by
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x - 1 ≠ 0 := by linarith
  have hx2 : x ^ 2 - 1 ≠ 0 := by nlinarith
  have hi : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  have hxi : x - x⁻¹ ≠ 0 := by linarith
  field_simp
  ring

theorem quadraticU_reciprocal_positive_sign {k : ℤ} (hk : 3 ≤ k)
    {n : ℕ} (hn : 1 ≤ n) :
    1 / (quadraticU k 1 n : ℝ) =
      Real.sqrt (quadraticDiscriminant k 1) *
        (1 / (quadraticBeta k 1 ^ n - 1) -
          1 / ((quadraticBeta k 1 ^ 2) ^ n - 1)) := by
  have h : QuadraticParameters k 1 := Or.inr ⟨rfl, hk⟩
  have hβ := one_lt_quadraticBeta h
  have hconj : (k : ℝ) - quadraticBeta k 1 = (quadraticBeta k 1)⁻¹ := by
    simpa using quadratic_conjugate_eq_div hβ (quadraticBeta_root h)
  have hU := quadraticU_binet h n
  rw [hconj, inv_pow] at hU
  have hx : 1 < quadraticBeta k 1 ^ n := one_lt_pow₀ hβ (by omega)
  have hpow : (quadraticBeta k 1 ^ n) ^ 2 = (quadraticBeta k 1 ^ 2) ^ n := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm n 2]
  rw [hU]
  calc
    _ = Real.sqrt (quadraticDiscriminant k 1) *
        (1 / (quadraticBeta k 1 ^ n - (quadraticBeta k 1 ^ n)⁻¹)) := by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, one_mul]
    _ = _ := by rw [reciprocal_quadratic_kernel hx, hpow]

theorem summable_quadraticU_positive_sign {k : ℤ} (hk : 3 ≤ k) :
    Summable (fun n : ℕ+ => (1 : ℝ) / (quadraticU k 1 (n : ℕ) : ℝ)) := by
  have h : QuadraticParameters k 1 := Or.inr ⟨rfl, hk⟩
  have hβ := one_lt_quadraticBeta h
  have hs := ((summable_erdosBorweinBeta hβ).sub
    (summable_erdosBorweinBeta (one_lt_pow₀ hβ (by decide : 2 ≠ 0)))).mul_left
      (Real.sqrt (quadraticDiscriminant k 1))
  exact hs.congr (fun n => (quadraticU_reciprocal_positive_sign hk n.pos).symm)

theorem quadraticUSeries_eq_lambert_difference {k : ℤ} (hk : 3 ≤ k) :
    quadraticUSeries k 1 = Real.sqrt (quadraticDiscriminant k 1) *
      (erdosBorweinBeta (quadraticBeta k 1) -
        erdosBorweinBeta (quadraticBeta k 1 ^ 2)) := by
  have h : QuadraticParameters k 1 := Or.inr ⟨rfl, hk⟩
  have hβ := one_lt_quadraticBeta h
  unfold quadraticUSeries erdosBorweinBeta
  calc
    _ = ∑' n : ℕ+, Real.sqrt (quadraticDiscriminant k 1) *
        (1 / (quadraticBeta k 1 ^ (n : ℕ) - 1) -
          1 / ((quadraticBeta k 1 ^ 2) ^ (n : ℕ) - 1)) :=
      tsum_congr (fun n => quadraticU_reciprocal_positive_sign hk n.pos)
    _ = _ := by
      rw [tsum_mul_left, (summable_erdosBorweinBeta hβ).tsum_sub
        (summable_erdosBorweinBeta (one_lt_pow₀ hβ (by decide : 2 ≠ 0)))]

theorem quadraticU_reciprocal_even {k ε : ℤ} (h : QuadraticParameters k ε)
    {n : ℕ} (hn : 1 ≤ n) :
    1 / (quadraticU k ε (2 * n) : ℝ) =
      Real.sqrt (quadraticDiscriminant k ε) *
        (1 / ((quadraticBeta k ε ^ 2) ^ n - 1) -
          1 / (((quadraticBeta k ε ^ 2) ^ 2) ^ n - 1)) := by
  have hβ := one_lt_quadraticBeta h
  have hε : (ε : ℝ) ^ 2 = 1 := by
    rcases quadraticParameters_sign h with rfl | rfl <;> norm_num
  have hconj : ((k : ℝ) - quadraticBeta k ε) ^ (2 * n) =
      ((quadraticBeta k ε ^ 2) ^ n)⁻¹ := by
    rw [quadratic_conjugate_eq_div hβ (quadraticBeta_root h), div_pow,
      pow_mul (ε : ℝ) 2 n, hε, one_pow, one_div, pow_mul (quadraticBeta k ε) 2 n]
  have hU := quadraticU_binet h (2 * n)
  rw [hconj, pow_mul (quadraticBeta k ε) 2 n] at hU
  have hβ2 : 1 < quadraticBeta k ε ^ 2 := one_lt_pow₀ hβ (by decide)
  have hx : 1 < (quadraticBeta k ε ^ 2) ^ n := one_lt_pow₀ hβ2 (by omega)
  have hpow : ((quadraticBeta k ε ^ 2) ^ n) ^ 2 =
      ((quadraticBeta k ε ^ 2) ^ 2) ^ n := by
    simp only [← pow_mul]
    congr 1
    omega
  rw [hU]
  calc
    _ = Real.sqrt (quadraticDiscriminant k ε) *
        (1 / ((quadraticBeta k ε ^ 2) ^ n - ((quadraticBeta k ε ^ 2) ^ n)⁻¹)) := by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, one_mul]
    _ = _ := by rw [reciprocal_quadratic_kernel hx, hpow]

theorem summable_quadraticU_even {k ε : ℤ} (h : QuadraticParameters k ε) :
    Summable (fun n : ℕ+ => (1 : ℝ) / (quadraticU k ε (2 * (n : ℕ)) : ℝ)) := by
  have hβ := one_lt_pow₀ (one_lt_quadraticBeta h) (by decide : 2 ≠ 0)
  have hs := ((summable_erdosBorweinBeta hβ).sub
    (summable_erdosBorweinBeta (one_lt_pow₀ hβ (by decide : 2 ≠ 0)))).mul_left
      (Real.sqrt (quadraticDiscriminant k ε))
  exact hs.congr (fun n => (quadraticU_reciprocal_even h n.pos).symm)

theorem quadraticNormalizedEvenU_eq_lambert_difference {k ε : ℤ}
    (h : QuadraticParameters k ε) :
    quadraticNormalizedEvenU k ε = erdosBorweinBeta (quadraticBeta k ε ^ 2) -
      erdosBorweinBeta ((quadraticBeta k ε ^ 2) ^ 2) := by
  have hβ := one_lt_pow₀ (one_lt_quadraticBeta h) (by decide : 2 ≠ 0)
  have hd := five_le_quadraticDiscriminant h
  have hγ : Real.sqrt (quadraticDiscriminant k ε) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (by linarith))
  have heq : (∑' n : ℕ+, (1 : ℝ) / (quadraticU k ε (2 * (n : ℕ)) : ℝ)) =
      Real.sqrt (quadraticDiscriminant k ε) *
        (erdosBorweinBeta (quadraticBeta k ε ^ 2) -
          erdosBorweinBeta ((quadraticBeta k ε ^ 2) ^ 2)) := by
    unfold erdosBorweinBeta
    calc
      _ = ∑' n : ℕ+, Real.sqrt (quadraticDiscriminant k ε) *
          (1 / ((quadraticBeta k ε ^ 2) ^ (n : ℕ) - 1) -
            1 / (((quadraticBeta k ε ^ 2) ^ 2) ^ (n : ℕ) - 1)) :=
        tsum_congr (fun n => quadraticU_reciprocal_even h n.pos)
      _ = _ := by
        rw [tsum_mul_left, (summable_erdosBorweinBeta hβ).tsum_sub
          (summable_erdosBorweinBeta (one_lt_pow₀ hβ (by decide : 2 ≠ 0)))]
  rw [quadraticNormalizedEvenU, heq, ← mul_assoc, inv_mul_cancel₀ hγ, one_mul]

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.summable_erdosBorweinBeta
#print axioms LambertDigits.Pisot.Transfer.quadraticUSeries_eq_lambert_difference
#print axioms LambertDigits.Pisot.Transfer.summable_quadraticU_positive_sign
#print axioms LambertDigits.Pisot.Transfer.quadraticNormalizedEvenU_eq_lambert_difference
#print axioms LambertDigits.Pisot.Transfer.summable_quadraticU_even
