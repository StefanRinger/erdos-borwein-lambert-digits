import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Lambert.DivisorTransform
import LambertDigits.Resonance.ZeroBlocks.Growth
import LambertDigits.Foundations.Canonical.Pisot_Geometry.SequencesAssembly

/-!
# The full Lambert transformation for real bases

All positive divisors, including one, are retained. The interchange is
performed only after summability is proved; no interface to an ideal
series is assumed as a separate input.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology

namespace LambertDigits.Applications.Classical

/-- Positive-index geometric series for any real base greater than one. -/
theorem hasSum_one_div_real_pow {β : ℝ} (hβ : 1 < β) :
    HasSum (fun n : ℕ => 1 / β ^ (n + 1)) (1 / (β - 1)) := by
  have hb0 : 0 < β := zero_lt_one.trans hβ
  have hi : ‖β⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb0)]
    exact inv_lt_one_of_one_lt₀ hβ
  have hden : 1 - β⁻¹ ≠ 0 := by
    intro h
    have he : β⁻¹ = 1 := by linarith
    simpa [he] using hi
  have hs := (hasSum_geometric_of_norm_lt_one hi).mul_left β⁻¹
  have heq : β⁻¹ * (1 - β⁻¹)⁻¹ = 1 / (β - 1) := by
    field_simp [hb0.ne', (sub_pos.mpr hβ).ne', hden]
    <;> ring
  rw [heq] at hs
  apply hs.congr_fun
  intro n
  simp [div_eq_mul_inv, inv_pow, pow_succ, mul_comm]

/-- A genuine row over positive multiples in a real base. -/
theorem hasSum_real_positive_multiples {β : ℝ} (hβ : 1 < β)
    {q : ℕ} (hq : 0 < q) :
    HasSum (fun n : ℕ => if q ∣ n + 1 then 1 / β ^ (n + 1) else 0)
      (1 / (β ^ q - 1)) := by
  have hs := hasSum_one_div_real_pow (one_lt_pow₀ hβ hq.ne')
  apply (LambertDigits.Averages.multipleIndex_injective hq).hasSum_iff
    (fun n hn => ?_) |>.mp
  · apply hs.congr_fun
    intro j
    simp only [Function.comp_apply, LambertDigits.Averages.multipleIndex_add_one hq,
      dvd_mul_right, if_true, pow_mul]
  · have hnd : ¬ q ∣ n + 1 := by
      rwa [← LambertDigits.Averages.mem_range_multipleIndex hq]
    simp [hnd]

def realLambertDivisorTerm (β : ℝ) (c : ℕ → ℕ) (q n : ℕ) : ℝ :=
  if q ∣ n + 1 then (c q : ℝ) / β ^ (n + 1) else 0

theorem hasSum_realLambertDivisorTerm {β : ℝ} (hβ : 1 < β)
    (c : ℕ → ℕ) (q : ℕ) :
    HasSum (realLambertDivisorTerm β c q) ((c q : ℝ) / (β ^ q - 1)) := by
  change HasSum (fun n : ℕ => if q ∣ n + 1 then (c q : ℝ) / β ^ (n + 1) else 0)
    ((c q : ℝ) / (β ^ q - 1))
  by_cases hq : q = 0
  · subst q
    simpa [realLambertDivisorTerm] using
      (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0)
  · have hs := (hasSum_real_positive_multiples hβ (Nat.pos_of_ne_zero hq)).mul_left
      (c q : ℝ)
    simpa only [realLambertDivisorTerm, mul_ite, mul_one_div, mul_zero] using hs

theorem summable_realLambertDivisorTerm {β : ℝ} (hβ : 1 < β) {c : ℕ → ℕ}
    (hc : Summable (fun q : ℕ => (c q : ℝ) / (β ^ q - 1))) :
    Summable (Function.uncurry (realLambertDivisorTerm β c)) := by
  have hn (p : ℕ × ℕ) : 0 ≤ realLambertDivisorTerm β c p.1 p.2 := by
    unfold realLambertDivisorTerm
    split_ifs <;> positivity
  apply (summable_prod_of_nonneg hn).mpr
  refine ⟨fun q => (hasSum_realLambertDivisorTerm hβ c q).summable, ?_⟩
  exact hc.congr fun q => (hasSum_realLambertDivisorTerm hβ c q).tsum_eq.symm

theorem tsum_realLambertDivisorTerm_column (β : ℝ) (c : ℕ → ℕ) (n : ℕ) :
    (∑' q : ℕ, realLambertDivisorTerm β c q n) =
      ((∑ q ∈ (n + 1).divisors, c q : ℕ) : ℝ) / β ^ (n + 1) := by
  rw [tsum_eq_sum (s := (n + 1).divisors)]
  · simp only [Nat.cast_sum, sum_div]
    apply sum_congr rfl
    intro q hq
    simp [realLambertDivisorTerm, (Nat.mem_divisors.mp hq).1]
  · intro q hq
    have hqd : ¬ q ∣ n + 1 := fun hd => hq (Nat.mem_divisors.mpr ⟨hd, by omega⟩)
    simp [realLambertDivisorTerm, hqd]

/-- The actual complete real Lambert series equals the full divisor-sum series. -/
theorem real_lambert_eq_divisor_series {β : ℝ} (hβ : 1 < β) {c : ℕ → ℕ}
    (hc : Summable (fun q : ℕ => (c q : ℝ) / (β ^ q - 1))) :
    (∑' q : ℕ, (c q : ℝ) / (β ^ q - 1)) =
      ∑' n : ℕ, ((∑ q ∈ (n + 1).divisors, c q : ℕ) : ℝ) / β ^ (n + 1) := by
  calc
    _ = ∑' q : ℕ, ∑' n : ℕ, realLambertDivisorTerm β c q n :=
      tsum_congr fun q => (hasSum_realLambertDivisorTerm hβ c q).tsum_eq.symm
    _ = ∑' n : ℕ, ∑' q : ℕ, realLambertDivisorTerm β c q n :=
      (summable_realLambertDivisorTerm hβ hc).tsum_comm.symm
    _ = _ := tsum_congr (tsum_realLambertDivisorTerm_column β c)

/-- Real-base absolute convergence for any polynomially bounded coefficient. -/
theorem summable_real_series_of_polynomial_bound {β C : ℝ} (hβ : 1 < β)
    {c : ℕ → ℝ} {e : ℕ} (hbound : ∀ n : ℕ, |c n| ≤ C * (n : ℝ) ^ e) :
    Summable (fun n : ℕ => c n / β ^ n) := by
  have hb0 : 0 < β := zero_lt_one.trans hβ
  have hi : ‖β⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb0)]
    exact inv_lt_one_of_one_lt₀ hβ
  apply ((summable_pow_mul_geometric_of_norm_lt_one e hi).mul_left C).of_norm_bounded
  intro n
  simp only [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hb0 _)]
  calc
    |c n| / β ^ n ≤ (C * (n : ℝ) ^ e) / β ^ n :=
      div_le_div_of_nonneg_right (hbound n) (pow_nonneg hb0.le _)
    _ = C * ((n : ℝ) ^ e * (β⁻¹) ^ n) := by
      rw [div_eq_mul_inv, inv_pow]
      ring

/-- Uniform denominator comparison for all positive indices. -/
theorem real_lambert_recip_le {β : ℝ} (hβ : 1 < β) {n : ℕ} (hn : 0 < n) :
    1 / (β ^ n - 1) ≤ (β / (β - 1)) / β ^ n := by
  have hb0 : 0 < β := zero_lt_one.trans hβ
  have hpow : β ≤ β ^ n := le_self_pow₀ hβ.le hn.ne'
  have hpn : 0 < β ^ n - 1 := sub_pos.mpr (one_lt_pow₀ hβ hn.ne')
  have hb1 : 0 < β - 1 := sub_pos.mpr hβ
  apply (div_le_div_iff₀ hpn (pow_pos hb0 n)).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hb1).mpr
  nlinarith

/-- A nonnegative polynomially bounded Lambert coefficient has an absolutely
convergent full real Lambert series; its zero term is automatically zero. -/
theorem summable_real_lambert_of_polynomial_bound {β C : ℝ} (hβ : 1 < β)
    (hC : 0 ≤ C) {c : ℕ → ℕ} {e : ℕ}
    (hbound : ∀ n : ℕ, 0 < n → (c n : ℝ) ≤ C * (n : ℝ) ^ e) :
    Summable (fun n : ℕ => (c n : ℝ) / (β ^ n - 1)) := by
  have hb0 : 0 < β := zero_lt_one.trans hβ
  have hi : ‖β⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb0)]
    exact inv_lt_one_of_one_lt₀ hβ
  apply ((summable_pow_mul_geometric_of_norm_lt_one e hi).mul_left
    (C * (β / (β - 1)))).of_norm_bounded
  intro n
  by_cases hn : n = 0
  · subst n
    simp only [pow_zero, sub_self, div_zero, norm_zero]
    positivity
  · have hn0 := Nat.pos_of_ne_zero hn
    have hden : 0 < β ^ n - 1 := sub_pos.mpr (one_lt_pow₀ hβ hn)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hden.le)]
    calc
      (c n : ℝ) / (β ^ n - 1) = (c n : ℝ) * (1 / (β ^ n - 1)) := by ring
      _ ≤ (C * (n : ℝ) ^ e) * ((β / (β - 1)) / β ^ n) :=
        mul_le_mul (hbound n hn0) (real_lambert_recip_le hβ hn0)
          (by positivity) (by positivity)
      _ = (C * (β / (β - 1))) * ((n : ℝ) ^ e * (β⁻¹) ^ n) := by
        rw [div_eq_mul_inv, inv_pow]
        ring

end LambertDigits.Applications.Classical

#print axioms LambertDigits.Applications.Classical.real_lambert_eq_divisor_series
#print axioms LambertDigits.Applications.Classical.summable_real_lambert_of_polynomial_bound
