import LambertDigits.Primes.ShortSums.DyadicKernel
import LambertDigits.Primes.ShortSums.FejerDecay
import LambertDigits.Primes.ShortSums.DiophantineCircle

/-! # Summing the Fejér kernel along a real line

The finite dyadic decomposition connects geometric decay to the
established count of nearby integers.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

theorem sum_fejer_kernel_window {K γ : ℝ} {L : ℕ}
    (hK : 0 ≤ K) (hγ : γ ≠ 0) (hL : 1 ≤ L) :
    (∑ d ∈ integerWindow K,
      fejerKernel L (((γ * (d : ℝ)) : ℝ) : UnitAddCircle)) ≤
        8 * K + 8 / |γ| + 4 * (L : ℝ) * K * |γ| + 4 * L := by
  have hg : 0 < |γ| := abs_pos.mpr hγ
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hp : (L : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast (Nat.lt_two_pow_self : L < 2 ^ L)
  have hhigh : (1 / 2 : ℝ) < (2 : ℝ) ^ L / L := by
    apply (lt_div_iff₀ hL0).mpr
    nlinarith
  have hcount (δ : ℝ) (hδ : 0 < δ) :
      (((integerWindow K).filter (fun d : ℤ =>
        ‖((γ * (d : ℝ) : ℝ) : UnitAddCircle)‖ < δ)).card : ℝ) ≤
          (4 * K + 4 / |γ|) * δ + (2 * K * |γ| + 2) := by
    have h := card_circle_norm_lt_le hK hγ hδ
    convert h using 1 <;> ring
  have h := dyadic_kernel_sum hL0 (by positivity : 0 ≤ 4 * K + 4 / |γ|)
    (by positivity : 0 ≤ 2 * K * |γ| + 2)
    (integerWindow K)
    (fun d : ℤ => ‖((γ * (d : ℝ) : ℝ) : UnitAddCircle)‖)
    (fun d : ℤ => fejerKernel L (((γ * (d : ℝ)) : ℝ) : UnitAddCircle))
    (fun d _ => fejer_kernel_le L _)
    (fun d _ hd => fejer_kernel_le_inv_sq hL _ hd)
    hcount L (fun d _ => (show ‖((γ * (d : ℝ) : ℝ) : UnitAddCircle)‖ ≤ (1 / 2 : ℝ) by
      simpa only [abs_one] using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero).trans_lt hhigh)
  convert h using 1 <;> ring

theorem sum_fejer_kernel_trivial {K γ : ℝ} {L : ℕ} (hK : 0 ≤ K) :
    (∑ d ∈ integerWindow K,
      fejerKernel L (((γ * (d : ℝ)) : ℝ) : UnitAddCircle)) ≤
        (2 * K + 1) * L := by
  calc
    _ ≤ ∑ _d ∈ integerWindow K, (L : ℝ) := sum_le_sum fun d _ => fejer_kernel_le L _
    _ = ((integerWindow K).card : ℝ) * L := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_integer_window_le hK) (Nat.cast_nonneg _)

theorem sum_fejer_kernel_le_scaled {K D γ : ℝ} {L : ℕ}
    (hK : 0 ≤ K) (hKD : K ≤ D) (hγ : γ ≠ 0) (hL : 1 ≤ L) :
    (∑ d ∈ integerWindow K,
      fejerKernel L (((γ * (d : ℝ)) : ℝ) : UnitAddCircle)) ≤
        16 * (L : ℝ) * (D / L + D * |γ| + 1 / ((L : ℝ) * |γ|) + 1) := by
  have hg : 0 < |γ| := abs_pos.mpr hγ
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hD : 0 ≤ D := hK.trans hKD
  have hbase := sum_fejer_kernel_window hK hγ hL
  have hmon := mul_le_mul_of_nonneg_left hKD
    (by positivity : 0 ≤ 4 * (L : ℝ) * |γ|)
  have hid : 16 * (L : ℝ) * (D / L + D * |γ| + 1 / ((L : ℝ) * |γ|) + 1) =
      16 * D + 16 * (L : ℝ) * D * |γ| + 16 / |γ| + 16 * L := by
    field_simp
  rw [hid]
  have hmul : 0 ≤ (L : ℝ) * D * |γ| := by positivity
  have hinv : 0 ≤ 1 / |γ| := by positivity
  simp only [div_eq_mul_inv] at hbase hinv ⊢
  nlinarith

#print axioms sum_fejer_kernel_window

end LambertDigits.Primes.ShortSums
