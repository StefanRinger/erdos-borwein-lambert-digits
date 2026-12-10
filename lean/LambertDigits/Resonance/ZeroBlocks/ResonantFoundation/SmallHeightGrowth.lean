import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallHeightMean

/-!
# From a real exponential profile bound to one uniform height constant

The integer power-majorant parameter is constructed once from the fixed
profile bound. It is independent of T, the modulus, and every cap.
-/

open Finset

namespace LambertDigits.Digits.Foundation.Resonant

theorem exists_integer_power_majorant (G : ℕ → ℕ) (c : ℕ) (hc : 2 ≤ c)
    {C A : ℝ} (hA : 0 ≤ A)
    (hG : ∀ v, 2 ≤ v → (G v : ℝ) ≤ C * A ^ v) :
    ∃ K : ℕ, ∀ v, 2 ≤ v → G v ≤ c ^ (K * v) := by
  obtain ⟨D, hD⟩ := exists_nat_gt (max C A + 1)
  have hCD : C ≤ (D : ℝ) := by have h := le_max_left C A; linarith
  have hAD : A ≤ (D : ℝ) := by have h := le_max_right C A; linarith
  refine ⟨2 * Nat.clog c D, ?_⟩
  intro v hv
  have hGD : G v ≤ D ^ (v + 1) := by
    have hh : (G v : ℝ) ≤ (D : ℝ) ^ (v + 1) := by
      calc
        _ ≤ C * A ^ v := hG v hv
        _ ≤ (D : ℝ) * (D : ℝ) ^ v :=
          mul_le_mul hCD (pow_le_pow_left₀ hA hAD v) (pow_nonneg hA v) (Nat.cast_nonneg D)
        _ = _ := by rw [pow_succ]; ring
    exact_mod_cast hh
  have hDpow := Nat.le_pow_clog (by omega : 1 < c) D
  have hexp : Nat.clog c D * (v + 1) ≤ (2 * Nat.clog c D) * v := by
    have h := Nat.mul_le_mul_left (Nat.clog c D) (show v + 1 ≤ 2 * v by omega)
    nlinarith
  calc
    G v ≤ D ^ (v + 1) := hGD
    _ ≤ (c ^ Nat.clog c D) ^ (v + 1) := Nat.pow_le_pow_left hDpow _
    _ = c ^ (Nat.clog c D * (v + 1)) := by rw [pow_mul]
    _ ≤ c ^ ((2 * Nat.clog c D) * v) := Nat.pow_le_pow_right (by omega) hexp

theorem exists_uniform_capped_height_mean_bound (G : ℕ → ℕ) (c : ℕ) (hc : 2 ≤ c)
    {C A : ℝ} (hA : 0 ≤ A)
    (hG : ∀ v, 2 ≤ v → (G v : ℝ) ≤ C * A ^ v) :
    ∃ K : ℕ, ∀ T Q : ℕ, ∀ e : ℕ → ℕ, 0 < Q → SmallPrimeModulus T e Q →
      (1 / (Q : ℝ)) * (∑ a ∈ range Q, (cappedSmallHeight G c T e a : ℝ)) ≤ 3 * K := by
  obtain ⟨K, hK⟩ := exists_integer_power_majorant G c hc hA hG
  exact ⟨K, fun T Q e hQpos hQ => mean_cappedSmallHeight_le G c K (by omega) hK hQpos hQ⟩

theorem mean_cappedSmallHeight_shift_le (G : ℕ → ℕ) (c K : ℕ)
    {T Q : ℕ} {e : ℕ → ℕ} (hc : 1 ≤ c)
    (hG : ∀ v, 2 ≤ v → G v ≤ c ^ (K * v))
    (hQpos : 0 < Q) (hQ : SmallPrimeModulus T e Q) (j : ℕ) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, (cappedSmallHeight G c T e (a + j) : ℝ)) ≤ 3 * K := by
  rw [sum_periodic_block Q (fun a => (cappedSmallHeight G c T e a : ℝ))
    (fun a => congrArg Nat.cast (cappedSmallHeight_periodic G c hQ a)) j]
  exact mean_cappedSmallHeight_le G c K hc hG hQpos hQ

end LambertDigits.Digits.Foundation.Resonant
