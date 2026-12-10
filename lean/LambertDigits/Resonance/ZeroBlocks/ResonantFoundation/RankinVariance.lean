import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.RankinModel

/-!
# Elementary controls for the literal Rankin tilt

For 0≤eta≤1 and p≥2 the tilted success probability lies between 1/p and
2/3. Consequently its Bernoulli variance parameter is at least 1/(3p).
The normalizing Euler product is also bounded by its explicit exponential
sum, ready for a separate Mertens estimate.
-/

namespace LambertDigits.Digits.Foundation.Resonant

open Finset

noncomputable section

theorem inv_le_rankinTiltedProb {η : ℝ} (hη : 0 ≤ η) {p : ℕ} (hp : 2 ≤ p) :
    (p : ℝ)⁻¹ ≤ rankinTiltedProb η p := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have ha : (p : ℝ)⁻¹ ≤ (p : ℝ) ^ (η - 1) := by
    calc
      (p : ℝ)⁻¹ = (p : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hc : 0 ≤ 1 - (p : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp1)
  unfold rankinTiltedProb
  apply (le_div_iff₀ (rankinFactor_pos η hp)).mpr
  unfold rankinFactor
  nlinarith [mul_nonneg hc (sub_nonneg.mpr ha)]

theorem rankinTiltedProb_le_two_thirds {η : ℝ} (hη : η ≤ 1) {p : ℕ} (hp : 2 ≤ p) :
    rankinTiltedProb η p ≤ (2 / 3 : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have ha : (p : ℝ) ^ (η - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
  have hi : (p : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2
  unfold rankinTiltedProb
  apply (div_le_iff₀ (rankinFactor_pos η hp)).mpr
  unfold rankinFactor
  nlinarith

theorem rankinTiltedProb_variance_ge_third_inv {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {p : ℕ} (hp : 2 ≤ p) :
    (p : ℝ)⁻¹ / 3 ≤ rankinTiltedProb η p * (1 - rankinTiltedProb η p) := by
  have hl := inv_le_rankinTiltedProb hη0 hp
  have hu := rankinTiltedProb_le_two_thirds hη1 hp
  have hq := (rankinTiltedProb_mem_Ioo η hp).1.le
  nlinarith [mul_nonneg hq (sub_nonneg.mpr hu)]

theorem sum_rankinTilted_variance_ge (P : Finset ℕ) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hP : ∀ p ∈ P, 2 ≤ p) :
    (∑ p ∈ P, (p : ℝ)⁻¹) / 3 ≤
      ∑ p ∈ P, rankinTiltedProb η p * (1 - rankinTiltedProb η p) := by
  have hh := sum_le_sum (fun p hp => rankinTiltedProb_variance_ge_third_inv hη0 hη1 (hP p hp))
  simpa only [div_eq_mul_inv, ← sum_mul] using hh

theorem rankinNormalizer_le_exp_sum (P : Finset ℕ) (η : ℝ)
    (hP : ∀ p ∈ P, 2 ≤ p) :
    rankinNormalizer P η ≤
      Real.exp (∑ p ∈ P, ((p : ℝ) ^ (η - 1) - (p : ℝ)⁻¹)) := by
  calc
    rankinNormalizer P η ≤ ∏ p ∈ P, Real.exp ((p : ℝ) ^ (η - 1) - (p : ℝ)⁻¹) := by
      apply prod_le_prod₀ (fun p hp => (rankinFactor_pos η (hP p hp)).le)
      intro p hp
      have hh := Real.add_one_le_exp ((p : ℝ) ^ (η - 1) - (p : ℝ)⁻¹)
      unfold rankinFactor
      linarith
    _ = _ := (Real.exp_sum P _).symm

end
end LambertDigits.Digits.Foundation.Resonant
