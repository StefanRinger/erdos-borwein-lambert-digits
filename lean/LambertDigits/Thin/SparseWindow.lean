import LambertDigits.Thin.Comparison
import LambertDigits.Thin.Configuration
import LambertDigits.Thin.SparseParameter

/-!
# The contradiction follows outside the three events

The actual infinite comparison sum is decomposed here. A finite window
comparison alone is insufficient: the geometric remainder with +2 in the
endpoint is explicitly estimated.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical LambertDigits.Averages

theorem comparison_remainder_le {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : IsThin c) (N N' : ℕ) {j J : ℕ} (hjJ : j ≤ J)
    (hzero : ∀ i : ℕ, 1 ≤ i → i ≤ J → i ≠ j →
      LambertDigits.Pisot.Geometry.fullDivisorSum c (N + i) = LambertDigits.Pisot.Geometry.fullDivisorSum c (N' + i)) :
    (∑' i : ℕ, if i + 1 = j then 0 else
      |((LambertDigits.Pisot.Geometry.fullDivisorSum c (N + (i + 1)) -
        LambertDigits.Pisot.Geometry.fullDivisorSum c (N' + (i + 1)) : ℤ) : ℝ)| / (B : ℝ) ^ (i + 1)) ≤
      (reciprocalCoeffMass c * ((N + J : ℕ) + 2) +
        reciprocalCoeffMass c * ((N' + J : ℕ) + 2)) / (B : ℝ) ^ J := by
  let δ : ℕ → ℤ := fun i =>
    LambertDigits.Pisot.Geometry.fullDivisorSum c (N + i) - LambertDigits.Pisot.Geometry.fullDivisorSum c (N' + i)
  let g : ℕ → ℝ := fun i => if i + 1 = j then 0 else |(δ (i + 1) : ℝ)| / (B : ℝ) ^ (i + 1)
  have hs : Summable (fun i : ℕ => (δ (i + 1) : ℝ) / (B : ℝ) ^ (i + 1)) := by
    simpa only [δ, Int.cast_sub, sub_div, Nat.add_assoc] using
      (summable_windowSeries hB hc N).sub (summable_windowSeries hB hc N')
  have hg : Summable g := by
    apply hs.norm.of_nonneg_of_le
    · intro i
      dsimp [g]
      split_ifs <;> positivity
    · intro i
      dsimp [g]
      split_ifs
      · exact norm_nonneg ((δ (i + 1) : ℝ) / (B : ℝ) ^ (i + 1))
      · simp only [Real.norm_eq_abs, abs_div, abs_pow,
          abs_of_nonneg (Nat.cast_nonneg B : (0 : ℝ) ≤ B), le_refl]
  have hfin : ∑ i ∈ range J, g i = 0 := by
    apply sum_eq_zero
    intro i hi
    dsimp [g]
    by_cases hij : i + 1 = j
    · simp only [if_pos hij]
    · rw [if_neg hij]
      have he := hzero (i + 1) (by omega) (by have := mem_range.mp hi; omega) hij
      simp only [δ, he, sub_self, Int.cast_zero, abs_zero, zero_div]
  have hsplit := hg.sum_add_tsum_nat_add J
  rw [hfin, zero_add] at hsplit
  have hsum₁ := summable_abs_windowSeries hB hc (N + J)
  have hsum₂ := summable_abs_windowSeries hB hc (N' + J)
  have hmajor : Summable (fun k : ℕ =>
      (|(LambertDigits.Pisot.Geometry.fullDivisorSum c (N + J + k + 1) : ℝ)| /
          (B : ℝ) ^ (k + 1) +
        |(LambertDigits.Pisot.Geometry.fullDivisorSum c (N' + J + k + 1) : ℝ)| /
          (B : ℝ) ^ (k + 1)) / (B : ℝ) ^ J) := (hsum₁.add hsum₂).div_const _
  have htail : Summable (fun k : ℕ => g (k + J)) := hg.comp_injective (add_left_injective J)
  change (∑' i : ℕ, g i) ≤ _
  rw [← hsplit]
  calc
    _ ≤ ∑' k : ℕ,
        (|(LambertDigits.Pisot.Geometry.fullDivisorSum c (N + J + k + 1) : ℝ)| / (B : ℝ) ^ (k + 1) +
        |(LambertDigits.Pisot.Geometry.fullDivisorSum c (N' + J + k + 1) : ℝ)| / (B : ℝ) ^ (k + 1)) /
          (B : ℝ) ^ J := by
      apply htail.tsum_le_tsum _ hmajor
      intro k
      have hne : k + J + 1 ≠ j := by omega
      simp only [g, if_neg hne, δ, Int.cast_sub]
      have hab : |(LambertDigits.Pisot.Geometry.fullDivisorSum c (N + J + k + 1) : ℝ) -
          (LambertDigits.Pisot.Geometry.fullDivisorSum c (N' + J + k + 1) : ℝ)| ≤
          |(LambertDigits.Pisot.Geometry.fullDivisorSum c (N + J + k + 1) : ℝ)| +
            |(LambertDigits.Pisot.Geometry.fullDivisorSum c (N' + J + k + 1) : ℝ)| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le
          (LambertDigits.Pisot.Geometry.fullDivisorSum c (N + J + k + 1) : ℝ)
          (LambertDigits.Pisot.Geometry.fullDivisorSum c (N' + J + k + 1) : ℝ)
      rw [show N + (k + J + 1) = N + J + k + 1 by omega,
        show N' + (k + J + 1) = N' + J + k + 1 by omega,
        show k + J + 1 = J + (k + 1) by omega, pow_add]
      calc
        _ ≤ (|(LambertDigits.Pisot.Geometry.fullDivisorSum c (N + J + k + 1) : ℝ)| +
              |(LambertDigits.Pisot.Geometry.fullDivisorSum c (N' + J + k + 1) : ℝ)|) /
            ((B : ℝ) ^ J * (B : ℝ) ^ (k + 1)) :=
          div_le_div_of_nonneg_right hab (by positivity)
        _ = _ := by ring
    _ = ((∑' k : ℕ, |(LambertDigits.Pisot.Geometry.fullDivisorSum c (N + J + k + 1) : ℝ)| / (B : ℝ) ^ (k + 1)) +
        (∑' k : ℕ, |(LambertDigits.Pisot.Geometry.fullDivisorSum c (N' + J + k + 1) : ℝ)| / (B : ℝ) ^ (k + 1))) /
          (B : ℝ) ^ J := by rw [tsum_div_const, hsum₁.tsum_add hsum₂]
    _ ≤ _ := div_le_div_of_nonneg_right
      (add_le_add (abs_window_sum_le hB hc (N + J)) (abs_window_sum_le hB hc (N' + J)))
      (by positivity)

/-- The actual geometric conclusion of Lemma for a good choice.
-/
theorem sparse_window_forces_zero {B q : ℕ} (hB : 2 ≤ B) (hq : 1 ≤ q)
    {c : ℕ → ℤ} (hc : IsThin c) (r : ℤ)
    (hx : lambertSeries B c = (r : ℝ) / q)
    {N N' b X L₁ L₂ : ℕ} (hb : 1 ≤ b)
    (hN : L₁ + 1 ≤ N) (hN' : L₁ + 1 ≤ N') (hNX : N ≤ X) (hN'X : N' ≤ X)
    (hfirst : 2 * (q : ℝ) * reciprocalCoeffMass c * b < (B : ℝ) ^ (L₁ + 1))
    (hsecond : 2 * (q : ℝ) * reciprocalCoeffMass c * ((X : ℝ) + L₂ + 2) < (B : ℝ) ^ L₂)
    (hcenter : LambertDigits.Pisot.Geometry.fullDivisorSum c N - LambertDigits.Pisot.Geometry.fullDivisorSum c N' = c b)
    (hzero : ∀ i : ℕ, 1 ≤ i → i ≤ L₁ + L₂ + 1 → i ≠ L₁ + 1 →
      LambertDigits.Pisot.Geometry.fullDivisorSum c (N - L₁ - 1 + i) =
        LambertDigits.Pisot.Geometry.fullDivisorSum c (N' - L₁ - 1 + i)) : c b = 0 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hbase : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hidx : N - L₁ - 1 + (L₁ + 1) = N := by omega
  have hidx' : N' - L₁ - 1 + (L₁ + 1) = N' := by omega
  have hcent : |((LambertDigits.Pisot.Geometry.fullDivisorSum c (N - L₁ - 1 + (L₁ + 1)) -
      LambertDigits.Pisot.Geometry.fullDivisorSum c (N' - L₁ - 1 + (L₁ + 1)) : ℤ) : ℝ)| <
      (B : ℝ) ^ (L₁ + 1) / (2 * (q : ℝ)) := by
    rw [hidx, hidx', hcenter]
    apply (abs_coefficient_le_mass_mul hc hb).trans_lt
    apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * q)).mpr
    nlinarith [hfirst]
  have hrem := comparison_remainder_le hB hc (N - L₁ - 1) (N' - L₁ - 1)
    (j := L₁ + 1) (J := L₁ + L₂ + 1) (by omega) hzero
  have he₁ : N - L₁ - 1 + (L₁ + L₂ + 1) = N + L₂ := by omega
  have he₂ : N' - L₁ - 1 + (L₁ + L₂ + 1) = N' + L₂ := by omega
  rw [he₁, he₂] at hrem
  have htop : reciprocalCoeffMass c * ((N + L₂ : ℕ) + 2) +
      reciprocalCoeffMass c * ((N' + L₂ : ℕ) + 2) ≤
        2 * reciprocalCoeffMass c * ((X : ℝ) + L₂ + 2) := by
    have h₁ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hNX : (N : ℝ) ≤ X)
      (reciprocalCoeffMass_nonneg c)
    have h₂ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hN'X : (N' : ℝ) ≤ X)
      (reciprocalCoeffMass_nonneg c)
    push_cast
    nlinarith
  have hstrict : 2 * reciprocalCoeffMass c * ((X : ℝ) + L₂ + 2) /
      (B : ℝ) ^ (L₁ + L₂ + 1) < 1 / (B : ℝ) ^ (L₁ + 1) / q := by
    have hh : (2 * (q : ℝ) * reciprocalCoeffMass c * ((X : ℝ) + L₂ + 2)) /
        (B : ℝ) ^ L₂ < 1 := (div_lt_one (pow_pos hbase _)).mpr hsecond
    have hd := div_lt_div_of_pos_right hh (mul_pos (pow_pos hbase (L₁ + 1)) hqR)
    calc
      _ = (2 * (q : ℝ) * reciprocalCoeffMass c * ((X : ℝ) + L₂ + 2)) /
          (B : ℝ) ^ L₂ / ((B : ℝ) ^ (L₁ + 1) * q) := by
        rw [show L₁ + L₂ + 1 = (L₁ + 1) + L₂ by omega, pow_add]
        field_simp
        <;> ring
      _ < 1 / ((B : ℝ) ^ (L₁ + 1) * q) := hd
      _ = _ := by ring
  have heq := lemma_9_10 hB hq hc r hx (N - L₁ - 1) (N' - L₁ - 1)
    (by omega : 1 ≤ L₁ + 1) hcent
    ((hrem.trans (div_le_div_of_nonneg_right htop (by positivity))).trans_lt hstrict)
  rw [hidx, hidx'] at heq
  rw [← hcenter, heq, sub_self]

end LambertDigits.Thin
