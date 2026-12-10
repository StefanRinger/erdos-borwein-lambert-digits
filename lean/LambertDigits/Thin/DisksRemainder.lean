import LambertDigits.Thin.DisksMean
import LambertDigits.Thin.Comparison

/-! # The third error contribution in Lemma

Finite averaging is interchanged with an absolutely convergent geometric
series. The endpoint error +2 is explicitly retained.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical LambertDigits.Averages

/-- The absolute difference error beyond the chosen window. -/
def sliceTailError (B : ℕ) (c : ℕ → ℤ) (N M I : ℕ) (t : ℤ) : ℝ :=
  ∑' j : ℕ, |((LambertDigits.Pisot.Geometry.fullDivisorSum c (N + (I + j + 1)) -
      LambertDigits.Pisot.Geometry.fullDivisorSum c (N + (I + j + 1) + t.toNat * M) : ℤ) : ℝ)| /
        (B : ℝ) ^ (I + j + 1)

theorem sliceTailError_nonneg (B : ℕ) (c : ℕ → ℤ) (N M I : ℕ) (t : ℤ) :
    0 ≤ sliceTailError B c N M I t := by
  exact tsum_nonneg fun _ => div_nonneg (abs_nonneg _) (by positivity)

/-- Absolute summability of the full difference of two windows. -/
theorem summable_abs_window_difference {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : IsThin c) (N N' : ℕ) :
    Summable (fun j : ℕ => |((LambertDigits.Pisot.Geometry.fullDivisorSum c (N + (j + 1)) -
      LambertDigits.Pisot.Geometry.fullDivisorSum c (N' + (j + 1)) : ℤ) : ℝ)| / (B : ℝ) ^ (j + 1)) := by
  have hs := ((summable_windowSeries hB hc N).sub
    (summable_windowSeries hB hc N')).norm
  simpa only [Real.norm_eq_abs, ← sub_div, ← Int.cast_sub, abs_div,
    abs_pow, abs_of_nonneg (Nat.cast_nonneg B : (0 : ℝ) ≤ B), Nat.add_assoc] using hs

theorem summable_sliceTailError {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : IsThin c) (N M I : ℕ) (t : ℤ) :
    Summable (fun j : ℕ => |((LambertDigits.Pisot.Geometry.fullDivisorSum c (N + (I + j + 1)) -
      LambertDigits.Pisot.Geometry.fullDivisorSum c (N + (I + j + 1) + t.toNat * M) : ℤ) : ℝ)| /
        (B : ℝ) ^ (I + j + 1)) := by
  have hs := (summable_nat_add_iff I).mpr
    (summable_abs_window_difference hB hc N (N + t.toNat * M))
  apply hs.congr
  intro j
  simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- The mean geometric remainder series, immediately before Markov. -/
theorem sliceTailError_mean_le {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : IsThin c) {N m M I T p : ℕ}
    (hNm : N ≤ m) (hmM : m ≤ M) (hM : 1 ≤ M) (hI : 1 ≤ I)
    (hT : 128 * I ≤ T) (hp : 2 ≤ p)
    (hprefix : coefficientPrefix c (3 * T * M) ≤ (T : ℝ) / (128 * I)) :
    (∑ t ∈ nonMultipleSample p T, sliceTailError B c N M I t) /
      (nonMultipleSample p T).card ≤
        (9 * reciprocalCoeffMass c + 1) * ((m : ℝ) + I + 2) / (B : ℝ) ^ I := by
  let s := nonMultipleSample p T
  let F : ℤ → ℕ → ℝ := fun t j =>
    |((LambertDigits.Pisot.Geometry.fullDivisorSum c (N + (I + j + 1)) -
      LambertDigits.Pisot.Geometry.fullDivisorSum c (N + (I + j + 1) + t.toNat * M) : ℤ) : ℝ)| /
        (B : ℝ) ^ (I + j + 1)
  have hF (t : ℤ) : Summable (F t) := summable_sliceTailError hB hc N M I t
  have hsum : Summable (fun j => (∑ t ∈ s, F t j) / (s.card : ℝ)) :=
    (summable_sum (fun t (_ : t ∈ s) => hF t)).div_const _
  have hmajor (j : ℕ) : (∑ t ∈ s, F t j) / (s.card : ℝ) ≤
      (9 * reciprocalCoeffMass c + 1) *
        (((m : ℝ) + I + j + 1) / (B : ℝ) ^ (I + j + 1)) := by
    have h := slice_difference_mean_le_linear hc hNm hmM hM hI hT hp hprefix
      (by omega : 1 ≤ I + j + 1)
    have h' := div_le_div_of_nonneg_right h
      (show 0 ≤ (B : ℝ) ^ (I + j + 1) by positivity)
    change (∑ t ∈ s, _ / _) / (s.card : ℝ) ≤ _
    rw [← sum_div]
    simpa only [s, Nat.cast_add, Nat.cast_one, add_assoc, div_eq_mul_inv,
      mul_assoc, mul_comm, mul_left_comm] using h'
  calc
    _ = (∑' j : ℕ, ∑ t ∈ s, F t j) / (s.card : ℝ) := by
      rw [Summable.tsum_finsetSum (fun t (_ : t ∈ s) => hF t)]
      rfl
    _ = ∑' j : ℕ, (∑ t ∈ s, F t j) / (s.card : ℝ) := tsum_div_const.symm
    _ ≤ ∑' j : ℕ, (9 * reciprocalCoeffMass c + 1) *
        (((m : ℝ) + I + j + 1) / (B : ℝ) ^ (I + j + 1)) :=
      hsum.tsum_le_tsum hmajor
        ((summable_linear_tail hB m I).mul_left _)
    _ = (9 * reciprocalCoeffMass c + 1) *
        (∑' j : ℕ, ((m : ℝ) + I + j + 1) / (B : ℝ) ^ (I + j + 1)) := tsum_mul_left
    _ ≤ _ := by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left
        (tsum_linear_tail_le hB m I)
        (show 0 ≤ 9 * reciprocalCoeffMass c + 1 by nlinarith [reciprocalCoeffMass_nonneg c])

/-- The defining window endpoint absorbs the full mean remainder. -/
theorem sliceTailError_mean_le_window {B q : ℕ} (hB : 2 ≤ B) (hq : 1 ≤ q)
    {c : ℕ → ℤ} (hc : IsThin c) {N m M T p : ℕ} {Y : ℝ}
    (hNm : N ≤ m) (hmY : (m : ℝ) ≤ Y) (hmM : m ≤ M) (hM : 1 ≤ M)
    (hshort : (sliceWindowLength B q (reciprocalCoeffMass c) Y : ℝ) + 2 ≤ 2 * Y)
    (hT : 128 * sliceWindowLength B q (reciprocalCoeffMass c) Y ≤ T) (hp : 2 ≤ p)
    (hprefix : coefficientPrefix c (3 * T * M) ≤ (T : ℝ) /
      (128 * sliceWindowLength B q (reciprocalCoeffMass c) Y)) :
    (∑ t ∈ nonMultipleSample p T, sliceTailError B c N M
      (sliceWindowLength B q (reciprocalCoeffMass c) Y) t) /
        (nonMultipleSample p T).card ≤
      1 / (B : ℝ) ^ (sliceFirstIndex B q (reciprocalCoeffMass c) Y) / (16 * q) := by
  let η := reciprocalCoeffMass c
  let i₀ := sliceFirstIndex B q η Y
  let I := sliceWindowLength B q η Y
  have hspec := sliceWindowLength_spec hB q η Y
  have hi₀ := (sliceFirstIndex_spec hB q η Y).1
  have hI : 1 ≤ I := by dsimp [I, i₀] at *; omega
  have hmean := sliceTailError_mean_le hB hc hNm hmM hM hI hT hp hprefix
  have heta : 0 ≤ η := reciprocalCoeffMass_nonneg c
  have hb : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hi₀I : i₀ ≤ I := by dsimp [i₀, I] at *; omega
  have hexp : (B : ℝ) ^ I = (B : ℝ) ^ i₀ * (B : ℝ) ^ (I - i₀) := by
    rw [← pow_add, Nat.add_sub_of_le hi₀I]
  have hnum : (9 * η + 1) * ((m : ℝ) + I + 2) * (16 * q) ≤ (B : ℝ) ^ (I - i₀) := by
    have hpos : 0 ≤ (9 * η + 1) * (16 * q) := by positivity
    have hbound : (m : ℝ) + I + 2 ≤ 3 * Y := by linarith
    have hh := mul_le_mul_of_nonneg_right hbound hpos
    calc
      _ ≤ 48 * (q : ℝ) * (9 * η + 1) * Y := by nlinarith only [hh]
      _ ≤ _ := hspec.2
  calc
    _ ≤ (9 * η + 1) * ((m : ℝ) + I + 2) / (B : ℝ) ^ I := hmean
    _ ≤ _ := by
      rw [hexp]
      apply (div_le_iff₀ (mul_pos (pow_pos hb _) (pow_pos hb _))).mpr
      have heq : (1 / (B : ℝ) ^ i₀ / (16 * q)) *
          ((B : ℝ) ^ i₀ * (B : ℝ) ^ (I - i₀)) =
          (B : ℝ) ^ (I - i₀) / (16 * q) := by
        field_simp
      rw [heq]
      exact (le_div_iff₀ (show (0 : ℝ) < 16 * q by positivity)).mpr hnum

end LambertDigits.Thin
