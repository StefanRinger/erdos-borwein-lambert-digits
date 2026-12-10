import LambertDigits.Digits.Laws.Tail
import LambertDigits.Digits.Laws.NormalFourier
import LambertDigits.Digits.Laws.Phases

/-!
# From integer column masses to finite Fourier tests

Sources at or to the left of the initial position contribute an integer.
The next finite family of columns is retained exactly; only the right
tail is estimated. The statement holds at every integer frequency.
-/

open Finset Filter
open scoped Topology

namespace LambertDigits.Digits.Laws

noncomputable section

def binarySeries (c : ℕ → ℕ) : ℝ := ∑' n : ℕ, (c n : ℝ) / (2 : ℝ) ^ n

def binaryPrefix (c : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ n ∈ range (m + 1), c n * 2 ^ (m - n)

def finiteColumnSum (c : ℕ → ℕ) (R m : ℕ) : ℝ :=
  ∑ j : Fin R, (c (m + j.val + 1) : ℝ) / (2 : ℝ) ^ (j.val + 1)

theorem binary_scale_term_le (m n : ℕ) (hn : n ≤ m) (a : ℝ) :
    (2 : ℝ) ^ m * (a / (2 : ℝ) ^ n) = a * (2 : ℝ) ^ (m - n) := by
  have hp : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - n) * (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  rw [hp]
  field_simp

theorem binary_scale_term_shift (m n : ℕ) (a : ℝ) :
    (2 : ℝ) ^ m * (a / (2 : ℝ) ^ (m + n)) = a / (2 : ℝ) ^ n := by
  rw [pow_add]
  field_simp

theorem summable_binary_shift (c : ℕ → ℕ)
    (hs : Summable (fun n : ℕ => (c n : ℝ) / (2 : ℝ) ^ n)) (m : ℕ) :
    Summable (fun j : ℕ => (c (m + j + 1) : ℝ) / (2 : ℝ) ^ (j + 1)) := by
  have hshift := (summable_nat_add_iff (m + 1)).mpr hs
  have hmul := hshift.mul_left ((2 : ℝ) ^ m)
  apply hmul.congr
  intro j
  rw [show j + (m + 1) = m + (j + 1) by omega]
  simpa only [Nat.add_assoc] using
    binary_scale_term_shift m (j + 1) (c (m + (j + 1)) : ℝ)

/-- Exact decomposition: an integer, the first R columns, and the positive tail. -/
theorem binary_series_split (c : ℕ → ℕ)
    (hs : Summable (fun n : ℕ => (c n : ℝ) / (2 : ℝ) ^ n)) (R m : ℕ) :
    (2 : ℝ) ^ m * binarySeries c =
      (binaryPrefix c m : ℝ) + finiteColumnSum c R m +
        columnTail (fun a => (c a : ℝ)) R m := by
  have hfirst : (2 : ℝ) ^ m * binarySeries c =
      (binaryPrefix c m : ℝ) +
        ∑' j : ℕ, (c (m + j + 1) : ℝ) / (2 : ℝ) ^ (j + 1) := by
    have hsum : binarySeries c =
        (∑ n ∈ range (m + 1), (c n : ℝ) / (2 : ℝ) ^ n) +
        ∑' j : ℕ, (c (j + (m + 1)) : ℝ) / (2 : ℝ) ^ (j + (m + 1)) :=
      (hs.sum_add_tsum_nat_add (m + 1)).symm
    rw [hsum, mul_add]
    congr 1
    · rw [mul_sum]
      simp only [binaryPrefix, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      apply sum_congr rfl
      intro n hn
      exact binary_scale_term_le m n (by have := mem_range.mp hn; omega) _
    · rw [← tsum_mul_left]
      apply tsum_congr
      intro j
      rw [show j + (m + 1) = m + (j + 1) by omega]
      simpa only [Nat.add_assoc] using
        binary_scale_term_shift m (j + 1) (c (m + (j + 1)) : ℝ)
  have hsecond := (summable_binary_shift c hs m).sum_add_tsum_nat_add R
  have hsecond' : (∑' j : ℕ, (c (m + j + 1) : ℝ) / (2 : ℝ) ^ (j + 1)) =
      finiteColumnSum c R m + columnTail (fun a => (c a : ℝ)) R m := by
    rw [← hsecond]
    unfold finiteColumnSum columnTail
    rw [Fin.sum_univ_eq_sum_range (fun j => (c (m + j + 1) : ℝ) / (2 : ℝ) ^ (j + 1)) R]
    congr 1
    apply tsum_congr
    intro j
    rw [show m + (j + R) + 1 = m + R + j + 1 by omega,
      show j + R + 1 = R + j + 1 by omega]
  rw [hfirst, hsecond']
  ring

theorem phase_binary_series_split (c : ℕ → ℕ)
    (hs : Summable (fun n : ℕ => (c n : ℝ) / (2 : ℝ) ^ n)) (R m : ℕ) (k : ℤ) :
    phaseChar ((k : ℝ) * ((2 : ℝ) ^ m * binarySeries c)) =
      phaseChar ((k : ℝ) *
        (finiteColumnSum c R m + columnTail (fun a => (c a : ℝ)) R m)) := by
  rw [binary_series_split c hs R m]
  have heq : (k : ℝ) * ((binaryPrefix c m : ℝ) + finiteColumnSum c R m +
      columnTail (fun a => (c a : ℝ)) R m) =
      (k : ℝ) * (finiteColumnSum c R m + columnTail (fun a => (c a : ℝ)) R m) +
        ((k * (binaryPrefix c m : ℤ) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [heq, phaseChar_add_intCast]

/-- Pointwise Fourier error; no bound on an individual column is asserted. -/
theorem binary_fourier_error (c : ℕ → ℕ)
    (hs : Summable (fun n : ℕ => (c n : ℝ) / (2 : ℝ) ^ n)) (R m : ℕ) (k : ℤ) :
    ‖phaseChar ((k : ℝ) * ((2 : ℝ) ^ m * binarySeries c)) -
      phaseChar ((k : ℝ) * finiteColumnSum c R m)‖ ≤
      (2 * Real.pi * |(k : ℝ)|) * columnTail (fun a => (c a : ℝ)) R m := by
  rw [phase_binary_series_split c hs R m k]
  have ht := columnTail_nonneg (fun a => Nat.cast_nonneg (c a)) R m
  have h := norm_phaseChar_sub_le
    ((k : ℝ) * (finiteColumnSum c R m + columnTail (fun a => (c a : ℝ)) R m))
    ((k : ℝ) * finiteColumnSum c R m)
  have heq : (k : ℝ) * (finiteColumnSum c R m + columnTail (fun a => (c a : ℝ)) R m) -
      (k : ℝ) * finiteColumnSum c R m =
      (k : ℝ) * columnTail (fun a => (c a : ℝ)) R m := by ring
  rw [heq, abs_mul, abs_of_nonneg ht] at h
  simpa only [mul_assoc] using h

/-- The logarithmic Fourier error has an explicit bound at every N≥2. -/
theorem log_binary_fourier_error (c : ℕ → ℕ)
    (hs : Summable (fun n : ℕ => (c n : ℝ) / (2 : ℝ) ^ n))
    {D : ℝ} (hD : 0 ≤ D)
    (hp : ∀ N : ℕ, (∑ a ∈ Icc 1 N, (c a : ℝ)) ≤ D * N)
    (R N : ℕ) (hN : 2 ≤ N) (k : ℤ) :
    ‖logMean (fun m => phaseChar
        ((k : ℝ) * ((2 : ℝ) ^ m * binarySeries c))) N -
      logMean (fun m => phaseChar
        ((k : ℝ) * finiteColumnSum c R m)) N‖ ≤
      (2 * Real.pi * |(k : ℝ)| * D / (2 : ℝ) ^ R) *
        (LambertDigits.Averages.harm N + R + 2) / Real.log N := by
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  unfold logMean
  rw [← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hlog]
  apply (div_le_div_of_nonneg_right (norm_sum_le _ _) hlog.le).trans
  have hterms : (∑ m ∈ Icc 1 N,
      ‖phaseChar ((k : ℝ) * ((2 : ℝ) ^ m * binarySeries c)) /
          (m : ℂ) -
        phaseChar ((k : ℝ) * finiteColumnSum c R m) / (m : ℂ)‖) ≤
      (2 * Real.pi * |(k : ℝ)|) *
        ∑ m ∈ Icc 1 N, columnTail (fun a => (c a : ℝ)) R m / m := by
    rw [mul_sum]
    apply sum_le_sum
    intro m hm
    rw [← sub_div, norm_div, Complex.norm_natCast]
    have he := binary_fourier_error c hs R m k
    convert div_le_div_of_nonneg_right he (Nat.cast_nonneg m) using 1 <;> ring
  have ht := log_sum_columnTail_le (fun a => Nat.cast_nonneg (c a)) hD hp R N
  have hmul := mul_le_mul_of_nonneg_left ht
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi * |(k : ℝ)|)
  have hh := div_le_div_of_nonneg_right (hterms.trans hmul) hlog.le
  convert hh using 1 <;> ring

end
end LambertDigits.Digits.Laws
