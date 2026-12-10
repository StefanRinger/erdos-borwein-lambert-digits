import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.Basic
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Geometric
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Intervals

/-! # Discrete box dither and its exact zeros

The box noise is uniform on `q` consecutive grid points centered at `-q/2`.
When `q s₀ = M`, its Fourier coefficient vanishes at every nonzero frequency divisible
by `s₀` with absolute value less than `M`. The stronger grid statement only
requires that the frequency be nonzero and annihilated by `q`.
-/

open Finset Complex

namespace LambertDigits.Averages

variable {M : ℕ} [NeZero M]

/-- The uniform sample indexing the discrete box noise.
-/
noncomputable def boxSample (q : ℕ) (hq : 0 < q) : Sample (Fin q) where
  s := univ
  w := fun _ => 1 / q
  w_nonneg := fun _ _ => by positivity
  sum_w := by
    have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-- Centered box points, as elements of the finite dither grid.
-/
def boxGrid (q : ℕ) (j : Fin q) : ZMod M := (j : ℕ) - (q / 2 : ℕ)

/-- Real representatives of the centered box points.
-/
noncomputable def boxReal (M q : ℕ) (j : Fin q) : ℝ := ((j : ℝ) - (q / 2 : ℕ)) / M

/-- A nontrivial character summed over one full period vanishes.
-/
theorem sum_fin_gridChar_eq_zero (q : ℕ) (a : ZMod M) (ha : a ≠ 0)
    (hqa : (q : ZMod M) * a = 0) :
    ∑ j : Fin q, ZMod.stdAddChar (a * ((j : ℕ) : ZMod M)) = 0 := by
  have hchar : ZMod.stdAddChar a ≠ (1 : ℂ) := by
    intro h
    apply ha
    exact ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm)
  have hpow (j : ℕ) : ZMod.stdAddChar (a * ((j : ℕ) : ZMod M)) = ZMod.stdAddChar a ^ j := by
    simpa only [nsmul_eq_mul, mul_comm] using (ZMod.stdAddChar (N := M)).map_nsmul_eq_pow j a
  rw [Fin.sum_univ_eq_sum_range (fun j => ZMod.stdAddChar (a * ((j : ℕ) : ZMod M))) q]
  simp_rw [hpow]
  have hperiod : ZMod.stdAddChar a ^ q = (1 : ℂ) := by
    rw [← hpow, mul_comm, hqa, AddChar.map_zero_eq_one]
  have h := geom_sum_mul (ZMod.stdAddChar a) q
  rw [hperiod, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hchar)

/-- Box Fourier coefficients vanish at nonzero frequencies annihilated by the box length.
-/
theorem boxSample_gridCharMean_eq_zero (q : ℕ) (hq : 0 < q) (a : ZMod M)
    (ha : a ≠ 0) (hqa : (q : ZMod M) * a = 0) :
    (boxSample q hq).gridCharMean (boxGrid q) a = 0 := by
  have hchar (j : Fin q) : ZMod.stdAddChar (a * boxGrid q j) =
      ZMod.stdAddChar (a * ((j : ℕ) : ZMod M)) *
        ZMod.stdAddChar (-(a * ((q / 2 : ℕ) : ZMod M))) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    dsimp only [boxGrid]
    ring
  change ∑ j : Fin q, ((1 / (q : ℝ) : ℝ) : ℂ) * ZMod.stdAddChar (a * boxGrid q j) = 0
  simp_rw [hchar]
  rw [← mul_sum, ← sum_mul, sum_fin_gridChar_eq_zero q a ha hqa, zero_mul, mul_zero]

/-- The resonant integer frequencies are exact zeros of the box dither
(Lemma and Lemma).
-/
theorem boxSample_gridCharMean_int {q s₀ : ℕ} (hq : 0 < q) (hqs : q * s₀ = M)
    (a : ℤ) (ha0 : a ≠ 0) (haM : |a| < (M : ℤ)) (hdiv : (s₀ : ℤ) ∣ a) :
    (boxSample q hq).gridCharMean (boxGrid q) (a : ZMod M) = 0 := by
  apply boxSample_gridCharMean_eq_zero q hq (a : ZMod M)
  · intro h
    exact ha0 (Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h) haM)
  · obtain ⟨b, hb⟩ := hdiv
    rw [hb, Int.cast_mul, Int.cast_natCast, ← mul_assoc, ← Nat.cast_mul, hqs,
      ZMod.natCast_self, zero_mul]

/-- The absolute distances from the midpoint of `2h` consecutive integers sum to `h²`.
-/
theorem sum_abs_sub_midpoint (h : ℕ) :
    ∑ j ∈ range (h + h), |(j : ℝ) - h| = (h : ℝ) ^ 2 := by
  rw [sum_range_add]
  have hleft : ∑ j ∈ range h, |(j : ℝ) - h| =
      (h : ℝ) * h - ∑ j ∈ range h, (j : ℝ) := by
    calc ∑ j ∈ range h, |(j : ℝ) - h|
        = ∑ j ∈ range h, ((h : ℝ) - j) := by
          refine sum_congr rfl fun j hj => ?_
          have hjh : (j : ℝ) ≤ h := by exact_mod_cast (mem_range.mp hj).le
          rw [abs_of_nonpos (sub_nonpos.mpr hjh)]
          ring
      _ = (h : ℝ) * h - ∑ j ∈ range h, (j : ℝ) := by
          rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  have hright : ∑ j ∈ range h, |((h + j : ℕ) : ℝ) - h| =
      ∑ j ∈ range h, (j : ℝ) := by
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.cast_add, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [hleft, hright]
  ring

/-- The centered discrete box has exactly the same first absolute moment as the
continuous box when its length is even.
-/
theorem boxSample_mean_abs (q : ℕ) (hq : 0 < q) (heven : Even q) :
    (boxSample q hq).mean (fun j => |boxReal M q j|) = (q : ℝ) / (4 * M) := by
  obtain ⟨h, rfl⟩ := heven
  have hhalf : (h + h) / 2 = h := by omega
  have hqr : ((h + h : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  change ∑ j : Fin (h + h), 1 / ((h + h : ℕ) : ℝ) *
    |((j : ℝ) - ((h + h) / 2 : ℕ)) / M| = _
  rw [hhalf]
  have hsum : ∑ j : Fin (h + h), 1 / ((h + h : ℕ) : ℝ) * |((j : ℝ) - h) / M| =
      (∑ j : Fin (h + h), |(j : ℝ) - h|) / (((h + h : ℕ) : ℝ) * M) := by
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    have habs : |(M : ℝ)| = (M : ℝ) := abs_of_nonneg (Nat.cast_nonneg M)
    rw [abs_div, habs]
    ring
  rw [hsum, Fin.sum_univ_eq_sum_range (fun j => |(j : ℝ) - h|) (h + h),
    sum_abs_sub_midpoint]
  field_simp
  push_cast
  ring

/-- The scaled box moment is exactly `1/4` for `q s₀ = M` and even `q`.
-/
theorem boxSample_scaled_mean_abs {q s₀ : ℕ} (hq : 0 < q) (heven : Even q)
    (hqs : q * s₀ = M) :
    (s₀ : ℝ) * (boxSample q hq).mean (fun j => |boxReal M q j|) = 1 / 4 := by
  rw [boxSample_mean_abs q hq heven]
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hqsr : (q : ℝ) * s₀ = M := by exact_mod_cast hqs
  field_simp
  nlinarith

end LambertDigits.Averages
