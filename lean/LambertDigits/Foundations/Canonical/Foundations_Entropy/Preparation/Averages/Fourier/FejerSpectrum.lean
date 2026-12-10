import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.Fejer

/-! # Exact finite spectrum of the Fejér dither

For `M ≥ 2F`, the only Fourier frequencies are those whose centered representatives
have absolute value less than `F`. Their coefficients are exactly the triangular
weights `(1 - |a| / F)₊` from Lemma.
-/

open Finset Complex

namespace LambertDigits.Averages

variable {M : ℕ} [NeZero M]

/-- The discrete Fejér spectrum is even.
-/
theorem gridFourier_fejerWeight_neg (F : ℕ) (a : ZMod M) :
    gridFourier (fun k => (fejerWeight F k : ℂ)) (-a) =
      gridFourier (fun k => (fejerWeight F k : ℂ)) a := by
  rw [gridFourier_fejerWeight, gridFourier_fejerWeight]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h : -a + (j : ℕ) - (i : ℕ) = 0 ↔ a + (i : ℕ) - (j : ℕ) = 0 := by
    constructor <;> intro h <;> linear_combination -h
  simp only [h]

/-- An index difference has one possible second index if that index lies in the interval,
and none otherwise.
-/
theorem sum_fin_indicator_add_eq (F d : ℕ) (i : Fin F) :
    ∑ j : Fin F, (if d + (i : ℕ) = j then (1 : ℂ) else 0) =
      if d + (i : ℕ) < F then 1 else 0 := by
  by_cases h : d + (i : ℕ) < F
  · rw [if_pos h]
    let j₀ : Fin F := ⟨d + i, h⟩
    calc ∑ j : Fin F, (if d + (i : ℕ) = j then (1 : ℂ) else 0)
        = if d + (i : ℕ) = j₀ then 1 else 0 := by
          refine sum_eq_single j₀ (fun j _ hj => ?_) (fun hnot => ?_)
          · exact if_neg (fun he => hj (Fin.ext he.symm))
          · exact (hnot (mem_univ _)).elim
      _ = 1 := by simp only [j₀, if_true]
  · rw [if_neg h]
    refine sum_eq_zero fun j _ => if_neg ?_
    intro he
    exact h (he ▸ j.isLt)

/-- A nonnegative frequency with no wrap-around has triangular Fejér coefficient. Natural subtraction handles frequencies at or above `F`.
-/
theorem gridFourier_fejerWeight_nat {F d : ℕ} (hd : d + F ≤ M) :
    gridFourier (fun k : ZMod M => (fejerWeight F k : ℂ)) d = ((F - d : ℕ) : ℂ) / F := by
  rw [gridFourier_fejerWeight]
  have hcast (i j : Fin F) : (d : ZMod M) + (i : ℕ) - (j : ℕ) = 0 ↔
      d + (i : ℕ) = j := by
    rw [sub_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (by have hi := i.isLt; omega),
      Nat.mod_eq_of_lt (by have hj := j.isLt; omega)]
  simp_rw [hcast, sum_fin_indicator_add_eq]
  rw [Fin.sum_univ_eq_sum_range (fun i => if d + i < F then (1 : ℂ) else 0) F,
    ← sum_filter]
  have hfilter : (range F).filter (fun i => d + i < F) = range (F - d) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [hfilter, sum_const, card_range, nsmul_eq_mul, mul_one]

/-- Exact Fejér spectrum in centered grid coordinates. This is
`(1 - |a|/F)₊`; the natural subtraction makes the cutoff explicit.
-/
theorem gridFourier_fejerWeight_centered {F : ℕ} (hFM : 2 * F ≤ M) (a : ZMod M) :
    gridFourier (fun k => (fejerWeight F k : ℂ)) a =
      ((F - a.valMinAbs.natAbs : ℕ) : ℂ) / F := by
  have ha := a.natAbs_valMinAbs_le
  have h := gridFourier_fejerWeight_nat (M := M) (F := F)
    (d := a.valMinAbs.natAbs) (by omega)
  rw [ZMod.natCast_natAbs_valMinAbs] at h
  split_ifs at h with hsign
  · exact h
  · rwa [gridFourier_fejerWeight_neg] at h

/-- Frequencies outside the finite Fejér box vanish exactly.
-/
theorem gridFourier_fejerWeight_eq_zero {F : ℕ} (hFM : 2 * F ≤ M) (a : ZMod M)
    (ha : F ≤ a.valMinAbs.natAbs) :
    gridFourier (fun k => (fejerWeight F k : ℂ)) a = 0 := by
  rw [gridFourier_fejerWeight_centered hFM, Nat.sub_eq_zero_of_le ha, Nat.cast_zero, zero_div]

/-- The Fejér sample has the triangular spectrum in the sample convention.
-/
theorem fejerSample_gridCharMean {F : ℕ} (hF : 0 < F) (hFM : 2 * F ≤ M) (a : ZMod M) :
    (fejerSample hF (by omega : F ≤ M)).gridCharMean id a =
      ((F - a.valMinAbs.natAbs : ℕ) : ℂ) / F := by
  have h := gridFourier_fejerWeight_centered hFM a
  simpa only [Sample.gridCharMean, fejerSample, id_eq, gridFourier, mul_comm] using h

end LambertDigits.Averages
