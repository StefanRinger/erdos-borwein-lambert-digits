import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.Buffer
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.Series

/-! # Actual exponent-grid and small-tail weight sums for Theorem

The small-tail weight retains the positive-branch condition.  Its plateau is
counted on the real arithmetic grid; the strictly positive tail exponents
inject into the positive integers.  This avoids any assumption that the
first tail exponent is a whole base step.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem lattice_window_card_le (J : Finset ℕ) (t A H : ℕ) (ht : 0 < t) :
    (((J.filter (fun j => A < t * j ∧ t * j ≤ A + H)).card : ℕ) : ℝ) ≤
      (H : ℝ) / t + 1 := by
  have hsub : J.filter (fun j => A < t * j ∧ t * j ≤ A + H) ⊆
      Ioc (A / t) ((A + H) / t) := by
    intro j hj
    have h := (mem_filter.mp hj).2
    apply mem_Ioc.mpr
    constructor
    · exact (Nat.div_lt_iff_lt_mul ht).mpr (by simpa only [Nat.mul_comm] using h.1)
    · exact (Nat.le_div_iff_mul_le ht).mpr (by simpa only [Nat.mul_comm] using h.2)
  have hquot : A / t ≤ (A + H) / t := Nat.div_le_div_right (by omega)
  have hcard := card_le_card hsub
  rw [Nat.card_Ioc] at hcard
  have hcardr :
      ((J.filter (fun j => A < t * j ∧ t * j ≤ A + H)).card : ℝ) ≤
        (((A + H) / t : ℕ) : ℝ) - ((A / t : ℕ) : ℝ) := by
    rw [← Nat.cast_sub hquot]
    exact_mod_cast hcard
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hu : (t : ℝ) * (((A + H) / t : ℕ) : ℝ) ≤ (A : ℝ) + H := by
    exact_mod_cast (show t * ((A + H) / t) ≤ A + H by
      simpa only [Nat.mul_comm] using Nat.div_mul_le_self (A + H) t)
  have hlN : A < t * (A / t + 1) := by
    have hm := Nat.mod_lt A ht
    have he := Nat.mod_add_div A t
    nlinarith
  have hl : (A : ℝ) < (t : ℝ) * (((A / t : ℕ) : ℝ) + 1) := by exact_mod_cast hlN
  have hc := mul_le_mul_of_nonneg_left hcardr ht0.le
  have hmul :
      (((J.filter (fun j => A < t * j ∧ t * j ≤ A + H)).card : ℝ) - 1) * t ≤ H := by
    nlinarith
  have hd := (le_div_iff₀ ht0).mpr hmul
  linarith

theorem bufferedHit_grid_card_le (J : Finset ℕ) (t E r K width h Δ : ℕ)
    (ht : 0 < t) :
    (((J.filter (fun j => bufferedHit (t * j) E r K width h Δ)).card : ℕ) : ℝ) ≤
      ((width + h + r * Δ : ℕ) : ℝ) / t + 1 := by
  have heq : J.filter (fun j => bufferedHit (t * j) E r K width h Δ) =
      J.filter (fun j => E + r * K < t * j ∧ t * j ≤ (E + r * K) + (width + h + r * Δ)) := by
    apply filter_congr
    intro j hj
    unfold bufferedHit
    omega
  rw [heq]
  exact lattice_window_card_le J t (E + r * K) (width + h + r * Δ) ht

theorem bufferedHit_grid_card_le_mul_width (J : Finset ℕ) (t E r K L h Δ : ℕ)
    (ht : 0 < t) :
    (((J.filter (fun j => bufferedHit (t * j) E r K (t * L) h Δ)).card : ℕ) : ℝ) ≤
      (L : ℝ) + ((h + r * Δ : ℕ) : ℝ) / t + 1 := by
  have hbound := bufferedHit_grid_card_le J t E r K (t * L) h Δ ht
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  convert hbound using 1
  push_cast
  field_simp
  ring

theorem hasSum_positive_inv_powers {c : ℝ} (hc : 1 < c) :
    HasSum (fun k : ℕ => 1 / c ^ (k + 1)) (1 / (c - 1)) := by
  have hc0 : 0 < c := by linarith
  have hh := (hasSum_geometric_of_lt_one (inv_nonneg.mpr hc0.le)
    (inv_lt_one_of_one_lt₀ hc)).mul_left c⁻¹
  convert! hh using 1
  · ext k
    simp only [pow_succ, div_eq_mul_inv, one_mul, inv_pow, mul_inv_rev]
  · have hcm : c - 1 ≠ 0 := by linarith
    field_simp

theorem lattice_positive_tail_sum_le (J : Finset ℕ) (t A : ℕ)
    {c : ℝ} (hc : 2 ≤ c) (ht : 0 < t) :
    (∑ j ∈ J.filter (fun j => A < t * j), 1 / c ^ (t * j - A)) ≤ 1 := by
  let S := J.filter (fun j => A < t * j)
  let f : ℕ → ℕ := fun j => t * j - A - 1
  have hf (j : ℕ) (hj : j ∈ S) : f j + 1 = t * j - A := by
    have h := (mem_filter.mp hj).2
    dsimp [f]
    omega
  have hinj : ∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j := by
    intro i hi j hj hij
    have hi' := hf i hi
    have hj' := hf j hj
    have hiA := (mem_filter.mp hi).2
    have hjA := (mem_filter.mp hj).2
    have hmul : t * i = t * j := by omega
    exact Nat.eq_of_mul_eq_mul_left ht hmul
  have hs := hasSum_positive_inv_powers (c := c) (by linarith)
  have hsum : (∑ j ∈ S, 1 / c ^ (t * j - A)) =
      ∑ k ∈ S.image f, 1 / c ^ (k + 1) := by
    rw [sum_image hinj]
    exact sum_congr rfl (fun j hj => by rw [hf j hj])
  change (∑ j ∈ S, 1 / c ^ (t * j - A)) ≤ 1
  rw [hsum]
  calc
    _ ≤ 1 / (c - 1) := sum_le_hasSum _ (fun k hk => by positivity) hs
    _ ≤ 1 := (div_le_one (by linarith : 0 < c - 1)).mpr (by linarith)

noncomputable def latticeSmallWeight (c : ℝ) (t A H j : ℕ) : ℝ :=
  if A < t * j then 1 / c ^ (t * j - (A + H)) else 0

theorem latticeSmallWeight_nonneg {c : ℝ} (hc : 0 ≤ c) (t A H j : ℕ) :
    0 ≤ latticeSmallWeight c t A H j := by
  unfold latticeSmallWeight
  split_ifs <;> positivity

theorem latticeSmallWeight_le_one {c : ℝ} (hc : 1 ≤ c) (t A H j : ℕ) :
    latticeSmallWeight c t A H j ≤ 1 := by
  unfold latticeSmallWeight
  split_ifs
  · exact (div_le_one (pow_pos (by linarith) _)).mpr (one_le_pow₀ hc)
  · norm_num

theorem latticeSmallWeight_split (c : ℝ) (t A H j : ℕ) :
    latticeSmallWeight c t A H j =
      (if A < t * j ∧ t * j ≤ A + H then 1 else 0) +
        (if A + H < t * j then 1 / c ^ (t * j - (A + H)) else 0) := by
  by_cases hA : A < t * j
  · by_cases hH : t * j ≤ A + H
    · simp [latticeSmallWeight, hA, hH, Nat.sub_eq_zero_of_le hH, not_lt.mpr hH]
    · simp [latticeSmallWeight, hA, hH, lt_of_not_ge hH]
  · have hH : ¬A + H < t * j := by omega
    simp [latticeSmallWeight, hA, hH]

theorem latticeSmallWeight_sum_le (J : Finset ℕ) (t A H : ℕ)
    {c : ℝ} (hc : 2 ≤ c) (ht : 0 < t) :
    (∑ j ∈ J, latticeSmallWeight c t A H j) ≤ (H : ℝ) / t + 2 := by
  simp_rw [latticeSmallWeight_split]
  rw [sum_add_distrib]
  have hplate : (∑ j ∈ J, if A < t * j ∧ t * j ≤ A + H then (1 : ℝ) else 0) =
      (J.filter (fun j => A < t * j ∧ t * j ≤ A + H)).card := by
    simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have htail : (∑ j ∈ J, if A + H < t * j then 1 / c ^ (t * j - (A + H)) else 0) ≤ 1 := by
    rw [← sum_filter]
    exact lattice_positive_tail_sum_le J t (A + H) hc ht
  rw [hplate]
  have hp := lattice_window_card_le J t A H ht
  linarith

noncomputable def aSmallTailWeight (c : ℝ) (t E r K width h Δ j : ℕ) : ℝ :=
  if E + r * K + width < t * j then
    1 / c ^ (t * j - (E + r * K + h + width + r * Δ)) else 0

theorem aSmallTailWeight_eq (c : ℝ) (t E r K width h Δ j : ℕ) :
    aSmallTailWeight c t E r K width h Δ j =
      latticeSmallWeight c t (E + r * K + width) (h + r * Δ) j := by
  unfold aSmallTailWeight latticeSmallWeight
  congr 3
  omega

theorem aSmallTailWeight_bounds {c : ℝ} (hc : 1 ≤ c) (t E r K width h Δ j : ℕ) :
    0 ≤ aSmallTailWeight c t E r K width h Δ j ∧
      aSmallTailWeight c t E r K width h Δ j ≤ 1 := by
  rw [aSmallTailWeight_eq]
  exact ⟨latticeSmallWeight_nonneg (by linarith) _ _ _ _, latticeSmallWeight_le_one hc _ _ _ _⟩

theorem aSmallTailWeight_sum_le (J : Finset ℕ) (t E r K width h Δ : ℕ)
    {c : ℝ} (hc : 2 ≤ c) (ht : 0 < t) :
    (∑ j ∈ J, aSmallTailWeight c t E r K width h Δ j) ≤
      ((h + r * Δ : ℕ) : ℝ) / t + 2 := by
  simp_rw [aSmallTailWeight_eq]
  exact latticeSmallWeight_sum_le J t (E + r * K + width) (h + r * Δ) hc ht

end LambertDigits.Digits.Foundation.Resonant
