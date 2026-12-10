import LambertDigits.Primes.ShortSums.IntegerIntervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-! # Finite counting of proximity to integers for the Korobov reduction -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Primes.ShortSums

/-- Integers d in the real window whose γ-multiple approaches
an integer to within strictly less than δ. -/
def integerProximity (K γ δ : ℝ) : Finset ℤ :=
  (integerWindow K).filter (fun d => ∃ m : ℤ, |(d : ℝ) * γ - (m : ℝ)| < δ)

theorem card_integer_proximity_trivial {K γ δ : ℝ} (hK : 0 ≤ K) :
    ((integerProximity K γ δ).card : ℝ) ≤ 2 * K + 1 := by
  have hcard : (integerProximity K γ δ).card ≤ (integerWindow K).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  exact (by exact_mod_cast hcard : ((integerProximity K γ δ).card : ℝ) ≤
    ((integerWindow K).card : ℝ)).trans (card_integer_window_le hK)

theorem integer_proximity_subset_bi_union {K γ δ : ℝ} (hγ : 0 < γ) :
    integerProximity K γ δ ⊆ (integerWindow (K * γ + δ)).biUnion
      (fun m => integerInterval (((m : ℝ) - δ) / γ) (((m : ℝ) + δ) / γ)) := by
  intro d hd
  obtain ⟨hd, m, hm⟩ := Finset.mem_filter.mp hd
  have hdabs := abs_le.mp (mem_integer_window.mp hd)
  have hmabs := abs_lt.mp hm
  have hdlo := mul_le_mul_of_nonneg_right hdabs.1 hγ.le
  have hdhi := mul_le_mul_of_nonneg_right hdabs.2 hγ.le
  apply Finset.mem_biUnion.mpr
  refine ⟨m, ?_, ?_⟩
  · apply mem_integer_window.mpr
    apply abs_le.mpr
    constructor <;> nlinarith
  · apply mem_integer_interval.mpr
    constructor
    · apply (div_le_iff₀ hγ).mpr
      linarith
    · apply (le_div_iff₀ hγ).mpr
      linarith

theorem card_proximity_fiber_le {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 ≤ δ) (m : ℤ) :
    ((integerInterval (((m : ℝ) - δ) / γ) (((m : ℝ) + δ) / γ)).card : ℝ) ≤
      2 * δ / γ + 1 := by
  have h := card_integer_interval_le
    (a := ((m : ℝ) - δ) / γ) (b := ((m : ℝ) + δ) / γ)
    (div_le_div_of_nonneg_right (by linarith) hγ.le)
  convert h using 1 <;> ring

/-- The nontrivial small proximity parameter. Only finite unions
and integer interval lengths are counted. -/
theorem card_integer_proximity_le_of_small {K γ δ : ℝ}
    (hK : 0 ≤ K) (hγ : 0 < γ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) :
    ((integerProximity K γ δ).card : ℝ) ≤
      4 * K * δ + 2 * K * γ + 4 * δ / γ + 2 := by
  have hcover := integer_proximity_subset_bi_union (K := K) (δ := δ) hγ
  have hcardN : (integerProximity K γ δ).card ≤
      ∑ m ∈ integerWindow (K * γ + δ),
        (integerInterval (((m : ℝ) - δ) / γ) (((m : ℝ) + δ) / γ)).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hcardR : ((integerProximity K γ δ).card : ℝ) ≤
      ∑ m ∈ integerWindow (K * γ + δ),
        ((integerInterval (((m : ℝ) - δ) / γ) (((m : ℝ) + δ) / γ)).card : ℝ) := by
    exact_mod_cast hcardN
  have hw : ((integerWindow (K * γ + δ)).card : ℝ) ≤ 2 * K * γ + 2 := by
    have h := card_integer_window_le (K := K * γ + δ) (by positivity)
    linarith
  calc
    ((integerProximity K γ δ).card : ℝ)
      ≤ ∑ m ∈ integerWindow (K * γ + δ),
        ((integerInterval (((m : ℝ) - δ) / γ) (((m : ℝ) + δ) / γ)).card : ℝ) := hcardR
    _ ≤ ∑ _m ∈ integerWindow (K * γ + δ), (2 * δ / γ + 1) :=
      Finset.sum_le_sum (fun m _ => card_proximity_fiber_le hγ hδ.le m)
    _ = ((integerWindow (K * γ + δ)).card : ℝ) * (2 * δ / γ + 1) := by simp
    _ ≤ (2 * K * γ + 2) * (2 * δ / γ + 1) :=
      mul_le_mul_of_nonneg_right hw (by positivity)
    _ = 4 * K * δ + 2 * K * γ + 4 * δ / γ + 2 := by
      field_simp
      ring

/-- Ford-type counting for all positive proximity parameters,
including the range δ≥1/2 needed for dyadic Fourier majorants. -/
theorem card_integer_proximity_le {K γ δ : ℝ}
    (hK : 0 ≤ K) (hγ : 0 < γ) (hδ : 0 < δ) :
    ((integerProximity K γ δ).card : ℝ) ≤
      4 * K * δ + 2 * K * γ + 4 * δ / γ + 2 := by
  by_cases hsmall : δ ≤ 1 / 2
  · exact card_integer_proximity_le_of_small hK hγ hδ hsmall
  · have hδlo : 1 / 2 ≤ δ := le_of_lt (lt_of_not_ge hsmall)
    have hprod : 2 * K ≤ 4 * K * δ := by
      nlinarith [mul_nonneg hK (show 0 ≤ 2 * δ - 1 by linarith)]
    have hp : 0 ≤ K * γ := mul_nonneg hK hγ.le
    have hd : 0 ≤ δ / γ := div_nonneg hδ.le hγ.le
    refine (card_integer_proximity_trivial hK).trans ?_
    have hp' : 0 ≤ 2 * K * γ := by positivity
    have hd' : 0 ≤ 4 * δ / γ := by positivity
    linarith

theorem integer_proximity_neg (K γ δ : ℝ) :
    integerProximity K (-γ) δ = integerProximity K γ δ := by
  ext d
  simp only [integerProximity, Finset.mem_filter]
  constructor
  · rintro ⟨hd, m, hm⟩
    refine ⟨hd, -m, ?_⟩
    have hid : (d : ℝ) * γ - ((-m : ℤ) : ℝ) =
        -((d : ℝ) * (-γ) - (m : ℝ)) := by push_cast; ring
    rw [hid, abs_neg]
    exact hm
  · rintro ⟨hd, m, hm⟩
    refine ⟨hd, -m, ?_⟩
    have hid : (d : ℝ) * (-γ) - ((-m : ℤ) : ℝ) =
        -((d : ℝ) * γ - (m : ℝ)) := by push_cast; ring
    rw [hid, abs_neg]
    exact hm

theorem card_integer_proximity_le_abs {K γ δ : ℝ}
    (hK : 0 ≤ K) (hγ : γ ≠ 0) (hδ : 0 < δ) :
    ((integerProximity K γ δ).card : ℝ) ≤
      4 * K * δ + 2 * K * |γ| + 4 * δ / |γ| + 2 := by
  rcases hγ.lt_or_gt with hneg | hpos
  · have h := card_integer_proximity_le hK (neg_pos.mpr hneg) hδ
    simpa only [integer_proximity_neg, abs_of_neg hneg] using h
  · simpa only [abs_of_pos hpos] using card_integer_proximity_le hK hpos hδ

#print axioms integer_proximity_subset_bi_union
#print axioms card_integer_proximity_le
#print axioms card_integer_proximity_le_abs

end LambertDigits.Primes.ShortSums
