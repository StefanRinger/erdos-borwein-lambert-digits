import LambertDigits.Divisors.PartialUnitMean
import LambertDigits.Divisors.UnitTail

/-! # Uniform tails under a fixed finite unit condition

The constants do not depend on the conditioning modulus, which permits
the two successive limits in `thm:pisot-large-divisors`.
-/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Divisors

/-- The centre costs b; every nonzero shift costs only its absolute value. -/
theorem partial_units_shift_probability_sharp {a P Q : ℕ} [NeZero P] [NeZero Q]
    (hPQ : P ∣ Q) (ha : 0 < a) (haQ : a ∣ Q) {b : ℕ} (hb : 0 < b) (h : ℤ) :
    LambertDigits.Thin.finiteMean (partialUnitSample hPQ) (fun z =>
      if a ∣ ((b : ZMod Q) * z + (h : ZMod Q)).val then 1 else 0) ≤
        (if h = 0 then (b : ℝ) else (h.natAbs : ℝ)) *
          LambertDigits.Thin.smallPrimeWeight Q a / (a : ℝ) := by
  by_cases hh : h = 0
  · subst h
    have hg : Nat.gcd a b ≤ b := Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)
    have hbnd := partial_units_affine_probability_le hPQ ha haQ b 0
    simp only [ite_eq_left]
    exact hbnd.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hg)
        (zero_le_one.trans (LambertDigits.Thin.one_le_smallPrimeWeight Q a))) (Nat.cast_nonneg a))
  · simpa only [ite_eq_right hh] using
      partial_units_nonzero_shift_probability_le hPQ ha haQ b hh

/-- `eq:pisot-unit-tail`: discarded divisors have a uniform fractional
moment under every fixed finite unit condition, with the exact shift factor. -/
theorem partial_units_residueTail_moment_bound {c : ℕ → ℤ} {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hc : HasLargeDivisorMoment c α)
    (hS : LambertDigits.Thin.HasSparseSupport (Function.support c)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P Q : ℕ) [NeZero P] [NeZero Q] (hPQ : P ∣ Q) (R T b : ℕ) (h : ℤ),
      1 ≤ R → 0 < b → (∀ a ∈ Ioc R T, a ∣ Q) →
      LambertDigits.Thin.finiteMean (partialUnitSample hPQ) (fun u : ZMod Q =>
        (residueTail c R T Q ((b : ZMod Q) * (u : ZMod Q) + (h : ZMod Q))) ^ (α / 4)) ≤
        C * (if h = 0 then (b : ℝ) else (h.natAbs : ℝ)) *
          (R : ℝ) ^ (-(1 : ℝ) / 2) := by
  obtain ⟨C, hC, htail⟩ := weighted_coefficient_finite_tail hα.le hc hS
  refine ⟨C, hC, ?_⟩
  intro P Q hP hQ hPQ R T b h hR hb hperiod
  have hη : 0 < α / 4 := by positivity
  have hη1 : α / 4 ≤ 1 := by linarith
  have hmean := finiteMean_residueTail_rpow_le (partialUnitSample hPQ) c R T Q
    (fun u : ZMod Q => (b : ZMod Q) * (u : ZMod Q) + (h : ZMod Q))
    hη hη1 (fun a ha =>
      partial_units_shift_probability_sharp hPQ (by have := (mem_Ioc.mp ha).1; omega)
        (hperiod a ha) hb h)
  have hsum : (∑ a ∈ Ioc R T,
        |(c a : ℝ)| ^ (α / 4) * LambertDigits.Thin.smallPrimeWeight Q a / (a : ℝ)) ≤
      C * (R : ℝ) ^ (-(1 : ℝ) / 2) := by
    have ht := htail Q (R : ℝ) (by exact_mod_cast hR)
      ((Ioc R T).filter fun a => c a ≠ 0) (fun a ha => ?_)
    · have he : (∑ a ∈ (Ioc R T).filter (fun a => c a ≠ 0),
          |(c a : ℝ)| ^ (α / 4) * LambertDigits.Thin.smallPrimeWeight Q a / (a : ℝ)) =
          ∑ a ∈ Ioc R T, |(c a : ℝ)| ^ (α / 4) * LambertDigits.Thin.smallPrimeWeight Q a / (a : ℝ) := by
        apply sum_subset (filter_subset _ _)
        intro a ha hnot
        have hc0 : c a = 0 := by
          by_contra hn
          exact hnot (mem_filter.mpr ⟨ha, hn⟩)
        simp [hc0, Real.zero_rpow hη.ne']
      rwa [he] at ht
    · obtain ⟨haRT, hca⟩ := mem_filter.mp ha
      refine ⟨hca, ?_⟩
      exact_mod_cast (mem_Ioc.mp haRT).1.le
  have hfactor : 0 ≤ (if h = 0 then (b : ℝ) else (h.natAbs : ℝ)) := by
    split_ifs <;> positivity
  exact hmean.trans ((mul_le_mul_of_nonneg_left hsum hfactor).trans_eq (by ring))

#print axioms partial_units_shift_probability_sharp
#print axioms partial_units_residueTail_moment_bound

end LambertDigits.Divisors
