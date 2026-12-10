import LambertDigits.Divisors.UnitMean
import LambertDigits.Divisors.WeightedTail
import LambertDigits.Divisors.FiniteConditionalMoment
import LambertDigits.Normality.Divergence.Converse.PeriodicMetric

/-! # Uniform fractional tails on finite unit samples

These are the finite mean estimates used to pass the trace relation to
unit samples in `thm:pisot-large-divisors`.
-/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Divisors

/-- `eq:pisot-unit-bound`: one estimate valid at the centre and at
all other shifts, uniformly in the finite residue modulus. -/
theorem finite_units_shift_probability_le {a Q : ℕ} [NeZero Q]
    (ha : 0 < a) (haQ : a ∣ Q) {b : ℕ} (hb : 0 < b) (h : ℤ) :
    LambertDigits.Thin.finiteMean univ (fun u : (ZMod Q)ˣ =>
      if a ∣ ((b : ZMod Q) * (u : ZMod Q) + (h : ZMod Q)).val then 1 else 0) ≤
        ((b : ℝ) + (h.natAbs : ℝ)) * LambertDigits.Thin.smallPrimeWeight Q a / (a : ℝ) := by
  by_cases hh : h = 0
  · subst h
    have hg : Nat.gcd a b ≤ b := Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)
    have hbnd := finite_units_affine_probability_le ha haQ b 0
    simp only [Int.natAbs_zero, Nat.cast_zero, add_zero]
    exact hbnd.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hg)
        (zero_le_one.trans (LambertDigits.Thin.one_le_smallPrimeWeight Q a))) (Nat.cast_nonneg a))
  · exact (finite_units_nonzero_shift_probability_le ha haQ b hh).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg b) : (h.natAbs : ℝ) ≤ (b : ℝ) + h.natAbs)
          (zero_le_one.trans (LambertDigits.Thin.one_le_smallPrimeWeight Q a))) (Nat.cast_nonneg a))

/-- The sharper version retains the shift factor alone away from zero. -/
theorem finite_units_shift_probability_sharp {a Q : ℕ} [NeZero Q]
    (ha : 0 < a) (haQ : a ∣ Q) {b : ℕ} (hb : 0 < b) (h : ℤ) :
    LambertDigits.Thin.finiteMean univ (fun u : (ZMod Q)ˣ =>
      if a ∣ ((b : ZMod Q) * (u : ZMod Q) + (h : ZMod Q)).val then 1 else 0) ≤
        (if h = 0 then (b : ℝ) else (h.natAbs : ℝ)) *
          LambertDigits.Thin.smallPrimeWeight Q a / (a : ℝ) := by
  by_cases hh : h = 0
  · subst h
    simpa only [ite_eq_left, Int.natAbs_zero, Nat.cast_zero, add_zero] using
      finite_units_shift_probability_le ha haQ hb 0
  · simpa only [ite_eq_right hh] using finite_units_nonzero_shift_probability_le ha haQ b hh

/-- A fractional power of the entire finite positive divisor tail is
bounded by the sum of the fractional coefficient indicators. -/
theorem residueTail_fractional_le (c : ℕ → ℤ) (R T Q : ℕ) (z : ZMod Q)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    (residueTail c R T Q z) ^ η ≤
      ∑ a ∈ Ioc R T, if a ∣ z.val then |(c a : ℝ)| ^ η else 0 := by
  have hh := LambertDigits.Digits.Foundation.Resonant.finite_sum_rpow_le (Ioc R T)
    (fun a => if a ∣ z.val then |(c a : ℝ)| else 0)
    (fun a => by split_ifs <;> positivity) hη hη1
  apply hh.trans_eq
  apply sum_congr rfl
  intro a ha
  split_ifs <;> simp [Real.zero_rpow hη.ne']

/-- Every single-divisor probability bound can be summed against the
exact fractional coefficient, before passing to any limit. -/
theorem finiteMean_residueTail_rpow_le
    {ι : Type*} (s : Finset ι) (c : ℕ → ℤ)
    (R T Q : ℕ) (z : ι → ZMod Q) {η K : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hprob : ∀ a ∈ Ioc R T,
      LambertDigits.Thin.finiteMean s (fun x => if a ∣ (z x).val then 1 else 0) ≤
        K * LambertDigits.Thin.smallPrimeWeight Q a / (a : ℝ)) :
    LambertDigits.Thin.finiteMean s (fun x => (residueTail c R T Q (z x)) ^ η) ≤
      K * ∑ a ∈ Ioc R T, |(c a : ℝ)| ^ η * LambertDigits.Thin.smallPrimeWeight Q a / (a : ℝ) := by
  calc
    _ ≤ LambertDigits.Thin.finiteMean s (fun x => ∑ a ∈ Ioc R T,
        if a ∣ (z x).val then |(c a : ℝ)| ^ η else 0) :=
      LambertDigits.Thin.finiteMean_mono s (fun x _ => residueTail_fractional_le c R T Q (z x) hη hη1)
    _ = ∑ a ∈ Ioc R T,
        LambertDigits.Thin.finiteMean s (fun x => if a ∣ (z x).val then |(c a : ℝ)| ^ η else 0) :=
      LambertDigits.Thin.finiteMean_sum s (Ioc R T) _
    _ ≤ ∑ a ∈ Ioc R T,
        (K * LambertDigits.Thin.smallPrimeWeight Q a / (a : ℝ)) * |(c a : ℝ)| ^ η := by
      apply sum_le_sum
      intro a ha
      have he : LambertDigits.Thin.finiteMean s (fun x => if a ∣ (z x).val then |(c a : ℝ)| ^ η else 0) =
          LambertDigits.Thin.finiteMean s (fun x => if a ∣ (z x).val then 1 else 0) * |(c a : ℝ)| ^ η := by
        rw [← LambertDigits.Thin.finiteMean_mul_const]
        apply LambertDigits.Thin.finiteMean_congr
        intro x hx
        split_ifs <;> simp
      rw [he]
      exact mul_le_mul_of_nonneg_right (hprob a ha) (Real.rpow_nonneg (abs_nonneg _) _)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a ha
      ring

/-- `eq:pisot-unit-tail`: the discarded divisor tail under every
finite full-unit law has a common fractional-moment bound. -/
theorem finite_units_residueTail_moment_bound {c : ℕ → ℤ} {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hc : HasLargeDivisorMoment c α)
    (hS : LambertDigits.Thin.HasSparseSupport (Function.support c)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ) [NeZero Q] (R T b : ℕ) (h : ℤ),
      1 ≤ R → 0 < b → (∀ a ∈ Ioc R T, a ∣ Q) →
      LambertDigits.Thin.finiteMean univ (fun u : (ZMod Q)ˣ =>
        (residueTail c R T Q ((b : ZMod Q) * (u : ZMod Q) + (h : ZMod Q))) ^ (α / 4)) ≤
        C * (if h = 0 then (b : ℝ) else (h.natAbs : ℝ)) *
          (R : ℝ) ^ (-(1 : ℝ) / 2) := by
  obtain ⟨C, hC, htail⟩ := weighted_coefficient_finite_tail hα.le hc hS
  refine ⟨C, hC, ?_⟩
  intro Q hQ R T b h hR hb hperiod
  have hη : 0 < α / 4 := by positivity
  have hη1 : α / 4 ≤ 1 := by linarith
  have hmean := finiteMean_residueTail_rpow_le univ c R T Q
    (fun u : (ZMod Q)ˣ => (b : ZMod Q) * (u : ZMod Q) + (h : ZMod Q))
    hη hη1 (fun a ha =>
      finite_units_shift_probability_sharp (by have := (mem_Ioc.mp ha).1; omega)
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

#print axioms finite_units_shift_probability_le
#print axioms finite_units_shift_probability_sharp
#print axioms residueTail_fractional_le
#print axioms finiteMean_residueTail_rpow_le
#print axioms finite_units_residueTail_moment_bound

end LambertDigits.Divisors
