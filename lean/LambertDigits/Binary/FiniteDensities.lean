import LambertDigits.Binary.FiniteEncoding
import LambertDigits.Digits.Laws.MarksDensitiesExistence

/-! # Natural frequencies of the finite local dataset

This file only adapts the existing periodic counting theorem to the actual
finite valuation labels and artificial unit codes of `LambertDigits.Binary.FiniteEncoding`.
It does not supply a hitting or correlation theorem for proxy heights.
-/

noncomputable section
open Finset Filter
open scoped Topology Classical

namespace LambertDigits.Binary.FiniteEncoding

/-- Literal natural prefix frequency on the positive integers. -/
def positiveLabelFrequency {A : Type*} (f : ℕ → A) (P : A → Prop) (N : ℕ) : ℝ :=
  (((Ioc 0 N).filter (fun n => P (f n))).card : ℝ) / N

theorem positiveLabelFrequency_eq_count {A : Type*} (f : ℕ → A)
    (P : A → Prop) (N : ℕ) :
    positiveLabelFrequency f P N = (Nat.count (fun n => P (f (n + 1))) N : ℝ) / N := by
  have hI : Ioc 0 N = Icc 1 N := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  simp only [positiveLabelFrequency, hI, LambertDigits.Digits.Laws.card_positive_filter_eq_count_shift]

/-- A function periodic on positive arguments has the literal natural
frequency of its complete positive period, for every predicate on its labels. -/
theorem positiveLabelFrequency_tendsto_of_periodic {A : Type*}
    (f : ℕ → A) (P : A → Prop) {L : ℕ} (hL : 0 < L)
    (hper : Function.Periodic (fun n => f (n + 1)) L) :
    Tendsto (positiveLabelFrequency f P) atTop
      (𝓝 (positiveLabelFrequency f P L)) := by
  have hP : Function.Periodic (fun n => P (f (n + 1))) L := by
    intro n
    exact congrArg P (hper n)
  have hh := LambertDigits.Digits.Laws.tendsto_periodic_count_frequency
    (fun n => P (f (n + 1))) hL hP
  have hfun : positiveLabelFrequency f P =
      fun N : ℕ => (Nat.count (fun n => P (f (n + 1))) N : ℝ) / N :=
    funext (positiveLabelFrequency_eq_count f P)
  rw [hfun]
  exact hh

theorem positiveLabelFrequency_nonneg {A : Type*} (f : ℕ → A)
    (P : A → Prop) (N : ℕ) : 0 ≤ positiveLabelFrequency f P N := by
  unfold positiveLabelFrequency
  positivity

theorem positiveLabelFrequency_le_one {A : Type*} (f : ℕ → A)
    (P : A → Prop) (N : ℕ) : positiveLabelFrequency f P N ≤ 1 := by
  by_cases hN : N = 0
  · simp [positiveLabelFrequency, hN]
  · have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    apply (div_le_one hNr).mpr
    have hc : ((Ioc 0 N).filter (fun n => P (f n))).card ≤ N := by
      simpa only [Nat.card_Ioc, Nat.sub_zero] using
        Finset.card_filter_le (Ioc 0 N) (fun n => P (f n))
    exact_mod_cast hc

/-- Every event defined by finitely many retained valuations has a natural
density, equal to its average on one explicit prime-power period. -/
theorem finiteValuationConfig_frequency_tendsto {sites S₀ : Finset ℕ} (k : ℕ)
    (hprime : ∀ p ∈ sites, Nat.Prime p)
    (P : FiniteValuationConfig sites S₀ k → Prop) :
    Tendsto (positiveLabelFrequency (finiteValuationConfig sites S₀ k) P) atTop
      (𝓝 (positiveLabelFrequency (finiteValuationConfig sites S₀ k) P
        (valuationPeriod sites k))) :=
  positiveLabelFrequency_tendsto_of_periodic _ P (valuationPeriod_pos k hprime)
    (finiteValuationConfig_shift_periodic k hprime)

/-- The same assertion with the additional source residue of the paper. -/
theorem finiteValuationLabel_frequency_tendsto {sites S₀ : Finset ℕ} (k : ℕ)
    {q : ℕ} (hq : 0 < q) (hprime : ∀ p ∈ sites, Nat.Prime p)
    (P : FiniteValuationConfig sites S₀ k × ℕ → Prop) :
    Tendsto (positiveLabelFrequency (finiteValuationLabel sites S₀ k q) P) atTop
      (𝓝 (positiveLabelFrequency (finiteValuationLabel sites S₀ k q) P
        (q * valuationPeriod sites k))) :=
  positiveLabelFrequency_tendsto_of_periodic _ P
    (Nat.mul_pos hq (valuationPeriod_pos k hprime))
    (finiteValuationLabel_shift_periodic k q hprime)

/-- Every artificial unit mark has its actual natural frequency. -/
theorem valuationCode_frequency_tendsto {sites S₀ : Finset ℕ} {k c : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (u : ℕ) :
    Tendsto (positiveLabelFrequency (valuationCode tags) (fun v => v = u)) atTop
      (𝓝 (positiveLabelFrequency (valuationCode tags) (fun v => v = u)
        (valuationPeriod sites k))) :=
  positiveLabelFrequency_tendsto_of_periodic _ _ (valuationPeriod_pos k hprime)
    (valuationCode_shift_periodic tags hprime)

#print axioms positiveLabelFrequency_tendsto_of_periodic
#print axioms finiteValuationConfig_frequency_tendsto
#print axioms finiteValuationLabel_frequency_tendsto
#print axioms valuationCode_frequency_tendsto

end LambertDigits.Binary.FiniteEncoding
