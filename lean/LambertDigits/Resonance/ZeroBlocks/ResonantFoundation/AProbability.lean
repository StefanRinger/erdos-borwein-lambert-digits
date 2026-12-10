import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AWordPointwise
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SieveErrorBudget

/-!
# Literal A exceptional event and weighted probability subtraction

The bad event is written out in arithmetic terms.  In particular, bad
small terms are charged by their actual weighted sum.  The probability
statement derives its word-event inclusion from the proved series buffer.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

noncomputable def aBufferBadEvent (c t r L L₀ Δ Δsm J : ℕ) (cut : ℝ)
    (g u E h : ℕ → ℕ) (F : ℕ → ℕ → ℕ) (d : ℕ → ℕ → Finset ℕ)
    (regular : ℕ → Prop) (n : ℕ) : Prop :=
  ¬regular n ∨
    (∃ j ∈ Ioc 0 J, u j ≠ 0 ∧
      trueHit (t * j) (E j) r (d n j).card (F n j) (t * (L + L₀)) (h j) ∧ Δ < F n j) ∨
    (∃ j ∈ Ioc 0 J, u j ≠ 0 ∧
      bufferedHit (t * j) (E j) r (d n j).card (t * (L + L₀)) (h j) Δ ∧
        cut < (primeProduct (d n j) : ℝ)) ∨
    (1 / (4 * ((c ^ t : ℕ) : ℝ) ^ L) ≤
      aSmallBadSum c t r (t * (L + L₀)) Δsm cut u E h (F n) (d n) J) ∨
    (1 / (4 * ((c ^ t : ℕ) : ℝ) ^ L) ≤ aSeriesFarTail g (c ^ t) n J)

namespace ArithmeticSieveData

theorem zero_word_of_no_bad_event (D : ArithmeticSieveData)
    (c t r L L₀ Δ Δsm cap J : ℕ) (cut : ℝ)
    (g u E h : ℕ → ℕ) (F : ℕ → ℕ → ℕ) (d : ℕ → ℕ → Finset ℕ)
    (regular : ℕ → Prop) (n : ℕ) (hn : n ∈ D.sample)
    (hc : 2 ≤ c) (ht : 1 ≤ t) (hr : 1 ≤ r) (hcap : t * J ≤ cap)
    (hshifts : D.shifts = Ioc 0 J)
    (hs : Summable (fun m : ℕ => (g m : ℝ) / ((c ^ t : ℕ) : ℝ) ^ m))
    (hu : ∀ j ∈ Ioc 0 J, u j ≤ c ^ h j)
    (hcore : ∀ n ∈ D.sample, regular n → ∀ j ∈ Ioc 0 J, D.core n j = some (d n j))
    (hcoeff : ∀ n ∈ D.sample, regular n → ∀ j ∈ Ioc 0 J,
      g (n + j) = u j * c ^ (E j + r * (d n j).card + r * F n j))
    (hzero : (D.aHitData cap cut t r (t * (L + L₀)) Δ u E h).hitNumber n = 0)
    (hW : (D.aCoreData cap cut).weightedHitValue
      (aSmallMark c t r (t * (L + L₀)) Δsm u E h) n ≤ (c : ℝ) ^ (t * L₀) / 4)
    (hbad : ¬aBufferBadEvent c t r L L₀ Δ Δsm J cut g u E h F d regular n) :
    LambertDigits.Digits.Foundation.BinaryObstruction.wordAt (c ^ t) L (seriesValue g (c ^ t)) n = 0 := by
  have hreg : regular n := by
    by_contra hn
    exact hbad (Or.inl hn)
  apply D.zero_word_from_buffer_variables c t r L L₀ Δ Δsm cap J cut g u E h (F n) (d n) n
    hc ht hr hcap hshifts hs hu (hcore n hn hreg) (hcoeff n hn hreg) hzero
  · intro j hj hu hh
    by_contra hF
    exact hbad (Or.inr (Or.inl ⟨j, hj, hu, hh, by omega⟩))
  · intro j hj hu hh
    by_contra hp
    exact hbad (Or.inr (Or.inr (Or.inl ⟨j, hj, hu, hh, lt_of_not_ge hp⟩)))
  · exact hW
  · exact lt_of_not_ge (fun he => hbad (Or.inr (Or.inr (Or.inr (Or.inl he)))))
  · exact lt_of_not_ge (fun he => hbad (Or.inr (Or.inr (Or.inr (Or.inr he)))))

theorem zero_word_mass_lower (D : ArithmeticSieveData)
    (c t r L L₀ Δ Δsm cap J : ℕ) (cut : ℝ)
    (g u E h : ℕ → ℕ) (F : ℕ → ℕ → ℕ) (d : ℕ → ℕ → Finset ℕ)
    (regular : ℕ → Prop)
    (hc : 2 ≤ c) (ht : 1 ≤ t) (hr : 1 ≤ r) (hcap : t * J ≤ cap)
    (hshifts : D.shifts = Ioc 0 J)
    (hs : Summable (fun m : ℕ => (g m : ℝ) / ((c ^ t : ℕ) : ℝ) ^ m))
    (hu : ∀ j ∈ Ioc 0 J, u j ≤ c ^ h j)
    (hcore : ∀ n ∈ D.sample, regular n → ∀ j ∈ Ioc 0 J, D.core n j = some (d n j))
    (hcoeff : ∀ n ∈ D.sample, regular n → ∀ j ∈ Ioc 0 J,
      g (n + j) = u j * c ^ (E j + r * (d n j).card + r * F n j)) :
    (∑ n ∈ D.sample.filter (fun n =>
      (D.aHitData cap cut t r (t * (L + L₀)) Δ u E h).hitNumber n = 0), D.weight n) -
      (∑ n ∈ D.sample.filter (fun n => (c : ℝ) ^ (t * L₀) / 4 ≤
        (D.aCoreData cap cut).weightedHitValue
          (aSmallMark c t r (t * (L + L₀)) Δsm u E h) n), D.weight n) -
      (∑ n ∈ D.sample.filter (aBufferBadEvent c t r L L₀ Δ Δsm J cut g u E h F d regular),
        D.weight n) ≤
      ∑ n ∈ D.sample.filter (fun n =>
        LambertDigits.Digits.Foundation.BinaryObstruction.wordAt (c ^ t) L (seriesValue g (c ^ t)) n = 0), D.weight n := by
  let W := (D.aCoreData cap cut).weightedHitValue
    (aSmallMark c t r (t * (L + L₀)) Δsm u E h)
  let H := (D.aHitData cap cut t r (t * (L + L₀)) Δ u E h).hitNumber
  let Bad := aBufferBadEvent c t r L L₀ Δ Δsm J cut g u E h F d regular
  let A := fun n => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt (c ^ t) L (seriesValue g (c ^ t)) n = 0
  let T : ℝ := (c : ℝ) ^ (t * L₀) / 4
  have hpoint (n : ℕ) (hn : n ∈ D.sample) :
      (if H n = 0 then (1 : ℝ) else 0) ≤ (if A n then 1 else 0) +
        (if T ≤ W n then 1 else 0) + (if Bad n then 1 else 0) := by
    by_cases hh : H n = 0
    · by_cases ha : A n
      · split_ifs <;> norm_num
      · by_cases hw : T ≤ W n
        · split_ifs <;> norm_num
        · by_cases hb : Bad n
          · simp [hh, ha, hw, hb]
          · have hz := D.zero_word_of_no_bad_event c t r L L₀ Δ Δsm cap J cut
              g u E h F d regular n hn hc ht hr hcap hshifts hs hu hcore hcoeff hh
              (le_of_lt (lt_of_not_ge hw)) hb
            exact False.elim (ha hz)
    · split_ifs <;> norm_num
  have hsum := sum_le_sum (fun n (hn : n ∈ D.sample) =>
    mul_le_mul_of_nonneg_left (hpoint n hn) (D.weight_nonneg n hn))
  simp only [mul_add, sum_add_distrib] at hsum
  change (∑ n ∈ D.sample.filter (fun n => H n = 0), D.weight n) -
    (∑ n ∈ D.sample.filter (fun n => T ≤ W n), D.weight n) -
    (∑ n ∈ D.sample.filter Bad, D.weight n) ≤
    ∑ n ∈ D.sample.filter A, D.weight n
  simp only [sum_filter, mul_ite, mul_one, mul_zero] at hsum ⊢
  linarith

end ArithmeticSieveData
end LambertDigits.Digits.Foundation.Resonant
