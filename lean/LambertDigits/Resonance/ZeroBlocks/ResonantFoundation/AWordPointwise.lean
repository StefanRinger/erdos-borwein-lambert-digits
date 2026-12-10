import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ASmallSums

/-!
# The actual zero word from the raw no-hit and weighted-small variables

The two exceptional hit conditions are literal arithmetic branches.  Bad
small terms are retained as a weighted sum, not replaced by a union over
all far-factor failures.  The resulting conclusion is the actual digit word
of the actual coefficient series.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem small_sum_scale_cancel {c : ℝ} (hc : 0 < c) (t L L₀ : ℕ) {S : ℝ}
    (h : c ^ (t * (L + L₀)) * S ≤ c ^ (t * L₀) / 4) :
    S ≤ 1 / (4 * (c ^ t) ^ L) := by
  have hp : 0 < c ^ (t * (L + L₀)) := pow_pos hc _
  have hs : S ≤ (c ^ (t * L₀) / 4) / c ^ (t * (L + L₀)) :=
    (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using h)
  apply hs.trans_eq
  rw [Nat.mul_add, pow_add, ← pow_mul]
  have h0 : c ≠ 0 := hc.ne'
  field_simp

namespace ArithmeticSieveData

theorem zero_word_from_buffer_variables (D : ArithmeticSieveData)
    (c t r L L₀ Δ Δsm cap J : ℕ) (cut : ℝ)
    (g u E h F : ℕ → ℕ) (d : ℕ → Finset ℕ) (n : ℕ)
    (hc : 2 ≤ c) (ht : 1 ≤ t) (hr : 1 ≤ r) (hcap : t * J ≤ cap)
    (hshifts : D.shifts = Ioc 0 J)
    (hs : Summable (fun m : ℕ => (g m : ℝ) / ((c ^ t : ℕ) : ℝ) ^ m))
    (hu : ∀ j ∈ Ioc 0 J, u j ≤ c ^ h j)
    (hcore : ∀ j ∈ Ioc 0 J, D.core n j = some (d j))
    (hcoeff : ∀ j ∈ Ioc 0 J,
      g (n + j) = u j * c ^ (E j + r * (d j).card + r * F j))
    (hzero : (D.aHitData cap cut t r (t * (L + L₀)) Δ u E h).hitNumber n = 0)
    (hnoOverflow : ∀ j ∈ Ioc 0 J, u j ≠ 0 →
      trueHit (t * j) (E j) r (d j).card (F j) (t * (L + L₀)) (h j) → F j ≤ Δ)
    (hnoCore : ∀ j ∈ Ioc 0 J, u j ≠ 0 →
      bufferedHit (t * j) (E j) r (d j).card (t * (L + L₀)) (h j) Δ →
        (primeProduct (d j) : ℝ) ≤ cut)
    (hW : (D.aCoreData cap cut).weightedHitValue
      (aSmallMark c t r (t * (L + L₀)) Δsm u E h) n ≤ (c : ℝ) ^ (t * L₀) / 4)
    (hbad : aSmallBadSum c t r (t * (L + L₀)) Δsm cut u E h F d J <
      1 / (4 * ((c ^ t : ℕ) : ℝ) ^ L))
    (hfar : aSeriesFarTail g (c ^ t) n J < 1 / (4 * ((c ^ t : ℕ) : ℝ) ^ L)) :
    LambertDigits.Digits.Foundation.BinaryObstruction.wordAt (c ^ t) L (seriesValue g (c ^ t)) n = 0 := by
  have hno : ∀ j ∈ Ioc 0 J, u j = 0 ∨
      ¬trueHit (t * j) (E j) r (d j).card (F j) (t * (L + L₀)) (h j) := by
    intro j hj
    by_cases hz : u j = 0
    · exact Or.inl hz
    · refine Or.inr (fun hh => ?_)
      have hF := hnoOverflow j hj hz hh
      have hb := bufferedHit_of_trueHit hh hF
      have hp := hnoCore j hj hz hb
      have hjD : j ∈ D.shifts := hshifts.symm ▸ hj
      have hjcap := (Nat.mul_le_mul_left t (mem_Ioc.mp hj).2).trans hcap
      rcases D.no_true_hit_of_zero_hitNumber cap cut t r (t * (L + L₀)) Δ u E h hr n
        hzero hjD hjcap (hcore j hj) hp hF with hn | hn
      · exact hz hn
      · exact hn hh
  have hsmallScaled := D.smallGoodSum_le_weightedHitValue c t r (t * (L + L₀)) Δsm
    cap J cut u E h F d (by omega) hr hcap hshifts n hu hcore
  have hcR : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hgood := small_sum_scale_cancel hcR t L L₀ (hsmallScaled.trans hW)
  have hgood' : aSmallGoodSum c t r (t * (L + L₀)) Δsm cut u E h F d J ≤
      1 / (4 * ((c ^ t : ℕ) : ℝ) ^ L) := by simpa only [Nat.cast_pow] using hgood
  apply zero_word_of_buffer_small_far hc ht g u
    (fun j => E j + r * (d j).card + r * F j) h hs hcoeff
    (fun j hj => by simpa only [trueHit] using hno j hj)
  rw [aSmallSum_eq_good_add_bad c t r (t * (L + L₀)) Δsm cut u E h F d J]
  have hp : 0 < (1 / (4 * ((c ^ t : ℕ) : ℝ) ^ L) : ℝ) := by positivity
  have hid : (1 / (((c ^ t : ℕ) : ℝ) ^ L) : ℝ) =
      4 * (1 / (4 * ((c ^ t : ℕ) : ℝ) ^ L)) := by ring
  rw [hid]
  linarith

end ArithmeticSieveData
end LambertDigits.Digits.Foundation.Resonant
