import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ABufferFamilies
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ASeriesBuffer

/-!
# Literal small-series sums controlled by the literal weighted core variable

The product cutoff and the far-factor cap are required only on the actual
small branch.  Thus the later exceptional-set argument can charge exactly
the coupled branch failures, rather than a spurious union over all shifts.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem small_term_le_aSmallMark {c : ℝ} (hc : 1 ≤ c)
    (t r width Δ j F : ℕ) (u E h : ℕ → ℕ) (d : Finset ℕ)
    (hu : (u j : ℝ) ≤ c ^ h j)
    (hsmall : E j + r * d.card + r * F + width + h j < t * j) (hF : F ≤ Δ) :
    c ^ width * ((u j : ℝ) * c ^ (E j + r * d.card + r * F) / c ^ (t * j)) ≤
      aSmallMark c t r width Δ u E h j d := by
  by_cases hz : u j = 0
  · simp [aSmallMark, hz]
  · have hb : E j + r * d.card + width < t * j := by omega
    rw [aSmallMark, if_neg hz, aSmallTailWeight, if_pos hb]
    exact small_tail_majorant hc hu hsmall hF

noncomputable def aSmallGoodSum (c t r width Δ : ℕ) (cut : ℝ)
    (u E h F : ℕ → ℕ) (d : ℕ → Finset ℕ) (J : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 J, if E j + r * (d j).card + r * F j + width + h j < t * j ∧
      F j ≤ Δ ∧ (primeProduct (d j) : ℝ) ≤ cut then
    (u j : ℝ) * (c : ℝ) ^ (E j + r * (d j).card + r * F j) / (c : ℝ) ^ (t * j) else 0

noncomputable def aSmallBadSum (c t r width Δ : ℕ) (cut : ℝ)
    (u E h F : ℕ → ℕ) (d : ℕ → Finset ℕ) (J : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 J, if E j + r * (d j).card + r * F j + width + h j < t * j ∧
      ¬(F j ≤ Δ ∧ (primeProduct (d j) : ℝ) ≤ cut) then
    (u j : ℝ) * (c : ℝ) ^ (E j + r * (d j).card + r * F j) / (c : ℝ) ^ (t * j) else 0

theorem aSmallSum_eq_good_add_bad (c t r width Δ : ℕ) (cut : ℝ)
    (u E h F : ℕ → ℕ) (d : ℕ → Finset ℕ) (J : ℕ) :
    aSeriesSmallSum c t width u (fun j => E j + r * (d j).card + r * F j) h J =
      aSmallGoodSum c t r width Δ cut u E h F d J +
        aSmallBadSum c t r width Δ cut u E h F d J := by
  unfold aSeriesSmallSum aSmallGoodSum aSmallBadSum
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  by_cases hs : E j + r * (d j).card + r * F j + width + h j < t * j
  · by_cases hg : F j ≤ Δ ∧ (primeProduct (d j) : ℝ) ≤ cut <;> simp [hs, hg]
  · simp [hs]

theorem aSmallGoodSum_nonneg (c t r width Δ : ℕ) (cut : ℝ)
    (u E h F : ℕ → ℕ) (d : ℕ → Finset ℕ) (J : ℕ) :
    0 ≤ aSmallGoodSum c t r width Δ cut u E h F d J := by
  apply sum_nonneg
  intro j hj
  split_ifs <;> positivity

theorem aSmallBadSum_nonneg (c t r width Δ : ℕ) (cut : ℝ)
    (u E h F : ℕ → ℕ) (d : ℕ → Finset ℕ) (J : ℕ) :
    0 ≤ aSmallBadSum c t r width Δ cut u E h F d J := by
  apply sum_nonneg
  intro j hj
  split_ifs <;> positivity

namespace ArithmeticSieveData

theorem smallGoodSum_le_weightedHitValue (D : ArithmeticSieveData)
    (c t r width Δ cap J : ℕ) (cut : ℝ) (u E h F : ℕ → ℕ) (d : ℕ → Finset ℕ)
    (hc : 1 ≤ c) (hr : 1 ≤ r) (hcap : t * J ≤ cap)
    (hshifts : D.shifts = Ioc 0 J) (n : ℕ)
    (hu : ∀ j ∈ Ioc 0 J, u j ≤ c ^ h j)
    (hcore : ∀ j ∈ Ioc 0 J, D.core n j = some (d j)) :
    (c : ℝ) ^ width *
      aSmallGoodSum c t r width Δ cut u E h F d J ≤
        (D.aCoreData cap cut).weightedHitValue (aSmallMark c t r width Δ u E h) n := by
  have hcr : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hβ (j : ℕ) (hj : j ∈ D.shifts) (e : Finset ℕ)
      (he : e ∈ (D.aCoreData cap cut).family j) :
      0 ≤ aSmallMark (c : ℝ) t r width Δ u E h j e :=
    (aSmallMark_bounds hcr _ _ _ _ _ _ _ _ _).1
  unfold aSmallGoodSum weightedHitValue
  change (c : ℝ) ^ width * (∑ j ∈ Ioc 0 J, _) ≤
    ∑ j ∈ D.shifts, ∑ e ∈ aCoreFamily D.primes cap cut,
      aSmallMark (c : ℝ) t r width Δ u E h j e *
        (D.aCoreData cap cut).exactCoreIndicator n j e
  rw [hshifts, mul_sum]
  apply sum_le_sum
  intro j hj
  have hjD : j ∈ D.shifts := hshifts.symm ▸ hj
  have hnonneg : 0 ≤ ∑ e ∈ aCoreFamily D.primes cap cut,
      aSmallMark (c : ℝ) t r width Δ u E h j e *
        (D.aCoreData cap cut).exactCoreIndicator n j e :=
    sum_nonneg fun e he => mul_nonneg (hβ j hjD e he)
      ((D.aCoreData cap cut).exactCoreIndicator_nonneg n j e)
  by_cases hs : E j + r * (d j).card + r * F j + width + h j < t * j ∧
      F j ≤ Δ ∧ (primeProduct (d j) : ℝ) ≤ cut
  · rw [if_pos hs]
    by_cases hz : u j = 0
    · simpa [hz] using hnonneg
    · have hjcap : t * j ≤ cap := (Nat.mul_le_mul_left t (mem_Ioc.mp hj).2).trans hcap
      have hd := small_branch_mem_aCoreFamily hr hjcap
        (exactCore_some_subset (hcore j hj)) hs.2.2 hs.1
      have hp := small_term_le_aSmallMark hcr t r width Δ j (F j) u E h (d j)
        (by exact_mod_cast hu j hj) hs.1 hs.2.1
      exact hp.trans ((D.aCoreData cap cut).weighted_coordinate_lower
        (aSmallMark c t r width Δ u E h) hβ hjD hd (hcore j hj))
  · rw [if_neg hs, mul_zero]
    exact hnonneg

end ArithmeticSieveData
end LambertDigits.Digits.Foundation.Resonant
