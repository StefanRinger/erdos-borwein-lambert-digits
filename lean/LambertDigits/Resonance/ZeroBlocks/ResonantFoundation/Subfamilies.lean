import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.WeightedMoments

/-!
# Restricting literal exact-core families

The raw arithmetic estimate transfers to a smaller family without changing
its sample, weights, prime window, or exact-core definition.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant.ArithmeticSieveData

def withFamilies (D : ArithmeticSieveData) (F : ℕ → Finset (Finset ℕ))
    (hF : ∀ j ∈ D.shifts, ∀ d ∈ F j, d ⊆ D.primes) : ArithmeticSieveData :=
  { D with family := F, family_subset := hF }

@[simp] theorem withFamilies_core (D : ArithmeticSieveData) (F)
    (hF : ∀ j ∈ D.shifts, ∀ d ∈ F j, d ⊆ D.primes) (n j : ℕ) :
    (D.withFamilies F hF).core n j = D.core n j := rfl

theorem raw_withFamilies (D : ArithmeticSieveData) (F)
    (hF : ∀ j ∈ D.shifts, ∀ d ∈ F j, d ⊆ D.primes)
    (hsub : ∀ j ∈ D.shifts, F j ⊆ D.family j) (r : ℕ) (ε R : ℝ)
    (hraw : D.RawExactPatternEstimate r ε R) :
    (D.withFamilies F hF).RawExactPatternEstimate r ε R := by
  intro u hu d hd hg
  apply hraw u hu d _ hg
  apply Fintype.mem_piFinset.mpr
  intro j
  exact hsub j ((mem_powersetCard.mp hu).1 j.property)
    (Fintype.mem_piFinset.mp hd j)

theorem hitNumber_eq_zero_iff (D : ArithmeticSieveData) (n : ℕ) :
    D.hitNumber n = 0 ↔ ∀ j ∈ D.shifts, ∀ d ∈ D.family j, D.core n j ≠ some d := by
  rw [hitNumber, hitCount, card_eq_zero]
  constructor
  · intro hz j hj d hd hc
    have hm : j ∈ D.shifts.filter (fun i => coreHit (D.family i) (D.core n i)) :=
      mem_filter.mpr ⟨hj, d, hd, hc⟩
    rw [hz] at hm
    simp at hm
  · intro hall
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    rcases mem_filter.mp hj with ⟨hj, d, hd, hc⟩
    exact hall j hj d hd hc

theorem exactCoreIndicator_nonneg (D : ArithmeticSieveData) (n j : ℕ) (d : Finset ℕ) :
    0 ≤ D.exactCoreIndicator n j d := by
  rw [D.exactCoreIndicator_eq]
  split_ifs <;> norm_num

theorem weightedHitValue_nonneg (D : ArithmeticSieveData) (β : ℕ → Finset ℕ → ℝ)
    (hβ : ∀ j ∈ D.shifts, ∀ d ∈ D.family j, 0 ≤ β j d) (n : ℕ) :
    0 ≤ D.weightedHitValue β n := by
  apply sum_nonneg
  intro j hj
  exact sum_nonneg fun d hd => mul_nonneg (hβ j hj d hd) (D.exactCoreIndicator_nonneg n j d)

theorem weighted_coordinate_lower (D : ArithmeticSieveData) (β : ℕ → Finset ℕ → ℝ)
    (hβ : ∀ j ∈ D.shifts, ∀ d ∈ D.family j, 0 ≤ β j d)
    {n j : ℕ} {d : Finset ℕ} (hj : j ∈ D.shifts) (hd : d ∈ D.family j)
    (hcore : D.core n j = some d) :
    β j d ≤ ∑ e ∈ D.family j, β j e * D.exactCoreIndicator n j e := by
  have hterm : β j d = β j d * D.exactCoreIndicator n j d := by
    rw [D.exactCoreIndicator_eq, if_pos hcore, mul_one]
  rw [hterm]
  exact single_le_sum (fun e he => mul_nonneg (hβ j hj e he)
    (D.exactCoreIndicator_nonneg n j e)) hd

end LambertDigits.Digits.Foundation.Resonant.ArithmeticSieveData
