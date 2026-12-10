import LambertDigits.Pisot.Geometry.GreedyFoundations
import LambertDigits.Pisot.Geometry.Prefix

/-!
# Finite prefixes of the full greedy expansion

Word frequencies of the actual greedy expansion are invariant under a finite
shift of the beta orbit. For a starting point in `[0,1)`, division by a power
of a base greater than one only inserts an initial block whose removal returns
the original orbit. Consequently the full-expansion definition is independent
of the chosen power that moves the radix point into `[0,1)`.
-/

open Finset Filter
open scoped Topology

namespace LambertDigits.Pisot.Geometry

/-- Starting at an iterate shifts the actual greedy digit sequence. -/
theorem greedyDigit_iterate (β x : ℝ) (k n : ℕ) :
    greedyDigit β ((betaMap β)^[k] x) n = greedyDigit β x (n + k) := by
  simp only [greedyDigit, Function.iterate_add_apply]

/-- Starting at an iterate shifts every actual greedy word. -/
theorem greedyWord_iterate (β x : ℝ) (k r n : ℕ) :
    greedyWord β ((betaMap β)^[k] x) r n = greedyWord β x r (n + k) := by
  funext i
  simp only [greedyWord, greedyDigit_iterate, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm]

/-- A finite orbit shift preserves genericity for the actual Parry cylinders.
No algebraic or positivity assumption on the base is needed for this adapter. -/
theorem GreedyGeneric_shift_iff (β x : ℝ) (k : ℕ) :
    GreedyGeneric β ((betaMap β)^[k] x) ↔ GreedyGeneric β x := by
  classical
  unfold GreedyGeneric greedyFrequency
  simp only [greedyWord_iterate, Finset.natCast_card_filter]
  constructor <;> intro h r w
  · exact (tendsto_cesaro_shift_iff
      (fun n => if greedyWord β x r n = w then 1 else 0)
      k ((parryMeasure β).real (greedyCylinder β r w))).1 (h r w)
  · exact (tendsto_cesaro_shift_iff
      (fun n => if greedyWord β x r n = w then 1 else 0)
      k ((parryMeasure β).real (greedyCylinder β r w))).2 (h r w)

/-- Division by the base inserts one leading zero for a point in `[0,1)`. -/
theorem betaMap_div {β x : ℝ} (hβ : β ≠ 0) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    betaMap β (x / β) = x := by
  rw [betaMap, mul_div_cancel₀ x hβ]
  exact Int.fract_eq_self.mpr ⟨hx0, hx1⟩

/-- Removing the first `k` positions after division by `β ^ k` recovers the
original point in the unit interval. This uses the actual greedy beta map. -/
theorem betaMap_iterate_div_pow {β x : ℝ} (hβ : 1 < β)
    (hx0 : 0 ≤ x) (hx1 : x < 1) (k : ℕ) :
    (betaMap β)^[k] (x / β ^ k) = x := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 0 < β ^ k := pow_pos hβ0 k
    have hxk0 : 0 ≤ x / β ^ k := div_nonneg hx0 hp.le
    have hxk1 : x / β ^ k < 1 :=
      (div_lt_one hp).mpr (lt_of_lt_of_le hx1 (one_le_pow₀ hβ.le))
    rw [Function.iterate_succ_apply, pow_succ, div_mul_eq_div_div,
      betaMap_div hβ0.ne' hxk0 hxk1]
    exact ih

/-- Inserting finitely many leading positions preserves actual greedy
genericity, for a point already in `[0,1)`. -/
theorem greedyGeneric_div_pow_iff {β x : ℝ} (hβ : 1 < β)
    (hx0 : 0 ≤ x) (hx1 : x < 1) (k : ℕ) :
    GreedyGeneric β (x / β ^ k) ↔ GreedyGeneric β x := by
  have h := GreedyGeneric_shift_iff β (x / β ^ k) k
  rw [betaMap_iterate_div_pow hβ hx0 hx1 k] at h
  exact h.symm

/-- The full-expansion normality predicate can use any nonnegative power
that moves `|t|` strictly below one, not only the least such power. -/
theorem isBetaNormal_iff_of_normalizing_power {β t : ℝ} (M : ℕ)
    (hM : |t| < β ^ M) :
    IsBetaNormal β t ↔ 1 < β ∧ GreedyGeneric β (|t| / β ^ M) := by
  classical
  by_cases hβ : 1 < β
  · have hle : normalizationExponent β t ≤ M := by
      have hex : ∃ K : ℕ, |t| < β ^ K := ⟨M, hM⟩
      rw [normalizationExponent, dif_pos hex]
      exact Nat.find_min' hex hM
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    have hx := normalizedValue_mem_Ico hβ t
    have heq : |t| / β ^ M = normalizedValue β t / β ^ k := by
      rw [hk, pow_add, div_mul_eq_div_div]
      rfl
    have hg := greedyGeneric_div_pow_iff hβ hx.1 hx.2 k
    rw [← heq] at hg
    simpa only [IsBetaNormal, hβ, true_and] using hg.symm
  · simp only [IsBetaNormal, hβ, false_and]

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.GreedyGeneric_shift_iff
#print axioms LambertDigits.Pisot.Geometry.betaMap_iterate_div_pow
#print axioms LambertDigits.Pisot.Geometry.isBetaNormal_iff_of_normalizing_power
