/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.Correlation.Interface.PartiallyActive
import Mathlib.Tactic.NormNum

/-!
# Multiplicative functions on positive integers and normalization at zero

The paper extends functions by zero at nonpositive arguments. Values at zero
therefore have no mathematical role. This file handles the identically zero
case and the normalization at zero without changing the existing interface.
-/

namespace LambertDigits.Correlation.Construction

open LambertDigits.Correlation.Interface

/-- Paper: prop:AS-distance (Proposition E.12), the normalized
functions satisfy the positive-domain convention. -/
theorem positiveBounded_of_normalized {g : ℕ → ℂ}
    (hg : UnitBoundedMultiplicative g) : PositiveBoundedMultiplicative g := by
  exact ⟨fun n _ => hg.1 n, fun m n _ _ hcop => hg.2.2 m n hcop⟩

/-- Paper: prop:AS-distance (Proposition E.12), zero extension convention. -/
def zeroNormalize (g : ℕ → ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else g n

/-- Paper: prop:AS-distance (Proposition E.12), positive values are unchanged. -/
theorem zeroNormalize_positive (g : ℕ → ℂ) {n : ℕ} (hn : 0 < n) :
    zeroNormalize g n = g n := by
  simp only [zeroNormalize, Nat.ne_of_gt hn, ↓reduceIte]

/-- Paper: prop:AS-distance (Proposition E.12), the two multiplicative cases. -/
theorem positiveMultiplicative_one_cases {g : ℕ → ℂ}
    (hg : PositiveBoundedMultiplicative g) : g 1 = 0 ∨ g 1 = 1 := by
  by_cases h : g 1 = 0
  · exact Or.inl h
  · right
    apply mul_left_cancel₀ h
    simpa only [one_mul, mul_one] using
      (hg.2 1 1 (by decide) (by decide) (by decide)).symm

/-- Paper: prop:AS-distance (Proposition E.12), the identically zero case. -/
theorem positiveMultiplicative_zero {g : ℕ → ℂ}
    (hg : PositiveBoundedMultiplicative g) (hzero : g 1 = 0)
    {n : ℕ} (hn : 0 < n) : g n = 0 := by
  simpa only [one_mul, hzero, zero_mul] using
    hg.2 1 n (by decide) hn (Nat.coprime_one_left n)

/-- Paper: prop:AS-distance (Proposition E.12), normalized nonzero case. -/
theorem zeroNormalize_multiplicative {g : ℕ → ℂ}
    (hg : PositiveBoundedMultiplicative g) (hone : g 1 = 1) :
    UnitBoundedMultiplicative (zeroNormalize g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    by_cases hn : n = 0
    · simp [zeroNormalize, hn]
    · rw [zeroNormalize_positive g (Nat.pos_of_ne_zero hn)]
      exact hg.1 n (Nat.pos_of_ne_zero hn)
  · simpa only [zeroNormalize_positive g (by decide : 0 < 1)] using hone
  · intro m n hcop
    by_cases hm : m = 0
    · simp [zeroNormalize, hm]
    by_cases hn : n = 0
    · simp [zeroNormalize, hn]
    simp only [zeroNormalize, hm, hn, mul_ne_zero hm hn, ↓reduceIte]
    exact hg.2 m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hcop

/-- Paper: prop:AS-distance (Proposition E.12), compatibility with zero extension. -/
theorem extend_zero_normalize (g : ℕ → ℂ) (m : ℤ) :
    extendByZero (zeroNormalize g) m = extendByZero g m := by
  by_cases hm : 0 < m
  · simp only [extendByZero, hm, ↓reduceIte,
      zeroNormalize_positive g (Int.pos_iff_toNat_pos.mp hm)]
  · simp only [extendByZero, hm, ↓reduceIte]

/-- Paper: prop:AS-distance (Proposition E.12), progression sums ignore g(0). -/
theorem progressionSum_zeroNormalize (f g : ℕ → ℂ)
    (h₁ h₂ b : ℤ) (ℓ U V : ℕ) :
    progressionCorrelationSum (zeroNormalize f) (zeroNormalize g) h₁ h₂ b ℓ U V =
      progressionCorrelationSum f g h₁ h₂ b ℓ U V := by
  simp only [progressionCorrelationSum, extend_zero_normalize]

/-- Paper: as:half-cutoff (Lemma E.13), distances ignore g(0). -/
theorem distance_zeroNormalize (g : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t R : ℝ) :
    distQ (zeroNormalize g) χ t R = distQ g χ t R := by
  unfold distQ
  apply Finset.sum_congr rfl
  intro p hp
  rw [zeroNormalize_positive g (Finset.mem_filter.mp hp).2.pos]

/-- Paper: prop:AS-distance (Proposition E.12), unchanged distance hypothesis. -/
theorem distanceLowerBound_zeroNormalize {g : ℕ → ℂ} {R Q M : ℝ}
    (hd : DistanceLowerBound g R Q M) :
    DistanceLowerBound (zeroNormalize g) R Q M := by
  intro q hq hqQ χ t ht
  rw [distance_zeroNormalize]
  exact hd q hq hqQ χ t ht

/-- Paper: thm:AS (Theorem E.1), unchanged partial prime prescription. -/
theorem partialPrimeValues_zeroNormalize {P : Set ℕ} {A X ϑ : ℝ} {g : ℕ → ℂ}
    (hg : PartialPrimeValues P A X g ϑ) :
    PartialPrimeValues P A X (zeroNormalize g) ϑ := by
  intro p hp hlo hhi
  rw [zeroNormalize_positive g hp.pos]
  exact hg p hp hlo hhi

/-- Paper: prop:AS-distance (Proposition E.12), vanishing extension. -/
theorem extend_zero_of_positive_zero {g : ℕ → ℂ}
    (hg : ∀ n : ℕ, 0 < n → g n = 0) (m : ℤ) : extendByZero g m = 0 := by
  by_cases hm : 0 < m
  · simp only [extendByZero, hm, ↓reduceIte, hg m.toNat (Int.pos_iff_toNat_pos.mp hm)]
  · simp only [extendByZero, hm, ↓reduceIte]

/-- Paper: prop:AS-distance (Proposition E.12), vanishing lower factor. -/
theorem progressionSum_zero_left {f : ℕ → ℂ} (g : ℕ → ℂ)
    (hf : ∀ n : ℕ, 0 < n → f n = 0)
    (h₁ h₂ b : ℤ) (ℓ U V : ℕ) : progressionCorrelationSum f g h₁ h₂ b ℓ U V = 0 := by
  simp only [progressionCorrelationSum, extend_zero_of_positive_zero hf, zero_mul, Finset.sum_const_zero]

/-- Paper: prop:AS-distance (Proposition E.12), vanishing upper factor. -/
theorem progressionSum_zero_right (f : ℕ → ℂ) {g : ℕ → ℂ}
    (hg : ∀ n : ℕ, 0 < n → g n = 0)
    (h₁ h₂ b : ℤ) (ℓ U V : ℕ) : progressionCorrelationSum f g h₁ h₂ b ℓ U V = 0 := by
  simp only [progressionCorrelationSum, extend_zero_of_positive_zero hg, mul_zero, Finset.sum_const_zero]

end LambertDigits.Correlation.Construction
