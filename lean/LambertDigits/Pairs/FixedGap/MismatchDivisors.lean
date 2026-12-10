import LambertDigits.Pairs.FixedGap.Assumptions
import LambertDigits.Pairs.FixedGap.ModelParameters
import LambertDigits.Pairs.FixedGap.ClassFactor
import Mathlib.Data.Int.ModEq

/-! # Exact equality counts on shifted prime-power divisibility classes -/

noncomputable section
open Filter Finset
open scoped BigOperators Classical Topology

namespace LambertDigits.Pairs.FixedGap

set_option backward.isDefEq.respectTransparency false

/-- Paper: eq:sg-mark-split (Equation C.16), an actual shifted
divisibility event with the exact exponent equality retained. -/
def divisorEqualityCount {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m : ℤ) (D h : ℕ) (u : ℝ) : ℕ :=
  ((Ioc ⌊u⌋₊ ⌊2*u⌋₊).filter
    (fun n => D ∣ n+h ∧ exponentDifference d b n = m)).card

/-- Paper: eq:sg-mark-split (Equation C.16), shifted divisibility
is exactly one signed residue class; no coprimality condition is needed. -/
theorem shiftedDivisibilityIff (D h n : ℕ) :
    D ∣ n+h ↔ (n : ℤ) % (D : ℤ) = (-(h : ℤ)) % (D : ℤ) := by
  rw [← Int.natCast_dvd_natCast, Int.natCast_add]
  change ((D : ℤ) ∣ (n : ℤ) + (h : ℤ)) ↔ Int.ModEq (D : ℤ) n (-(h : ℤ))
  rw [Int.modEq_iff_dvd, show -(h : ℤ) - (n : ℤ) = -((n : ℤ)+(h : ℤ)) by ring,
    dvd_neg]

/-- Paper: eq:sg-mark-split (Equation C.16), the literal marked
divisibility count is an instance of the uniform progression count. -/
theorem divisorEqualityCountEq {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m : ℤ) (D h : ℕ) (u : ℝ) :
    divisorEqualityCount d b m D h u = progressionCount d b m (-(h : ℤ)) D u := by
  unfold divisorEqualityCount progressionCount
  congr 1
  ext n
  simp only [mem_filter, shiftedDivisibilityIff]

/-- Paper: eq:sg-mark-split (Equation C.16), the corresponding statement gives the sharp
relative upper bound on every admissible prime-power class, at all sites.
-/
theorem divisorEqualityUpperBound (hProgressions : UniformProgressionLaw)
    {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (b : ℕ) (hb : 1 ≤ b) (m : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop,
      ∀ D : ℕ, 1 ≤ D → D ∣ modelPeriod u → (D : ℝ) ≤ LambertDigits.Correlation.Interface.lam u ^ 25 →
      ∀ h : ℕ, (divisorEqualityCount d b m D h u : ℝ) / u ≤
        (centralMass u * (1 + C * relativeErrorRate u)) / D := by
  obtain ⟨C, hC, hbound⟩ := hProgressions d b hb m
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with u hu
  intro D hD hDQ hDsize h
  have hD0 : 0 < D := by omega
  have hDreal : (0 : ℝ) < D := by exact_mod_cast hD0
  have hp := centralMassPositive u
  have hclass := (classFactorBounds d b m (-(h : ℤ)) u hD0 hDQ).2
  have herr := (le_abs_self _).trans (hu D hD hDQ hDsize (-(h : ℤ)))
  have hmain := mul_le_mul_of_nonneg_left hclass hp.le
  have hupper : (D : ℝ) * progressionMass d b m (-(h : ℤ)) D u ≤
      centralMass u * (1+C*relativeErrorRate u) := by nlinarith
  rw [progressionMass, ← divisorEqualityCountEq d b m D h u] at hupper
  apply (le_div_iff₀ hDreal).mpr
  simpa only [mul_comm] using hupper

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.divisorEqualityUpperBound
