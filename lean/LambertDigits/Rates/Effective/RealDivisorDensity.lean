import LambertDigits.Rates.Erdos

/-! # The literal divisor density for real cutoffs

`lem:divisor-effective`. The event with a
divisor in the real interval `(D/2,D]` agrees exactly with the existing
integer event at `floor D`. Its density therefore has the existing
finite periodic formula, with no density-existence assumption.
-/

noncomputable section
open Finset Filter Real LambertDigits.Rates
open scoped Classical Topology

namespace LambertDigits.Rates.Effective

/-- `lem:divisor-effective`: the actual real-cutoff divisor event.
-/
def hasRealHalfDivisor (D : ℝ) (n : ℕ) : Prop :=
  ∃ d : ℕ, D / 2 < (d : ℝ) ∧ (d : ℝ) ≤ D ∧ d ∣ n

/-- `lem:divisor-effective`: the actual positive-prefix proportion.
-/
def realDivisorPrefixProportion (D : ℝ) (N : ℕ) : ℝ :=
  (((Icc 1 N).filter (hasRealHalfDivisor D)).card : ℝ) / N

/-- `lem:divisor-effective`: an explicit finite periodic density,
identified below with the natural density of the real-cutoff event.
-/
def realDivisorDensity (D : ℝ) : ℝ := LambertDigits.Arithmetic.Model.divisorDensity ⌊D⌋₊

/-- `lem:divisor-effective`: flooring the upper cutoff preserves
the whole half-open divisor interval, including its lower endpoint.
-/
theorem hasRealHalfDivisor_iff {D : ℝ} (hD : 0 ≤ D) (n : ℕ) :
    hasRealHalfDivisor D n ↔ LambertDigits.Arithmetic.Model.hasHalfDivisor ⌊D⌋₊ n := by
  have hdiv : ⌊D / 2⌋₊ = ⌊D⌋₊ / 2 := by
    simpa only [Nat.cast_ofNat] using Nat.floor_div_natCast D 2
  constructor
  · rintro ⟨d, hlo, hhi, hdn⟩
    refine ⟨d, mem_Ioc.mpr ⟨?_, (Nat.le_floor_iff hD).mpr hhi⟩, hdn⟩
    rw [← hdiv]
    exact (Nat.floor_lt (div_nonneg hD (by norm_num : (0 : ℝ) ≤ 2))).mpr hlo
  · rintro ⟨d, hd, hdn⟩
    refine ⟨d, ?_, (Nat.le_floor_iff hD).mp (mem_Ioc.mp hd).2, hdn⟩
    apply (Nat.floor_lt (div_nonneg hD (by norm_num : (0 : ℝ) ≤ 2))).mp
    rw [hdiv]
    exact (mem_Ioc.mp hd).1

/-- `lem:divisor-effective`: the real-cutoff proportion is exactly
the already formalized integer-cutoff proportion, at every prefix.
-/
theorem realDivisorPrefixProportion_eq {D : ℝ} (hD : 0 ≤ D) (N : ℕ) :
    realDivisorPrefixProportion D N = LambertDigits.Arithmetic.Model.divisorPrefixProportion ⌊D⌋₊ N := by
  simp only [realDivisorPrefixProportion, LambertDigits.Arithmetic.Model.divisorPrefixProportion,
    LambertDigits.Arithmetic.Model.divisorPrefix, hasRealHalfDivisor_iff hD]

/-- `lem:divisor-effective`: the real-cutoff natural density
exists and equals the stated finite periodic expression.
-/
theorem realDivisorPrefixProportion_tendsto {D : ℝ} (hD : 0 ≤ D) :
    Tendsto (realDivisorPrefixProportion D) atTop (𝓝 (realDivisorDensity D)) := by
  have heq : realDivisorPrefixProportion D = LambertDigits.Arithmetic.Model.divisorPrefixProportion ⌊D⌋₊ :=
    funext (realDivisorPrefixProportion_eq hD)
  rw [heq]
  exact LambertDigits.Arithmetic.Model.divisor_prefix_proportion_tendsto ⌊D⌋₊

/-- `lem:divisor-effective`: the new density specializes to the
unchanged density on integer cutoffs.
-/
theorem realDivisorDensity_natCast (D : ℕ) :
    realDivisorDensity (D : ℝ) = LambertDigits.Arithmetic.Model.divisorDensity D := by
  simp only [realDivisorDensity, Nat.floor_natCast]

#print axioms hasRealHalfDivisor_iff
#print axioms realDivisorPrefixProportion_tendsto

end LambertDigits.Rates.Effective
