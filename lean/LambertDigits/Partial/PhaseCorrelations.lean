import LambertDigits.Partial.CorrelationInput
import LambertDigits.NumberFields.Galois.HighFrequencyTests
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfDensityBounds

/-!
# Uniform ordinary correlations for the actual partially active phase tests

The original active set, exceptional zero valuations, exponent offset E(1),
and mark U(1) are retained. The second factor has no prime prescription.
The analytical sources are discharged only in the separate assembly layer.
-/

noncomputable section
open Filter LambertDigits.Correlation.Interface
open scoped BigOperators Classical Topology

namespace LambertDigits.Partial

/-- Paper: thm:res-partial (Theorem 3.19(ii)), forgetting unused conditions
at zero and one preserves the positive-domain multiplicative contract.
-/
theorem positiveBoundedOfOneBounded {g : ℕ → ℂ}
    (hg : LambertDigits.Collision.OneBoundedMultiplicative g) :
    PositiveBoundedMultiplicative g :=
  ⟨fun n _ => hg.1 n, fun m n _ _ hmn => hg.2.2 m n hmn⟩

/-- Paper: class:active-mertens (Equation (2.1)), the two interfaces use
exactly the same original active-prime sum. -/
theorem activePrimeSumEq (P : Set ℕ) (y : ℝ) :
    LambertDigits.Correlation.Interface.activePrimeReciprocalSum P y =
      LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P y := by
  simp only [LambertDigits.Correlation.Interface.activePrimeReciprocalSum,
    LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum, Nat.primesLE_eq_filter_range,
    Finset.filter_filter, one_div]

/-- Paper: class:active-mertens (Equation (2.1)), every original active
reciprocal-prime prefix is nonnegative. -/
theorem activePrimeSumNonnegative (P : Set ℕ) (y : ℝ) :
    0 ≤ LambertDigits.Correlation.Interface.activePrimeReciprocalSum P y := by
  unfold LambertDigits.Correlation.Interface.activePrimeReciprocalSum
  exact Finset.sum_nonneg fun p _ => div_nonneg zero_le_one (Nat.cast_nonneg p)

/-- Paper: class:active-mertens (Equation (2.1)), monotonicity of the
original active-prime prefix, with real cutoffs. -/
theorem activePrimeSumMonotone (P : Set ℕ) :
    Monotone (LambertDigits.Correlation.Interface.activePrimeReciprocalSum P) := by
  intro a b hab
  rw [LambertDigits.Correlation.Construction.activePrimeReciprocalSum_eq, LambertDigits.Correlation.Construction.activePrimeReciprocalSum_eq]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpp, hpP⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr
      ⟨Nat.primesLE_mono (Nat.floor_mono hab) hpp, hpP⟩
  · intro p _ _
    exact inv_nonneg.mpr (Nat.cast_nonneg p)

/-- Paper: class:active-mertens (Equation (2.1)), the eventual bounded
error of the actual factors gives one finite error bound for every `y ≥ 3`.
No additional number-theoretic hypothesis is introduced on the initial range. -/
theorem mertensDensityOfActiveMertens {P : Set ℕ} {κ : ℝ}
    (hP : ∀ p : ℕ, p ∈ P → p.Prime)
    (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P κ) :
    ∃ B : ℝ, 1 ≤ B ∧ MertensDensity P κ B := by
  obtain ⟨C, hC, htail⟩ := hM
  obtain ⟨Y, hY⟩ := eventually_atTop.mp htail
  let Z : ℝ := max 3 Y
  let L : ℝ := |Real.log (Real.log 3)| + |Real.log (Real.log Z)|
  let B : ℝ := max 1 (C + LambertDigits.Correlation.Interface.activePrimeReciprocalSum P Z + |κ| * L)
  have hL : 0 ≤ L := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsZ := activePrimeSumNonnegative P Z
  have hκL : 0 ≤ |κ| * L := mul_nonneg (abs_nonneg _) hL
  have hBC : C ≤ B := by
    exact (by linarith : C ≤ C + LambertDigits.Correlation.Interface.activePrimeReciprocalSum P Z + |κ| * L).trans
      (le_max_right _ _)
  refine ⟨B, le_max_left _ _, hP, ?_⟩
  intro y hy
  by_cases hlarge : Y ≤ y
  · rw [activePrimeSumEq]
    exact (hY y hlarge).trans hBC
  · have hyZ : y ≤ Z := (le_of_lt (lt_of_not_ge hlarge)).trans (le_max_right _ _)
    have hloglo : Real.log (Real.log 3) ≤ Real.log (Real.log y) :=
      Real.log_le_log (Real.log_pos (by norm_num))
        (Real.log_le_log (by norm_num) hy)
    have hloghi : Real.log (Real.log y) ≤ Real.log (Real.log Z) :=
      Real.log_le_log (Real.log_pos (by linarith))
        (Real.log_le_log (by linarith) hyZ)
    have habs : |Real.log (Real.log y)| ≤ L := by
      apply abs_le.mpr
      constructor
      · dsimp [L]
        linarith [neg_abs_le (Real.log (Real.log 3)),
          abs_nonneg (Real.log (Real.log Z))]
      · dsimp [L]
        linarith [le_abs_self (Real.log (Real.log Z)),
          abs_nonneg (Real.log (Real.log 3))]
    calc
      |LambertDigits.Correlation.Interface.activePrimeReciprocalSum P y - κ * Real.log (Real.log y)|
          ≤ |LambertDigits.Correlation.Interface.activePrimeReciprocalSum P y| +
            |κ * Real.log (Real.log y)| := abs_sub _ _
      _ = LambertDigits.Correlation.Interface.activePrimeReciprocalSum P y +
            |κ| * |Real.log (Real.log y)| := by
          rw [abs_of_nonneg (activePrimeSumNonnegative P y), abs_mul]
      _ ≤ LambertDigits.Correlation.Interface.activePrimeReciprocalSum P Z + |κ| * L :=
          add_le_add (activePrimeSumMonotone P hyZ)
            (mul_le_mul_of_nonneg_left habs (abs_nonneg _))
      _ ≤ C + LambertDigits.Correlation.Interface.activePrimeReciprocalSum P Z + |κ| * L := by linarith
      _ ≤ B := le_max_right _ _

variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the original normalized
phase test retains the exceptional values E(1) and U(1).
-/
theorem phasePositiveBounded {R : ℕ}
    (χ : DirichletCharacter ℂ (c ^ R)) (θ : ℝ) :
    PositiveBoundedMultiplicative (d.phasesTest χ θ) :=
  positiveBoundedOfOneBounded (d.phases_test_one_bounded_multiplicative χ θ)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the unnormalized test of
the original exponent and original mark.
-/
def rawPhaseTest {R : ℕ} (χ : DirichletCharacter ℂ (c ^ R))
    (θ : ℝ) (n : ℕ) : ℂ :=
  χ (d.unitMark n : ZMod (c ^ R)) * LambertDigits.Collision.ePhase (θ * d.exponent n)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the exact constant removed
by normalization, including both exceptional zero-valuation contributions.
-/
def phaseInitialFactor {R : ℕ} (χ : DirichletCharacter ℂ (c ^ R)) (θ : ℝ) : ℂ :=
  χ (d.unitMark 1 : ZMod (c ^ R)) * LambertDigits.Collision.ePhase (θ * d.initialExponent)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), restoring the original
unnormalized test uses a fixed factor of modulus exactly one.
-/
theorem phaseInitialFactorNorm {R : ℕ}
    (χ : DirichletCharacter ℂ (c ^ R)) (θ : ℝ) :
    ‖phaseInitialFactor d χ θ‖ = 1 := by
  simp only [phaseInitialFactor, norm_mul, d.character_initial_norm R χ,
    LambertDigits.Collision.norm_ePhase, mul_one]

/-- Paper: thm:res-partial (Theorem 3.19(ii)), exact recovery of the
original test, without assuming E(1)=0 or U(1)=1.
-/
theorem rawPhaseTestEq {R : ℕ}
    (χ : DirichletCharacter ℂ (c ^ R)) (θ : ℝ) (n : ℕ) :
    rawPhaseTest d χ θ n = phaseInitialFactor d χ θ * d.phasesTest χ θ n := by
  unfold rawPhaseTest phaseInitialFactor LambertDigits.NumberFields.Galois.PartiallyActiveData.phasesTest
  have hcancel : χ (d.unitMark 1 : ZMod (c ^ R)) *
      (χ (d.unitMark n : ZMod (c ^ R)) / χ (d.unitMark 1 : ZMod (c ^ R))) =
      χ (d.unitMark n : ZMod (c ^ R)) := by
    rw [mul_comm, div_mul_cancel₀ _ (d.character_initial_ne_zero R χ)]
  symm
  calc
    _ = (χ (d.unitMark 1 : ZMod (c ^ R)) *
        (χ (d.unitMark n : ZMod (c ^ R)) / χ (d.unitMark 1 : ZMod (c ^ R)))) *
        (LambertDigits.Collision.ePhase (θ * d.initialExponent) *
          LambertDigits.Collision.ePhase (θ * ((d.exponent n : ℝ) - d.initialExponent))) := by ring
    _ = _ := by
      rw [hcancel, ← LambertDigits.Collision.ePhase_add]
      congr 2
      ring

/-- Paper: thm:res-partial (Theorem 3.19(ii)), zero extension and the
literal interval sums preserve exact restoration of the initial factor.
-/
theorem rawPhaseSumEq {R : ℕ} (χ : DirichletCharacter ℂ (c ^ R))
    (θ : ℝ) (g : ℕ → ℂ) (h₁ h₂ r : ℤ) (ℓ U V : ℕ) :
    progressionCorrelationSum (rawPhaseTest d χ θ) g h₁ h₂ r ℓ U V =
      phaseInitialFactor d χ θ * progressionCorrelationSum (d.phasesTest χ θ) g h₁ h₂ r ℓ U V := by
  have hf (n : ℤ) : extendByZero (rawPhaseTest d χ θ) n =
      phaseInitialFactor d χ θ * extendByZero (d.phasesTest χ θ) n := by
    unfold extendByZero
    split_ifs with hn
    · exact rawPhaseTestEq d χ θ n.toNat
    · simp
  unfold progressionCorrelationSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [hf]
  ring

/-- Paper: thm:res-partial (Theorem 3.19(ii)), normalized and original
character-test sums have identical norms on every literal interval.
-/
theorem rawPhaseSumNorm {R : ℕ} (χ : DirichletCharacter ℂ (c ^ R))
    (θ : ℝ) (g : ℕ → ℂ) (h₁ h₂ r : ℤ) (ℓ U V : ℕ) :
    ‖progressionCorrelationSum (rawPhaseTest d χ θ) g h₁ h₂ r ℓ U V‖ =
      ‖progressionCorrelationSum (d.phasesTest χ θ) g h₁ h₂ r ℓ U V‖ := by
  rw [rawPhaseSumEq d χ θ g h₁ h₂ r ℓ U V, norm_mul,
    phaseInitialFactorNorm d χ θ, one_mul]

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the actual phase test has
the required first-prime values on precisely the original active set.
-/
theorem phasePrimeValues {R : ℕ}
    (χ : DirichletCharacter ℂ (c ^ R)) (θ A X : ℝ)
    (hS : ∀ p ∈ d.factors.S₀, (p : ℝ) ≤ lam X ^ A) :
    PartialPrimeValues d.factors.P₀ A X (d.phasesTest χ θ) (θ * t) := by
  intro p hp hlo _hhi
  have hpS : p ∉ d.factors.S₀ := fun h => (not_le_of_gt hlo) (hS p h)
  rw [d.phases_test_prime χ θ p hp hpS]
  by_cases hP : p ∈ d.factors.P₀
  · simp only [hP, ↓reduceIte]
    rfl
  · simp [hP, LambertDigits.Correlation.Interface.ePhase]

/-- Paper: thm:res-partial (Theorem 3.19(ii)), actual normalized character
tests consume the common ordinary bound with an arbitrary second factor.
-/
theorem phaseInnerCorrelations {error : ℝ → ℝ} {A X : ℝ}
    (hbound : InnerCorrelationBound error d.factors.P₀ A X)
    (hS : ∀ p ∈ d.factors.S₀, (p : ℝ) ≤ lam X ^ A)
    {R : ℕ} (χ : DirichletCharacter ℂ (c ^ R)) (θ : ℝ) (g : ℕ → ℂ)
    (hg : PositiveBoundedMultiplicative g)
    (haway : DistanceAtLeast ((1/2 : ℝ) * lam X ^ (-(1/4 : ℝ))) (θ * t))
    (r h₁ h₂ : ℤ) (hneq : h₁ ≠ h₂)
    (hh₁ : |(h₁ : ℝ)| ≤ shortGapRadius X)
    (hh₂ : |(h₂ : ℝ)| ≤ shortGapRadius X)
    (u : ℝ) (hu : Real.sqrt X ≤ u) (huX : u ≤ X) :
    ‖progressionCorrelationSum (d.phasesTest χ θ) g h₁ h₂ r 1 0 ⌊u⌋₊‖ / u ≤ error X ∧
    ‖progressionCorrelationSum (d.phasesTest χ θ) g h₁ h₂ r 1 ⌊u⌋₊ ⌊2*u⌋₊‖ / u ≤ error X :=
  hbound (d.phasesTest χ θ) g (θ * t) (phasePositiveBounded d χ θ) hg
    (phasePrimeValues d χ θ A X hS) haway r h₁ h₂ hneq hh₁ hh₂ u hu huX

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the very same ordinary
error bounds the unnormalized original-data tests, with no restriction on
the second multiplicative factor beyond positive-domain boundedness.
-/
theorem rawPhaseInnerCorrelations {error : ℝ → ℝ} {A X : ℝ}
    (hbound : InnerCorrelationBound error d.factors.P₀ A X)
    (hS : ∀ p ∈ d.factors.S₀, (p : ℝ) ≤ lam X ^ A)
    {R : ℕ} (χ : DirichletCharacter ℂ (c ^ R)) (θ : ℝ) (g : ℕ → ℂ)
    (hg : PositiveBoundedMultiplicative g)
    (haway : DistanceAtLeast ((1/2 : ℝ) * lam X ^ (-(1/4 : ℝ))) (θ * t))
    (r h₁ h₂ : ℤ) (hneq : h₁ ≠ h₂)
    (hh₁ : |(h₁ : ℝ)| ≤ shortGapRadius X)
    (hh₂ : |(h₂ : ℝ)| ≤ shortGapRadius X)
    (u : ℝ) (hu : Real.sqrt X ≤ u) (huX : u ≤ X) :
    ‖progressionCorrelationSum (rawPhaseTest d χ θ) g h₁ h₂ r 1 0 ⌊u⌋₊‖ / u ≤ error X ∧
    ‖progressionCorrelationSum (rawPhaseTest d χ θ) g h₁ h₂ r 1 ⌊u⌋₊ ⌊2*u⌋₊‖ / u ≤ error X := by
  simpa only [rawPhaseSumNorm] using
    phaseInnerCorrelations d hbound hS χ θ g hg haway r h₁ h₂ hneq hh₁ hh₂ u hu huX

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the finite exceptional set
is absorbed by one common prime cutoff before any characters are chosen.
-/
theorem exceptionalPrimesEventuallySmall :
    ∀ᶠ X : ℝ in atTop, ∀ p ∈ d.factors.S₀, (p : ℝ) ≤ lam X ^ (1 : ℝ) := by
  filter_upwards [lambdaTendsto.eventually_ge_atTop
    ((d.factors.S₀.sup id : ℕ) : ℝ)] with X hX
  intro p hp
  rw [Real.rpow_one]
  have hpbound : p ≤ d.factors.S₀.sup id := Finset.le_sup (f := id) hp
  have hpboundReal : (p : ℝ) ≤ ((d.factors.S₀.sup id : ℕ) : ℝ) := by
    exact_mod_cast hpbound
  exact hpboundReal.trans hX

/-- Paper: thm:res-partial (Theorem 3.19(ii)), a genuine uniform
`o(lambda^(-2))` for the actual partially active character tests. The common
threshold precedes the character modulus, character, frequency, arbitrary
second factor, all rounded short shifts and every inner real scale.
-/
theorem partialPhaseCorrelationDecay (hAS : TheoremASPartialUniform)
    (hhalf : d.factors.κ₀ ≠ (1/2 : ℝ)) :
    ∃ error : ℝ → ℝ, (∀ X : ℝ, 0 ≤ error X) ∧
      Tendsto (fun X => lam X ^ (2 : ℕ) * error X) atTop (𝓝 0) ∧
      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
        ∀ X : ℝ, X₀ ≤ X → ∀ R : ℕ, ∀ χ : DirichletCharacter ℂ (c ^ R),
          ∀ (θ : ℝ) (g : ℕ → ℂ), PositiveBoundedMultiplicative g →
          DistanceAtLeast ((1/2 : ℝ) * lam X ^ (-(1/4 : ℝ))) (θ * t) →
          ∀ (r h₁ h₂ : ℤ), h₁ ≠ h₂ →
            |(h₁ : ℝ)| ≤ shortGapRadius X → |(h₂ : ℝ)| ≤ shortGapRadius X →
            ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
              ‖progressionCorrelationSum (d.phasesTest χ θ) g h₁ h₂ r 1 0 ⌊u⌋₊‖ / u ≤ error X ∧
              ‖progressionCorrelationSum (d.phasesTest χ θ) g h₁ h₂ r 1 ⌊u⌋₊ ⌊2*u⌋₊‖ / u ≤ error X := by
  obtain ⟨B, hB, hM⟩ := mertensDensityOfActiveMertens
    d.factors.P₀_prime d.factors.active_mertens
  have hκone := LambertDigits.Correlation.Construction.mertensDensity_le_one hM
  obtain ⟨error, herror, hdecay, hsource⟩ := partialInnerCorrelationDecay hAS
    d.factors.κ₀ d.factors.κ₀_pos hκone hhalf
  obtain ⟨Xa, hXa, hbound⟩ := hsource 1 le_rfl B hB
  obtain ⟨Xs, hXs⟩ := eventually_atTop.mp (exceptionalPrimesEventuallySmall d)
  refine ⟨error, herror, hdecay, max Xa Xs, hXa.trans (le_max_left _ _), ?_⟩
  intro X hXX R χ θ g hg haway r h₁ h₂ hneq hh₁ hh₂ u hu huX
  exact phaseInnerCorrelations d
    (hbound X ((le_max_left _ _).trans hXX) d.factors.P₀ hM)
    (hXs X ((le_max_right _ _).trans hXX)) χ θ g hg haway
    r h₁ h₂ hneq hh₁ hh₂ u hu huX

/-- Paper: prop:half-import (Proposition E.16(i)) and thm:res-partial
(Theorem 3.19(ii)), an absolute mismatch constant and one common
`o(lambda^(-2))` error for every actual half-active phase test. The mismatch
uses the original active set and the literal upper endpoint.
-/
theorem halfPhaseCorrelationDecay (hHalf : HalfPolynomialCorrelationSource) :
    ∃ C_AS : ℝ, 0 < C_AS ∧ ∃ error : ℝ → ℝ,
      (∀ X : ℝ, 0 ≤ error X) ∧
      Tendsto (fun X => lam X ^ (2 : ℕ) * error X) atTop (𝓝 0) ∧
      ∀ {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t),
        d.factors.κ₀ = (1/2 : ℝ) → ∀ A' : ℝ, 1 ≤ A' →
        ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
            C_AS * Real.log (lam X) ≤ halfMismatch d.factors.P₀ A' X →
            ∀ R : ℕ, ∀ χ : DirichletCharacter ℂ (c ^ R),
              ∀ (θ : ℝ) (g : ℕ → ℂ), PositiveBoundedMultiplicative g →
              DistanceAtLeast ((1/2 : ℝ) * lam X ^ (-(1/4 : ℝ))) (θ * t) →
              ∀ (r h₁ h₂ : ℤ), h₁ ≠ h₂ →
                |(h₁ : ℝ)| ≤ shortGapRadius X → |(h₂ : ℝ)| ≤ shortGapRadius X →
                ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
                  ‖progressionCorrelationSum (d.phasesTest χ θ) g h₁ h₂ r 1 0 ⌊u⌋₊‖ / u ≤ error X ∧
                  ‖progressionCorrelationSum (d.phasesTest χ θ) g h₁ h₂ r 1 ⌊u⌋₊ ⌊2*u⌋₊‖ / u ≤ error X := by
  obtain ⟨C, hC, error, herror, hdecay, hsource⟩ := halfInnerCorrelationDecay hHalf
  refine ⟨C, hC, error, herror, hdecay, ?_⟩
  intro c t d hhalf A' hA'
  obtain ⟨B, hB, hM⟩ := mertensDensityOfActiveMertens
    d.factors.P₀_prime d.factors.active_mertens
  have hMhalf : MertensDensity d.factors.P₀ (1/2) B := by simpa [hhalf] using hM
  obtain ⟨Xa, hXa, hbound⟩ := hsource 1 le_rfl A' hA' B hB
  obtain ⟨Xs, hXs⟩ := eventually_atTop.mp (exceptionalPrimesEventuallySmall d)
  refine ⟨max Xa Xs, hXa.trans (le_max_left _ _), ?_⟩
  intro X hXX hdist R χ θ g hg haway r h₁ h₂ hneq hh₁ hh₂ u hu huX
  exact phaseInnerCorrelations d
    (hbound X ((le_max_left _ _).trans hXX) d.factors.P₀ hMhalf hdist)
    (hXs X ((le_max_right _ _).trans hXX)) χ θ g hg haway
    r h₁ h₂ hneq hh₁ hh₂ u hu huX

#print axioms positiveBoundedOfOneBounded
#print axioms activePrimeSumEq
#print axioms activePrimeSumNonnegative
#print axioms activePrimeSumMonotone
#print axioms mertensDensityOfActiveMertens
#print axioms phasePositiveBounded
#print axioms phaseInitialFactorNorm
#print axioms rawPhaseTestEq
#print axioms rawPhaseSumEq
#print axioms rawPhaseSumNorm
#print axioms phasePrimeValues
#print axioms phaseInnerCorrelations
#print axioms rawPhaseInnerCorrelations
#print axioms exceptionalPrimesEventuallySmall
#print axioms partialPhaseCorrelationDecay
#print axioms halfPhaseCorrelationDecay

end LambertDigits.Partial
