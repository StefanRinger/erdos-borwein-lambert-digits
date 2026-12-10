import LambertDigits.Partial.GaussianUnitLocalProbabilities
import LambertDigits.Partial.GaussianUnitEulerProduct

/-! # Factorization of finite exact Gaussian local probabilities -/
noncomputable section
open Filter Finset
open scoped Classical BigOperators Topology
namespace LambertDigits.Partial

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the finite product of the exact full local geometric probabilities.
-/
def gaussianUnitFiniteProduct (P : ℕ) : ℝ :=
  ∏ p ∈ P.primesLE, gaussianUnitLocalProbability p

private theorem gaussianUnitOddLocalFactor {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    gaussianUnitLocalProbability p =
      (1-((p:ℝ)⁻¹)^2) * gaussianInertEulerFactor p := by
  by_cases hmod : p % 4 = 1
  · rw [gaussianUnitLocalProbabilitySplit hmod]
    have hnot : ¬p % 4 = 3 := by omega
    simp only [gaussianInertEulerFactor, hp, hnot, and_false, ite_false, mul_one]
  · have hodd := hp.mod_two_eq_one_iff_ne_two.mpr hp2
    have hp3 : p % 4 = 3 := by omega
    rw [gaussianUnitLocalProbabilityInert hp.two_le hp3]
    simp only [gaussianInertEulerFactor, hp, hp3, and_self, ite_true]

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the exact finite CRT product factors into its ramified, odd squarefree and inert parts.
-/
theorem gaussianUnitFiniteProductEq {P : ℕ} (hP : 2 ≤ P) :
    gaussianUnitFiniteProduct P =
      (1/2:ℝ) * gaussianUnitLocalSeries 2 1 *
        (∏ p ∈ P.primesLE.erase 2, (1-((p:ℝ)⁻¹)^2)) *
        (∏ p ∈ P.primesLE, gaussianInertEulerFactor p) := by
  have htwo : 2 ∈ P.primesLE := Nat.mem_primesLE.mpr ⟨hP, Nat.prime_two⟩
  have hprod : (∏ p ∈ P.primesLE.erase 2, gaussianUnitLocalProbability p) =
      (∏ p ∈ P.primesLE.erase 2, (1-((p:ℝ)⁻¹)^2)) *
        (∏ p ∈ P.primesLE.erase 2, gaussianInertEulerFactor p) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    exact gaussianUnitOddLocalFactor
      (Nat.prime_of_mem_primesLE (mem_erase.mp hp).2) (mem_erase.mp hp).1
  have hinert : (∏ p ∈ P.primesLE.erase 2, gaussianInertEulerFactor p) =
      ∏ p ∈ P.primesLE, gaussianInertEulerFactor p := by
    have h := Finset.mul_prod_erase P.primesLE gaussianInertEulerFactor htwo
    simpa [gaussianInertEulerFactor] using h
  rw [gaussianUnitFiniteProduct, ← Finset.mul_prod_erase _ _ htwo,
    gaussianUnitLocalProbabilityTwo, hprod, hinert]
  ring

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the retained inert product is exactly the corresponding ordinary natural partial product.
-/
theorem gaussianInertPrimeProductEqRange (P : ℕ) :
    (∏ p ∈ P.primesLE, gaussianInertEulerFactor p) =
      ∏ p ∈ range (P + 1), gaussianInertEulerFactor p := by
  rw [Nat.primesLE_eq_filter_range, Finset.prod_filter]
  apply prod_congr rfl
  intro p hp
  by_cases hprime : p.Prime
  · simp only [hprime, ite_true]
  · simp only [hprime, ite_false, gaussianInertEulerFactor, false_and]

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the exact retained inert products converge to the already proved infinite Euler product.
-/
theorem gaussianInertPrimeProductTendsto :
    Tendsto (fun P : ℕ => ∏ p ∈ P.primesLE, gaussianInertEulerFactor p) atTop
      (𝓝 (∏' p : ℕ, gaussianInertEulerFactor p)) := by
  have h := gaussianInertEulerHasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
  rw [gaussianInertEulerHasProd.tprod_eq]
  exact h.congr' (Eventually.of_forall (fun P => (gaussianInertPrimeProductEqRange P).symm))

end LambertDigits.Partial
#print axioms LambertDigits.Partial.gaussianUnitFiniteProductEq
#print axioms LambertDigits.Partial.gaussianInertPrimeProductEqRange
#print axioms LambertDigits.Partial.gaussianInertPrimeProductTendsto
