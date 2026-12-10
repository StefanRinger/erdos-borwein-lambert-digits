import LambertDigits.Partial.GaussianUnitTruncation
import LambertDigits.Partial.GaussianUnitProductLimit
import LambertDigits.Partial.GaussianUnitEulerBounds
import LambertDigits.Partial.CappedPrimeProducts

/-! # The literal Gaussian unit density and its Euler product -/
noncomputable section
open Filter Finset LambertDigits.Applications.Classical
open scoped Classical BigOperators Topology NumberField
namespace LambertDigits.Partial

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
exact finite CRT evaluation of the actual capped unit-one event.
-/
theorem gaussianUnitCappedDensityEq (P k : ℕ) :
    gaussianUnitCappedDensity P k =
      ∏ p ∈ P.primesLE, gaussianUnitLocalCappedProbability p k := by
  change LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity
    (fun n => ∀ p ∈ P.primesLE, gaussianUnitExponentAllowed p
      (LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n))
    (∏ p ∈ P.primesLE, p ^ (k + 1)) = _
  have h := cappedValuationPredicateDensity P.primesLE
    (fun p hp => Nat.prime_of_mem_primesLE hp) k gaussianUnitExponentAllowed
  simpa only [gaussianUnitCappedDensity, gaussianUnitCappedPredicate,
    gaussianUnitLocalCappedProbability, gaussianUnitLocalTerm,
    cappedGeometricMean, ite_mul, one_mul, zero_mul] using h

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
with the prime cutoff fixed, the exact capped CRT probabilities converge
to the product of the full local valuation probabilities.
-/
theorem gaussianUnitCappedDensityFixedTendsto (P : ℕ) :
    Tendsto (gaussianUnitCappedDensity P) atTop (𝓝 (gaussianUnitFiniteProduct P)) := by
  have h := tendsto_finsetProd (x := atTop) P.primesLE
    (f := fun p k : ℕ => gaussianUnitLocalCappedProbability p k)
    (a := gaussianUnitLocalProbability)
    (fun p hp => gaussianUnitLocalCappedTendsto (Nat.prime_of_mem_primesLE hp).two_le)
  simpa only [gaussianUnitFiniteProduct, ← gaussianUnitCappedDensityEq] using h

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
after the valuation cutoff is removed, only the genuine large-prime square tail remains.
-/
theorem gaussianUnitFiniteProductDensityError (P : ℕ) (hP : 2 ≤ P) :
    |gaussianUnitDensity 1 - gaussianUnitFiniteProduct P| ≤
      LambertDigits.Binary.badTypePrimeTail P := by
  exact le_of_tendsto_of_tendsto
    (tendsto_const_nhds.sub (gaussianUnitCappedDensityFixedTendsto P)).abs
    (LambertDigits.Binary.badTypeError_tendsto_primeTail P)
    (Eventually.of_forall (fun k => gaussianUnitCappedDensityError P k hP))

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the exact finite local products converge to the literal original natural density.
-/
theorem gaussianUnitFiniteProductDensityTendsto :
    Tendsto gaussianUnitFiniteProduct atTop (𝓝 (gaussianUnitDensity 1)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hb : ∀ᶠ P : ℕ in atTop,
      |gaussianUnitFiniteProduct P - gaussianUnitDensity 1| ≤ LambertDigits.Binary.badTypePrimeTail P := by
    filter_upwards [eventually_ge_atTop 2] with P hP
    rw [abs_sub_comm]
    exact gaussianUnitFiniteProductDensityError P hP
  simpa only [Real.dist_eq] using squeeze_zero'
    (Eventually.of_forall (fun P => abs_nonneg
      (gaussianUnitFiniteProduct P - gaussianUnitDensity 1))) hb
    LambertDigits.Binary.badTypePrimeTail_tendsto_zero

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the actual original unit density equals the exact full Euler product.
-/
theorem gaussianUnitDensityOneEqProduct : gaussianUnitDensity 1 = gaussianUnitEulerProduct :=
  tendsto_nhds_unique gaussianUnitFiniteProductDensityTendsto gaussianUnitFiniteProductTendsto

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the original density in the exact displayed prime-subtype Euler-product form.
-/
theorem gaussianUnitDensityOneFormula :
    gaussianUnitDensity 1 = (4 / Real.pi^2) *
      (∑' k : ℕ, ((2:ℝ)⁻¹)^(3^k-1)) *
      (∏' p : {p : ℕ // p.Prime ∧ p % 4 = 3},
        ∑' k : ℕ, ((p.val:ℝ)⁻¹)^(2*(3^k-1))) := by
  have hprod : (∏' p : ℕ, gaussianInertEulerFactor p) =
      ∏' p : {p : ℕ // p.Prime ∧ p % 4 = 3}, gaussianUnitLocalSeries p.val 2 := by
    have hs : Function.mulSupport gaussianInertEulerFactor ⊆
        {p : ℕ | p.Prime ∧ p % 4 = 3} := by
      intro p hp
      by_contra hn
      change ¬(p.Prime ∧ p % 4 = 3) at hn
      apply hp
      unfold gaussianInertEulerFactor
      exact if_neg hn
    rw [← tprod_subtype_eq_of_mulSupport_subset hs]
    apply tprod_congr
    intro p
    unfold gaussianInertEulerFactor
    exact if_pos p.property
  rw [gaussianUnitDensityOneEqProduct, gaussianUnitEulerProduct, hprod]
  simp only [gaussianUnitLocalSeries, one_mul, Nat.cast_ofNat]
  ring

/-- Paper: cor:galois-ternary (Corollary G.6), the literal
original Gaussian unit-one density lies in the displayed strict decimal interval.
-/
theorem gaussianUnitDensityOneInterval :
    (51471917/10^8:ℝ) < gaussianUnitDensity 1 ∧
      gaussianUnitDensity 1 < (51471918/10^8:ℝ) := by
  rw [gaussianUnitDensityOneEqProduct]
  exact gaussianUnitEulerProductInterval

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
existence and exact value of the original arithmetic natural density.
-/
theorem gaussianOriginalUnitOneNatural :
    Tendsto (LambertDigits.Resonance.ZeroBlocks.predicateProportion
      (fun n => ordCompl[3] (idealDivisorCount GaussianNumberField n) = 1))
      atTop (𝓝 gaussianUnitEulerProduct) := by
  simpa only [gaussianUnitDensityOneEqProduct] using gaussianUnitDensityNatural 1

end LambertDigits.Partial
#print axioms LambertDigits.Partial.gaussianUnitCappedDensityEq
#print axioms LambertDigits.Partial.gaussianUnitCappedDensityFixedTendsto
#print axioms LambertDigits.Partial.gaussianUnitFiniteProductDensityError
#print axioms LambertDigits.Partial.gaussianUnitFiniteProductDensityTendsto
#print axioms LambertDigits.Partial.gaussianUnitDensityOneEqProduct
#print axioms LambertDigits.Partial.gaussianUnitDensityOneFormula
#print axioms LambertDigits.Partial.gaussianUnitDensityOneInterval
#print axioms LambertDigits.Partial.gaussianOriginalUnitOneNatural
