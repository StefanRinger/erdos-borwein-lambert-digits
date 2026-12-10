import LambertDigits.Pairs.Arithmetic.ArithmeticInterfaceJointRestoration
import LambertDigits.Pairs.Arithmetic.UnitWindowGrid
import LambertDigits.Poisson.Hits.MomentsVectorMass
import LambertDigits.Binary.ExactPhasesNormalization

/-! # Actual marked counting vectors on the original phase samples -/
noncomputable section
open Finset Filter MeasureTheory LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Classical Topology NNReal
namespace LambertDigits.Pairs.Arithmetic
open LambertDigits.NumberFields.Galois LambertDigits.NumberFields.Galois.PartiallyActiveUWindowTransfer
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
The literal source count at height m+j and exponent subcell rho, encoded
by its physical integer height r*(m+j)-rho. -/
def markedHeightCount (r R m j ρ : ℕ) (γ : Fin ((c ^ r) ^ R)) : ℕ :=
  allCount d r R ((r : ℤ) * (m + j) - ρ) γ

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
The complete centered physical counting vector; retaining every residue
also retains the unit classes without a source congruence restriction. -/
def centeredMarkedCounts (r R H m : ℕ) : Fin ((2 * (r * H)) * ((c ^ r) ^ R)) → ℕ :=
  fun i => allCount d r R ((r : ℤ) * m +
    CAPWindow.offset (r * H) (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). -/
def centeredMarkedRates (r R H ψ : ℕ) :
    Fin ((2 * (r * H)) * ((c ^ r) ^ R)) → ℝ≥0 :=
  fun i => ⟨(t : ℝ) / r * d.classDensity r R
    (finProdFinEquiv.symm i).2.val
    (d.phaseIndex (-(r : ℤ) * ψ -
      CAPWindow.offset (r * H) (finProdFinEquiv.symm i).1)),
    (PartiallyActiveClassField.limitRate_bounds d r R _ _).1⟩

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). -/
def centeredMarkedTest (r R H : ℕ)
    (θ : Fin ((2 * (r * H)) * ((c ^ r) ^ R)) → ℝ) (m : ℕ) : ℂ :=
  windowVectorTest θ (centeredMarkedCounts d r R H m)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). -/
theorem centeredMarkedTestNorm (r R H : ℕ)
    (θ : Fin ((2 * (r * H)) * ((c ^ r) ^ R)) → ℝ) (m : ℕ) :
    ‖centeredMarkedTest d r R H θ m‖ = 1 := by
  unfold centeredMarkedTest windowVectorTest
  exact LambertDigits.Digits.Laws.norm_expI _

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
A probability law on every scale, exactly the original uniform finite
sample whenever that sample is nonempty. -/
def uniformCountLaw {k : ℕ} (s : Finset ℕ) (a : ℕ → Fin k → ℕ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin k)) :=
  if hs : s.Nonempty then finsetVectorDistribution s hs a
  else finsetVectorDistribution {0} (by simp) a

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). -/
theorem uniformCountLawEq {k : ℕ} (s : Finset ℕ) (hs : s.Nonempty)
    (a : ℕ → Fin k → ℕ) : uniformCountLaw s a = finsetVectorDistribution s hs a := by
  simp [uniformCountLaw, hs]

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
This is the literal reciprocal-cardinality law on (Y,2Y] in the original
phase modulo t/gcd(r,t), with a harmless value at empty small scales. -/
def centeredMarkedPhaseLaw (r R H ψ : ℕ) (Y : ℝ) :=
  uniformCountLaw (LambertDigits.Binary.phasePositions (LambertDigits.Binary.phasePeriod r t) ψ Y)
    (centeredMarkedCounts d r R H)

end LambertDigits.Pairs.Arithmetic
