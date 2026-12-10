import LambertDigits.Foundations.Analytic.PaperRetainedEdgeBridge
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.NumericalBins

noncomputable section
open Finset LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Paper: as:parametric, the graph's actual pair
catalog and the original numerical-bin eligibility coincide on the real row catalog.
-/
theorem paperBinPairActiveIffNumerical (h : ℕ) (W L η : ℝ)
    (hh : 0<h) (hL : 1≤L) (hW : 1≤W) (hshift : (h:ℝ)≤L^(1/100:ℝ))
    (j : ℤ) (hj : j∈paddingBinIndices L η) (d q : ℕ)
    (hd : d∈primeTupleDivisors
      (paperCenteredPrimeBands (L^(199/200:ℝ)) W (primeSupplyCount W L)))
    (hq : q∈boundedPaddingDivisors (truncatedPaddingSupply L) ⌊100*Real.log L⌋₊) :
    paperBinPairActive h W L η hh hL hW hshift j d q ↔
      numericalBinEligible L η j d q := by
  have hqr := (mem_filter.mp hq).1
  have hqc := (mem_filter.mp hq).2
  change (d,q)∈primeFamilyPairs
    (paperCenteredPrimeBands (L^(199/200:ℝ)) W (primeSupplyCount W L))
    (truncatedPaddingSupply L) ⌊100*Real.log L⌋₊ (graphEligible L η j) ↔ _
  rw [mem_primeFamilyPairs]
  simp only [hd,hqr,hqc,true_and,graphEligible,numericalBinEligible,hj]
  tauto

/-- Paper: as:parametric, the symmetric directed gate
is exactly the original q-dependent progression mask at the lower endpoint.
-/
theorem paperProgressionGateIffMask (h ℓ b d q : ℕ)
    (hh : 0<h) (hd : 0<d) (hq : 0<q) (n : ℤ) :
    progressionEdgeGate h ℓ b d n (n+(h*q*d:ℕ)) ↔
      (n:ZMod ℓ)=(b:ZMod ℓ)*((q*d:ℕ):ZMod ℓ) := by
  rw [progressionEdgeGate_on_edge h ℓ b d q hh hd hq n,
    ← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_natCast,Int.cast_mul,Nat.cast_mul,mul_assoc]

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperBinPairActiveIffNumerical
#print axioms LambertDigits.Foundations.Analytic.paperProgressionGateIffMask
