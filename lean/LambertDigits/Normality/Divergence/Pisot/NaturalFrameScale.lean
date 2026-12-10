import LambertDigits.Normality.Divergence.Pisot.FrameData

noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical BigOperators Topology

namespace LambertDigits.Normality.Divergence.Pisot

/-- Paper: thm:J (Theorem 7.1), the literal measurable frame on all natural output scales. -/
def multiplicativeNatFrameworkScale {a q : ℕ} (d : MStarDataDiv a) 
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (v : Fin q → ℝ)
    (kernel : ℕ → Fin q → ℝ) (κ : ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℕ) :
    FrameworkScale (CubeTheta q J) where
  D := multiplicativeD d Y
  ell := multiplicativeEll d Y
  p := multiplicativeMassNat d Y
  source := multiplicativeSourceNat d Y
  Z := multiplicativeZNat d Y
  zStar := multiplicativeZStarNat d Y
  W := multiplicativeWNat d Y
  restAlphabet := multiplicativeRemainderAlphabet d Y
  modelName := multiplicativeModelName d A β v kernel J hJ Y
  eta := multiplicativeEtaNat d β κ Y
  gain := multiplicativeGainNat d β κ Y

/-- Paper: thm:J (Theorem 7.1), the literal measurable frame on all natural output scales. -/
theorem multiplicative_framework_scale_nat_cast {a q : ℕ} (d : MStarDataDiv a)
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (v : Fin q → ℝ)
    (kernel : ℕ → Fin q → ℝ) (κ : ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℕ) :
    multiplicativeFrameworkScale d A β v kernel κ J hJ (Y : ℝ) =
      multiplicativeNatFrameworkScale d A β v kernel κ J hJ Y := by
  change multiplicativeNatFrameworkScale d A β v kernel κ J hJ ⌊(Y : ℝ)⌋₊ = _
  rw [Nat.floor_natCast]

end LambertDigits.Normality.Divergence.Pisot

#print axioms LambertDigits.Normality.Divergence.Pisot.multiplicative_framework_scale_nat_cast
