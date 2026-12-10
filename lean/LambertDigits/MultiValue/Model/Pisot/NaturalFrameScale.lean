import LambertDigits.MultiValue.Model.Pisot.FrameData

noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical BigOperators Topology

namespace LambertDigits.MultiValue.Model.Pisot

/-- The literal measurable frame on all natural output scales.
-/
def multiplicativeNatFrameworkScale {rank q : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) 
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (v : Fin q → ℝ)
    (kernel : ℕ → Fin q → ℝ) (theta : ℕ → ℝ) (P : ℕ → Exponential.SelectionParameters rank) (J : ℕ) (hJ : 0 < J) (Y : ℕ) :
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
  eta := multiplicativeEtaNat d theta P Y
  gain := multiplicativeGainNat d theta Y

/-- The literal measurable frame on all natural output scales.
-/
theorem multiplicative_framework_scale_nat_cast {rank q : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (v : Fin q → ℝ)
    (kernel : ℕ → Fin q → ℝ) (theta : ℕ → ℝ) (P : ℕ → Exponential.SelectionParameters rank) (J : ℕ) (hJ : 0 < J) (Y : ℕ) :
    multiplicativeFrameworkScale d A β v kernel theta P J hJ (Y : ℝ) =
      multiplicativeNatFrameworkScale d A β v kernel theta P J hJ Y := by
  change multiplicativeNatFrameworkScale d A β v kernel theta P J hJ ⌊(Y : ℝ)⌋₊ = _
  rw [Nat.floor_natCast]

end LambertDigits.MultiValue.Model.Pisot

#print axioms LambertDigits.MultiValue.Model.Pisot.multiplicative_framework_scale_nat_cast
