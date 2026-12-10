import LambertDigits.Pisot.Transfer.MultiplicativeFrameworkData

/-! # A whole-structure natural-scale adapter for the literal frame data -/

noncomputable section
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry
namespace LambertDigits.Pisot.Transfer

def multiplicativeNatFrameworkScale {a q : ℕ} (d : MStarData a) (eta c : ℝ)
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (v : Fin q → ℝ)
    (kernel : ℕ → Fin q → ℝ) (κ : ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℕ) :
    FrameworkScale (CubeTheta q J) where
  D := multiplicativeD Y
  ell := multiplicativeEll Y
  p := multiplicativeMassNat d eta c Y
  source := multiplicativeSourceNat eta c Y
  Z := multiplicativeZNat d eta c Y
  zStar := multiplicativeZStarNat eta c Y
  W := multiplicativeWNat d eta c Y
  restAlphabet := multiplicativeRemainderAlphabet d eta c Y
  modelName := multiplicativeModelName d eta c A β v kernel J hJ Y
  eta := multiplicativeEtaNat d eta c β κ Y
  gain := multiplicativeGainNat d eta c β κ Y

theorem multiplicative_framework_scale_nat_cast {a q : ℕ} (d : MStarData a)
    (eta c : ℝ) (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (v : Fin q → ℝ)
    (kernel : ℕ → Fin q → ℝ) (κ : ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℕ) :
    multiplicativeFrameworkScale d eta c A β v kernel κ J hJ (Y : ℝ) =
      multiplicativeNatFrameworkScale d eta c A β v kernel κ J hJ Y := by
  change multiplicativeNatFrameworkScale d eta c A β v kernel κ J hJ ⌊(Y : ℝ)⌋₊ = _
  rw [Nat.floor_natCast]

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.multiplicative_framework_scale_nat_cast
