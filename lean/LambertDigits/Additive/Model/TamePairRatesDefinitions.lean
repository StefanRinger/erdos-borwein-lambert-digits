import LambertDigits.Additive.Model.TameExceptions
import LambertDigits.Additive.Model.TameDistantPairs
import LambertDigits.Arithmetic.Model.CollisionTransferRates

/-!
# The concrete error quantities of the sharp f-pair transfer

The source boundary costs C times the existing logarithmic partner
boundary. Coupling costs the reading length LPrime, including the new
large prime squares. Both quantities are estimated for fixed C.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model.TameModel

def collisionBoundary_f (C : ℕ) (u : ℝ) (L : ℕ) : ℝ :=
  (C : ℝ) * LambertDigits.Arithmetic.Model.PaperArray.collisionBoundary u L

def dilationCollisionMean_f (f : ℕ → ℕ) (Y η : ℝ) : ℝ :=
  (∑ d ∈ words Y η, C_f f (N Y / d)) / M Y η

def collisionBoundaryMean_f (C : ℕ) (Y η : ℝ) : ℝ :=
  (∑ d ∈ words Y η,
    collisionBoundary_f C (N Y / d) (TameParameters.LPrime C Y)) / M Y η

def pairCouplingError_f (C : ℕ) (Y : ℝ) : ℝ :=
  (TameParameters.LPrime C Y : ℝ) *
    (4 / lambda Y ^ 4 + restCapMass C Y + squareMass C Y)

end LambertDigits.Additive.Model.TameModel
