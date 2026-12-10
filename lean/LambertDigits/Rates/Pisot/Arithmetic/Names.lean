import LambertDigits.Rates.Pisot.Arithmetic.OuterPoint
import LambertDigits.Rates.Pisot.Arithmetic.RemainderSource
import LambertDigits.Pisot.Geometry.CubeAlphabet

noncomputable section
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Pisot
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Pisot.Transfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence.Exponential
open scoped Classical BigOperators

namespace LambertDigits.Rates.Pisot.Arithmetic
variable {a : ℕ} (d : MStarDataDiv a) (padding : ℝ)

set_option backward.isDefEq.respectTransparency false

/-- Genuine signed backward coordinates and actual cube itineraries. -/
def multiplicativeModelVector {a q : ℕ} (d : MStarDataDiv a) (padding : ℝ) (β : ℝ)
    (v : Fin q → ℝ) (kernel : ℕ → Fin q → ℝ) (Y s : ℕ)
    (w : multiplicativeRemainderCode d padding Y s) (x : multiplicativeField d padding Y)
    (r : multiplicativeDilation d padding Y) : Fin q → ℝ :=
  multiplicativeBackwardPoint d padding Y s w kernel x r +
    (∑ j : ↥(Ioc 0 (multiplicativeLPrime d padding Y)),
      ((a : ℝ) ^ x (multiplicativeForwardIndex d padding Y
          (multiplicativeSite d padding Y s r j)) *
        multiplicativeForwardCoefficient d padding Y s w r j) / β ^ (j : ℕ)) • v

/-- Genuine signed backward coordinates and actual cube itineraries. -/
def multiplicativeModelPoint {a q : ℕ} (d : MStarDataDiv a) (padding : ℝ) (β : ℝ)
    (v : Fin q → ℝ) (kernel : ℕ → Fin q → ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d padding Y))) (w z : ℕ)
    (r : multiplicativeDilation d padding Y) : Fin q → ℝ :=
  multiplicativeModelVector d padding β v kernel Y s.val
    (multiplicativeRemainderNatDecoder d padding Y s.val w)
    ((multiplicativeFieldCode d padding Y).decode z) r

/-- Genuine signed backward coordinates and actual cube itineraries. -/
def multiplicativeModelName {a q : ℕ} (d : MStarDataDiv a) (padding : ℝ) 
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (v : Fin q → ℝ)
    (kernel : ℕ → Fin q → ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℕ)
    (θ : CubeTheta q J) (s : Fin (frameworkModulus (multiplicativeD d padding Y))) (w z : ℕ)
    (r : multiplicativeDilation d padding Y) : Fin (multiplicativeEll d padding Y) → ℕ :=
  cubeWordCode (cubeItinerary A J hJ θ.val
    (torusQuotient (multiplicativeModelPoint d padding β v kernel Y s w z r))
    (multiplicativeEll d padding Y) 0)

/-- Genuine signed backward coordinates and actual cube itineraries. -/
theorem multiplicative_model_name_alphabet {a q : ℕ} (d : MStarDataDiv a) (padding : ℝ)
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (v : Fin q → ℝ)
    (kernel : ℕ → Fin q → ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℕ)
    (θ : CubeTheta q J) (s : Fin (frameworkModulus (multiplicativeD d padding Y))) (w z : ℕ)
    (r : multiplicativeDilation d padding Y) :
    multiplicativeModelName d padding A β v kernel J hJ Y θ s w z r ∈
      cubeFrameAlphabet A J hJ (multiplicativeEll d padding Y) θ := by
  exact (mem_cubeFrameAlphabet_iff _ _ _ _ _ _).mpr
    ⟨torusQuotient (multiplicativeModelPoint d padding β v kernel Y s w z r), rfl⟩

/-- Genuine signed backward coordinates and actual cube itineraries. -/
theorem multiplicative_model_name_measurable {a q : ℕ} (d : MStarDataDiv a) (padding : ℝ)
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (v : Fin q → ℝ)
    (kernel : ℕ → Fin q → ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d padding Y))) (w z : ℕ)
    (r : multiplicativeDilation d padding Y) (k : Fin (multiplicativeEll d padding Y)) :
    Measurable (fun θ => multiplicativeModelName d padding A β v kernel J hJ Y θ s w z r k) := by
  simpa only [multiplicativeModelName, cubeWordCode, cubeItinerary, Nat.zero_add,
    cubeFrameSymbols] using measurable_cubeFrameSymbols (q := q) A J hJ
      (torusQuotient (multiplicativeModelPoint d padding β v kernel Y s w z r)) k.val

/-- Genuine signed backward coordinates and actual cube itineraries. -/
theorem multiplicative_model_point_at_source {a q : ℕ} (d : MStarDataDiv a) (padding : ℝ)
    (β : ℝ) (v : Fin q → ℝ) (kernel : ℕ → Fin q → ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d padding Y))) (omega : ℕ) :
    multiplicativeModelPoint d padding β v kernel Y s
      (multiplicativeWNat d padding Y s omega) (multiplicativeZNat d padding Y s omega) =
      multiplicativeModelVector d padding β v kernel Y s.val
        ((multiplicativeProtocol d padding Y s.val).encode
          (multiplicativeSourceNat d padding Y s omega))
        (multiplicativeActualCount d padding Y (multiplicativeSourceNat d padding Y s omega)) := by
  funext r
  simp only [multiplicativeModelPoint, multiplicativeZNat,
    LambertDigits.Examples.Poisson.sources_code_decode_code, multiplicative_w_nat_decode]

end LambertDigits.Rates.Pisot.Arithmetic

#print axioms LambertDigits.Rates.Pisot.Arithmetic.multiplicative_model_name_alphabet
#print axioms LambertDigits.Rates.Pisot.Arithmetic.multiplicative_model_name_measurable
#print axioms LambertDigits.Rates.Pisot.Arithmetic.multiplicative_model_point_at_source
