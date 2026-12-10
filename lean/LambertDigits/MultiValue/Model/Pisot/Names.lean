import LambertDigits.MultiValue.Model.Pisot.OuterPoint
import LambertDigits.MultiValue.Model.Pisot.RemainderSource
import LambertDigits.Pisot.Geometry.CubeAlphabet

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Pisot.Transfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.MultiValue.Model.Exponential
open scoped Classical BigOperators

namespace LambertDigits.MultiValue.Model.Pisot
variable {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)

set_option backward.isDefEq.respectTransparency false

/-- Genuine signed backward coordinates and actual cube itineraries.
-/
def multiplicativeModelVector {rank q : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) (β : ℝ)
    (v : Fin q → ℝ) (kernel : ℕ → Fin q → ℝ) (Y s : ℕ)
    (w : multiplicativeRemainderCode d Y s) (x : multiplicativeField d Y)
    (r : multiplicativeDilation d Y) : Fin q → ℝ :=
  multiplicativeBackwardPoint d Y s w kernel x r +
    (∑ j : ↥(Ioc 0 (multiplicativeLPrime d Y)),
      ((∏ b : Fin rank, (a b : ℝ) ^ x (multiplicativeForwardIndex d Y
          (multiplicativeSite d Y s r j), b)) *
        multiplicativeForwardCoefficient d Y s w r j) / β ^ (j : ℕ)) • v

/-- Genuine signed backward coordinates and actual cube itineraries.
-/
def multiplicativeModelPoint {rank q : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) (β : ℝ)
    (v : Fin q → ℝ) (kernel : ℕ → Fin q → ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d Y))) (w z : ℕ)
    (r : multiplicativeDilation d Y) : Fin q → ℝ :=
  multiplicativeModelVector d β v kernel Y s.val
    (multiplicativeRemainderNatDecoder d Y s.val w)
    ((multiplicativeFieldCode d Y).decode z) r

/-- Genuine signed backward coordinates and actual cube itineraries.
-/
def multiplicativeModelName {rank q : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) 
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (v : Fin q → ℝ)
    (kernel : ℕ → Fin q → ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℕ)
    (θ : CubeTheta q J) (s : Fin (frameworkModulus (multiplicativeD d Y))) (w z : ℕ)
    (r : multiplicativeDilation d Y) : Fin (multiplicativeEll d Y) → ℕ :=
  cubeWordCode (cubeItinerary A J hJ θ.val
    (torusQuotient (multiplicativeModelPoint d β v kernel Y s w z r))
    (multiplicativeEll d Y) 0)

/-- Genuine signed backward coordinates and actual cube itineraries.
-/
theorem multiplicative_model_name_alphabet {rank q : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (v : Fin q → ℝ)
    (kernel : ℕ → Fin q → ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℕ)
    (θ : CubeTheta q J) (s : Fin (frameworkModulus (multiplicativeD d Y))) (w z : ℕ)
    (r : multiplicativeDilation d Y) :
    multiplicativeModelName d A β v kernel J hJ Y θ s w z r ∈
      cubeFrameAlphabet A J hJ (multiplicativeEll d Y) θ := by
  exact (mem_cubeFrameAlphabet_iff _ _ _ _ _ _).mpr
    ⟨torusQuotient (multiplicativeModelPoint d β v kernel Y s w z r), rfl⟩

/-- Genuine signed backward coordinates and actual cube itineraries.
-/
theorem multiplicative_model_name_measurable {rank q : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (v : Fin q → ℝ)
    (kernel : ℕ → Fin q → ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d Y))) (w z : ℕ)
    (r : multiplicativeDilation d Y) (k : Fin (multiplicativeEll d Y)) :
    Measurable (fun θ => multiplicativeModelName d A β v kernel J hJ Y θ s w z r k) := by
  simpa only [multiplicativeModelName, cubeWordCode, cubeItinerary, Nat.zero_add,
    cubeFrameSymbols] using measurable_cubeFrameSymbols (q := q) A J hJ
      (torusQuotient (multiplicativeModelPoint d β v kernel Y s w z r)) k.val

/-- Genuine signed backward coordinates and actual cube itineraries.
-/
theorem multiplicative_model_point_at_source {rank q : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (β : ℝ) (v : Fin q → ℝ) (kernel : ℕ → Fin q → ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d Y))) (omega : ℕ) :
    multiplicativeModelPoint d β v kernel Y s
      (multiplicativeWNat d Y s omega) (multiplicativeZNat d Y s omega) =
      multiplicativeModelVector d β v kernel Y s.val
        ((multiplicativeProtocol d Y s.val).encode
          (multiplicativeSourceNat d Y s omega))
        (multiplicativeActualCount d Y (multiplicativeSourceNat d Y s omega)) := by
  funext r
  simp only [multiplicativeModelPoint, multiplicativeZNat,
    LambertDigits.Examples.Poisson.sources_code_decode_code, multiplicative_w_nat_decode]

end LambertDigits.MultiValue.Model.Pisot

#print axioms LambertDigits.MultiValue.Model.Pisot.multiplicative_model_name_alphabet
#print axioms LambertDigits.MultiValue.Model.Pisot.multiplicative_model_name_measurable
#print axioms LambertDigits.MultiValue.Model.Pisot.multiplicative_model_point_at_source
