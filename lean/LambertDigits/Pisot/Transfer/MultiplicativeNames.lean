import LambertDigits.Pisot.Transfer.MultiplicativeExteriorPoint
import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticRemainderSource
import LambertDigits.Pisot.Geometry.CubeAlphabet

/-! # One actual common-cut point and its multiplicative cube names

The forward scalar uses the original coefficients reconstructed from
the bilateral V/Q/Ecap record. The contracting point uses the same full
count field and the same record. No source index is stored in the model.
-/

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Transfer

set_option backward.isDefEq.respectTransparency false

def multiplicativeModelVector {a q : ℕ} (d : MStarData a) (eta c β : ℝ)
    (v : Fin q → ℝ) (kernel : ℕ → Fin q → ℝ) (Y s : ℕ)
    (w : multiplicativeRemainderCode d eta c Y s) (x : multiplicativeField eta c Y)
    (r : multiplicativeDilation Y) : Fin q → ℝ :=
  multiplicativeBackwardPoint d eta c Y s w kernel x r +
    (∑ j : ↥(Ioc 0 (multiplicativeLPrime eta c Y)),
      ((a : ℝ) ^ x (multiplicativeForwardIndex eta c Y
          (multiplicativeSite eta c Y s r j)) *
        multiplicativeForwardCoefficient d eta c Y s w r j) / β ^ (j : ℕ)) • v

def multiplicativeModelPoint {a q : ℕ} (d : MStarData a) (eta c β : ℝ)
    (v : Fin q → ℝ) (kernel : ℕ → Fin q → ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD Y))) (w z : ℕ)
    (r : multiplicativeDilation Y) : Fin q → ℝ :=
  multiplicativeModelVector d eta c β v kernel Y s.val
    (multiplicativeRemainderNatDecoder d eta c Y s.val w)
    ((multiplicativeFieldCode eta c Y).decode z) r

def multiplicativeModelName {a q : ℕ} (d : MStarData a) (eta c : ℝ)
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (v : Fin q → ℝ)
    (kernel : ℕ → Fin q → ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℕ)
    (θ : CubeTheta q J) (s : Fin (frameworkModulus (multiplicativeD Y))) (w z : ℕ)
    (r : multiplicativeDilation Y) : Fin (multiplicativeEll Y) → ℕ :=
  cubeWordCode (cubeItinerary A J hJ θ.val
    (torusQuotient (multiplicativeModelPoint d eta c β v kernel Y s w z r))
    (multiplicativeEll Y) 0)

theorem multiplicative_model_name_alphabet {a q : ℕ} (d : MStarData a)
    (eta c : ℝ) (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (v : Fin q → ℝ)
    (kernel : ℕ → Fin q → ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℕ)
    (θ : CubeTheta q J) (s : Fin (frameworkModulus (multiplicativeD Y))) (w z : ℕ)
    (r : multiplicativeDilation Y) :
    multiplicativeModelName d eta c A β v kernel J hJ Y θ s w z r ∈
      cubeFrameAlphabet A J hJ (multiplicativeEll Y) θ := by
  exact (mem_cubeFrameAlphabet_iff _ _ _ _ _ _).mpr
    ⟨torusQuotient (multiplicativeModelPoint d eta c β v kernel Y s w z r), rfl⟩

theorem multiplicative_model_name_measurable {a q : ℕ} (d : MStarData a)
    (eta c : ℝ) (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (v : Fin q → ℝ)
    (kernel : ℕ → Fin q → ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD Y))) (w z : ℕ)
    (r : multiplicativeDilation Y) (k : Fin (multiplicativeEll Y)) :
    Measurable (fun θ => multiplicativeModelName d eta c A β v kernel J hJ Y θ s w z r k) := by
  simpa only [multiplicativeModelName, cubeWordCode, cubeItinerary, Nat.zero_add,
    cubeFrameSymbols] using measurable_cubeFrameSymbols (q := q) A J hJ
      (torusQuotient (multiplicativeModelPoint d eta c β v kernel Y s w z r)) k.val

theorem multiplicative_model_point_at_source {a q : ℕ} (d : MStarData a)
    (eta c β : ℝ) (v : Fin q → ℝ) (kernel : ℕ → Fin q → ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD Y))) (omega : ℕ) :
    multiplicativeModelPoint d eta c β v kernel Y s
      (multiplicativeWNat d eta c Y s omega) (multiplicativeZNat d eta c Y s omega) =
      multiplicativeModelVector d eta c β v kernel Y s.val
        ((multiplicativeProtocol d eta c Y s.val).encode
          (multiplicativeSourceNat eta c Y s omega))
        (multiplicativeActualCount d eta c Y (multiplicativeSourceNat eta c Y s omega)) := by
  funext r
  simp only [multiplicativeModelPoint, multiplicativeZNat,
    LambertDigits.Examples.Poisson.sources_code_decode_code, multiplicative_w_nat_decode]

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.multiplicative_model_name_alphabet
#print axioms LambertDigits.Pisot.Transfer.multiplicative_model_name_measurable
#print axioms LambertDigits.Pisot.Transfer.multiplicative_model_point_at_source
