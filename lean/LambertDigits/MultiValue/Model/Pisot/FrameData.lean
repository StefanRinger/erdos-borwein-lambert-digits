import LambertDigits.MultiValue.Model.Pisot.Names
import LambertDigits.MultiValue.Model.Pisot.PivotRecord
import LambertDigits.Normality.Divergence.Pisot.FrameData
import LambertDigits.Pisot.Transfer.GeneralM2

noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical BigOperators Topology

namespace LambertDigits.MultiValue.Model.Pisot
open LambertDigits.Normality.Divergence.Pisot (matrixAlphabetK matrixAlphabetK_spec)

set_option backward.isDefEq.respectTransparency false

/-- The literal measurable frame on all natural output scales.
-/
def multiplicativeFrameworkScale {rank q : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) 
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (v : Fin q → ℝ)
    (kernel : ℕ → Fin q → ℝ) (theta : ℕ → ℝ) (P : ℕ → Exponential.SelectionParameters rank) (J : ℕ) (hJ : 0 < J) (X : ℝ) :
    FrameworkScale (CubeTheta q J) where
  D := multiplicativeD d ⌊X⌋₊
  ell := multiplicativeEll d ⌊X⌋₊
  p := multiplicativeMassNat d ⌊X⌋₊
  source := multiplicativeSourceNat d ⌊X⌋₊
  Z := multiplicativeZNat d ⌊X⌋₊
  zStar := multiplicativeZStarNat d ⌊X⌋₊
  W := multiplicativeWNat d ⌊X⌋₊
  restAlphabet := multiplicativeRemainderAlphabet d ⌊X⌋₊
  modelName := multiplicativeModelName d A β v kernel J hJ ⌊X⌋₊
  eta := multiplicativeEtaNat d theta P ⌊X⌋₊
  gain := multiplicativeGainNat d theta ⌊X⌋₊

/-- The literal measurable frame on all natural output scales.
-/
def multiplicativeFramework {rank q : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) 
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v : Fin q → ℝ) (kernel : ℕ → Fin q → ℝ) (x : UnitAddTorus (Fin q))
    (theta : ℕ → ℝ) (P : ℕ → Exponential.SelectionParameters rank) (J : ℕ) (hJ : 0 < J) : FrameworkData (CubeTheta q J) where
  a := cubeFrameSymbols A J hJ x
  K := matrixAlphabetK hA J hJ
  alphabet := cubeFrameAlphabet A J hJ
  scale := multiplicativeFrameworkScale d A β v kernel theta P J hJ
  h := Real.logb 2 β
  error := fun X => 4 / multiplicativeLambda d ⌊X⌋₊ ^ (4 : ℕ)
  gainError := fun X =>
    let S := multiplicativeFrameworkScale d A β v kernel theta P J hJ X
    max 0 (1 - S.middleGain / ((S.M : ℝ) * S.ell * Real.logb 2 β))

/-- The literal measurable frame on all natural output scales.
-/
theorem multiplicative_framework_alphabet_names {rank q : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v : Fin q → ℝ) (kernel : ℕ → Fin q → ℝ) (x : UnitAddTorus (Fin q))
    (theta : ℕ → ℝ) (P : ℕ → Exponential.SelectionParameters rank) (J : ℕ) (hJ : 0 < J) :
    ∀ r θ m, name ((multiplicativeFramework d hA v kernel x theta P J hJ).a θ) r m ∈
      (multiplicativeFramework d hA v kernel x theta P J hJ).alphabet r θ := by
  intro r θ m
  exact cubeFrameSymbols_word_mem_alphabet _ _ _ _ θ r m

/-- The literal measurable frame on all natural output scales.
-/
theorem multiplicative_framework_model_alphabet {rank q : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v : Fin q → ℝ) (kernel : ℕ → Fin q → ℝ) (x : UnitAddTorus (Fin q))
    (theta : ℕ → ℝ) (P : ℕ → Exponential.SelectionParameters rank) (J : ℕ) (hJ : 0 < J) (X : ℝ) :
    ∀ θ s w z r, ((multiplicativeFramework d hA v kernel x theta P J hJ).scale X).modelName
      θ s w z r ∈ (multiplicativeFramework d hA v kernel x theta P J hJ).alphabet
        (multiplicativeEll d ⌊X⌋₊) θ :=
  fun θ s w z r => multiplicative_model_name_alphabet d A β v kernel J hJ
    ⌊X⌋₊ θ s w z r

end LambertDigits.MultiValue.Model.Pisot

#print axioms LambertDigits.MultiValue.Model.Pisot.multiplicative_framework_alphabet_names
#print axioms LambertDigits.MultiValue.Model.Pisot.multiplicative_framework_model_alphabet
