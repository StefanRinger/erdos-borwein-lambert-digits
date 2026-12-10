import LambertDigits.Pisot.Transfer.MultiplicativeNames
import LambertDigits.Pisot.Transfer.MultiplicativeRecord
import LambertDigits.Pisot.Transfer.GeneralM2

/-!
# The literal multiplicative measurable frame on natural scales

All data are fixed by the actual bilateral sieve coupling and its finite
V/Q/Ecap record. At real arguments the natural scale is read by `floor`;
the frame is applied on the proved scale set `natScales`.
-/

noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

set_option backward.isDefEq.respectTransparency false

def matrixAlphabetK {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) (J : ℕ) (hJ : 0 < J) : ℕ → ℕ :=
  Classical.choose (matrix_frame_alphabet hA J hJ)

theorem matrixAlphabetK_spec {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) (J : ℕ) (hJ : 0 < J) :
    (∀ r, 1 ≤ matrixAlphabetK hA J hJ r) ∧
      (∀ r θ, (cubeFrameAlphabet A J hJ r θ).card ≤ matrixAlphabetK hA J hJ r) ∧
      Tendsto (fun r : ℕ => Real.logb 2 (matrixAlphabetK hA J hJ r : ℝ) / (r : ℝ))
        atTop (𝓝 (Real.logb 2 β)) :=
  Classical.choose_spec (matrix_frame_alphabet hA J hJ)

def multiplicativeFrameworkScale {a q : ℕ} (d : MStarData a) (eta c : ℝ)
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (v : Fin q → ℝ)
    (kernel : ℕ → Fin q → ℝ) (κ : ℝ) (J : ℕ) (hJ : 0 < J) (X : ℝ) :
    FrameworkScale (CubeTheta q J) where
  D := multiplicativeD ⌊X⌋₊
  ell := multiplicativeEll ⌊X⌋₊
  p := multiplicativeMassNat d eta c ⌊X⌋₊
  source := multiplicativeSourceNat eta c ⌊X⌋₊
  Z := multiplicativeZNat d eta c ⌊X⌋₊
  zStar := multiplicativeZStarNat eta c ⌊X⌋₊
  W := multiplicativeWNat d eta c ⌊X⌋₊
  restAlphabet := multiplicativeRemainderAlphabet d eta c ⌊X⌋₊
  modelName := multiplicativeModelName d eta c A β v kernel J hJ ⌊X⌋₊
  eta := multiplicativeEtaNat d eta c β κ ⌊X⌋₊
  gain := multiplicativeGainNat d eta c β κ ⌊X⌋₊

def multiplicativeFramework {a q : ℕ} (d : MStarData a) (eta c : ℝ)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v : Fin q → ℝ) (kernel : ℕ → Fin q → ℝ) (x : UnitAddTorus (Fin q))
    (κ : ℝ) (J : ℕ) (hJ : 0 < J) : FrameworkData (CubeTheta q J) where
  a := cubeFrameSymbols A J hJ x
  K := matrixAlphabetK hA J hJ
  alphabet := cubeFrameAlphabet A J hJ
  scale := multiplicativeFrameworkScale d eta c A β v kernel κ J hJ
  h := Real.logb 2 β
  error := fun X => 4 / multiplicativeLambda ⌊X⌋₊ ^ (4 : ℕ)
  gainError := fun X =>
    let S := multiplicativeFrameworkScale d eta c A β v kernel κ J hJ X
    max 0 (1 - S.middleGain / ((S.M : ℝ) * S.ell * Real.logb 2 β))

theorem multiplicative_framework_alphabet_names {a q : ℕ} (d : MStarData a)
    (eta c : ℝ) {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v : Fin q → ℝ) (kernel : ℕ → Fin q → ℝ) (x : UnitAddTorus (Fin q))
    (κ : ℝ) (J : ℕ) (hJ : 0 < J) :
    ∀ r θ m, name ((multiplicativeFramework d eta c hA v kernel x κ J hJ).a θ) r m ∈
      (multiplicativeFramework d eta c hA v kernel x κ J hJ).alphabet r θ := by
  intro r θ m
  exact cubeFrameSymbols_word_mem_alphabet _ _ _ _ θ r m

theorem multiplicative_framework_model_alphabet {a q : ℕ} (d : MStarData a)
    (eta c : ℝ) {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v : Fin q → ℝ) (kernel : ℕ → Fin q → ℝ) (x : UnitAddTorus (Fin q))
    (κ : ℝ) (J : ℕ) (hJ : 0 < J) (X : ℝ) :
    ∀ θ s w z r, ((multiplicativeFramework d eta c hA v kernel x κ J hJ).scale X).modelName
      θ s w z r ∈ (multiplicativeFramework d eta c hA v kernel x κ J hJ).alphabet
        (multiplicativeEll ⌊X⌋₊) θ :=
  fun θ s w z r => multiplicative_model_name_alphabet d eta c A β v kernel J hJ
    ⌊X⌋₊ θ s w z r

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.multiplicative_framework_alphabet_names
#print axioms LambertDigits.Pisot.Transfer.multiplicative_framework_model_alphabet
