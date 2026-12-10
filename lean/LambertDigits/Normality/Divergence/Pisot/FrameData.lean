import LambertDigits.Normality.Divergence.Pisot.Names
import LambertDigits.Normality.Divergence.Pisot.PivotRecord
import LambertDigits.Pisot.Transfer.GeneralM2

noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical BigOperators Topology

namespace LambertDigits.Normality.Divergence.Pisot

set_option backward.isDefEq.respectTransparency false

/-- Paper: thm:J (Theorem 7.1), the literal measurable frame on all natural output scales. -/
def matrixAlphabetK {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) (J : ℕ) (hJ : 0 < J) : ℕ → ℕ :=
  Classical.choose (matrix_frame_alphabet hA J hJ)

/-- Paper: thm:J (Theorem 7.1), the literal measurable frame on all natural output scales. -/
theorem matrixAlphabetK_spec {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) (J : ℕ) (hJ : 0 < J) :
    (∀ r, 1 ≤ matrixAlphabetK hA J hJ r) ∧
      (∀ r θ, (cubeFrameAlphabet A J hJ r θ).card ≤ matrixAlphabetK hA J hJ r) ∧
      Tendsto (fun r : ℕ => Real.logb 2 (matrixAlphabetK hA J hJ r : ℝ) / (r : ℝ))
        atTop (𝓝 (Real.logb 2 β)) :=
  Classical.choose_spec (matrix_frame_alphabet hA J hJ)

/-- Paper: thm:J (Theorem 7.1), the literal measurable frame on all natural output scales. -/
def multiplicativeFrameworkScale {a q : ℕ} (d : MStarDataDiv a) 
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (v : Fin q → ℝ)
    (kernel : ℕ → Fin q → ℝ) (κ : ℝ) (J : ℕ) (hJ : 0 < J) (X : ℝ) :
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
  eta := multiplicativeEtaNat d β κ ⌊X⌋₊
  gain := multiplicativeGainNat d β κ ⌊X⌋₊

/-- Paper: thm:J (Theorem 7.1), the literal measurable frame on all natural output scales. -/
def multiplicativeFramework {a q : ℕ} (d : MStarDataDiv a) 
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v : Fin q → ℝ) (kernel : ℕ → Fin q → ℝ) (x : UnitAddTorus (Fin q))
    (κ : ℝ) (J : ℕ) (hJ : 0 < J) : FrameworkData (CubeTheta q J) where
  a := cubeFrameSymbols A J hJ x
  K := matrixAlphabetK hA J hJ
  alphabet := cubeFrameAlphabet A J hJ
  scale := multiplicativeFrameworkScale d A β v kernel κ J hJ
  h := Real.logb 2 β
  error := fun X => 4 / multiplicativeLambda d ⌊X⌋₊ ^ (4 : ℕ)
  gainError := fun X =>
    let S := multiplicativeFrameworkScale d A β v kernel κ J hJ X
    max 0 (1 - S.middleGain / ((S.M : ℝ) * S.ell * Real.logb 2 β))

/-- Paper: thm:J (Theorem 7.1), the literal measurable frame on all natural output scales. -/
theorem multiplicative_framework_alphabet_names {a q : ℕ} (d : MStarDataDiv a)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v : Fin q → ℝ) (kernel : ℕ → Fin q → ℝ) (x : UnitAddTorus (Fin q))
    (κ : ℝ) (J : ℕ) (hJ : 0 < J) :
    ∀ r θ m, name ((multiplicativeFramework d hA v kernel x κ J hJ).a θ) r m ∈
      (multiplicativeFramework d hA v kernel x κ J hJ).alphabet r θ := by
  intro r θ m
  exact cubeFrameSymbols_word_mem_alphabet _ _ _ _ θ r m

/-- Paper: thm:J (Theorem 7.1), the literal measurable frame on all natural output scales. -/
theorem multiplicative_framework_model_alphabet {a q : ℕ} (d : MStarDataDiv a)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v : Fin q → ℝ) (kernel : ℕ → Fin q → ℝ) (x : UnitAddTorus (Fin q))
    (κ : ℝ) (J : ℕ) (hJ : 0 < J) (X : ℝ) :
    ∀ θ s w z r, ((multiplicativeFramework d hA v kernel x κ J hJ).scale X).modelName
      θ s w z r ∈ (multiplicativeFramework d hA v kernel x κ J hJ).alphabet
        (multiplicativeEll d ⌊X⌋₊) θ :=
  fun θ s w z r => multiplicative_model_name_alphabet d A β v kernel J hJ
    ⌊X⌋₊ θ s w z r

end LambertDigits.Normality.Divergence.Pisot

#print axioms LambertDigits.Normality.Divergence.Pisot.multiplicative_framework_alphabet_names
#print axioms LambertDigits.Normality.Divergence.Pisot.multiplicative_framework_model_alphabet
