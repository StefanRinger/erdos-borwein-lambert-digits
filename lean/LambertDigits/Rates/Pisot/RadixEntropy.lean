import LambertDigits.Rates.Pisot.MatrixSelectionRate
import LambertDigits.Rates.Positions
import LambertDigits.Pisot.Parry.RadixTorus
import LambertDigits.Pisot.Transfer.TracePoint

/-! Finite entropy transport under the actual radix shift. -/
noncomputable section
open Finset Filter Real MeasureTheory LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical Topology BigOperators
namespace LambertDigits.Rates.Pisot
set_option backward.isDefEq.respectTransparency false
variable {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}

/-- A fixed shift of the original positions loses only its boundary strip. -/
theorem empirical_entropy_shift_coarse (x y : ℕ→ℕ) (k r : ℕ)
    (hxy : ∀n,x n=y (n+k)) (C : Finset (Fin r→ℕ))
    (hy : ∀n,name y r n∈C) {K : ℕ} (hC : C.card≤K)
    {Y : ℝ} (hY : 2≤Y) :
    |empiricalNamesEntropy x r Y-empiricalNamesEntropy y r Y|≤
      1+2*(k:ℝ)/Y*logb 2 K := by
  have hn : name x r=fun n=>name y r (n+k) := by
    funext n i
    simp only [name,hxy]
    congr 1 <;> omega
  rw [empirical_names_entropy_eq_dyadic_sample x r Y (by linarith),
    empirical_names_entropy_eq_dyadic_sample y r Y (by linarith),hn]
  apply samples_entropy_coarse_finite_alphabet _ _
    (fun n=>name y r (n+k)) (name y r) C (fun n=>hy (n+k)) hy hC
  intro F
  exact LambertDigits.Rates.dyadic_law_shift hY k (fun n=>F (name y r n)) true

/-- The integrated translated cube entropy obeys the same exact finite shift cost. -/
theorem integrated_cube_entropy_shift (hA : IsPisotMatrix A β)
    (x y : UnitAddTorus (Fin q)) (k r J : ℕ) (hJ : 0<J)
    (hxy : ∀n,(integerTorusEndomorphism A)^[n] x=
      (integerTorusEndomorphism A)^[n+k] y) {Y : ℝ} (hY : 2≤Y) :
    LambertDigits.Rates.Parry.integratedWordEntropy (cubeThetaMeasure q J)
        (cubeFrameSymbols A J hJ x) r Y≤
      LambertDigits.Rates.Parry.integratedWordEntropy (cubeThetaMeasure q J)
        (cubeFrameSymbols A J hJ y) r Y+
      (1+2*(k:ℝ)/Y*logb 2 (quantitativeMatrixAlphabetK hA J r)) := by
  letI : IsProbabilityMeasure (cubeThetaMeasure q J):=cubeThetaMeasure_isProbabilityMeasure q hJ
  obtain ⟨_,hcard,_⟩:=quantitativeMatrixAlphabetK_spec hA J hJ
  have hint (z : UnitAddTorus (Fin q)):=empirical_names_entropy_integrable
    (cubeThetaMeasure q J) (cubeFrameSymbols A J hJ z)
    (measurable_cubeFrameSymbols A J hJ z) r Y (cubeFrameAlphabet A J hJ r)
    (fun θ n=>cubeFrameSymbols_word_mem_alphabet A J hJ z θ r n)
    (quantitativeMatrixAlphabetK hA J r) (hcard r)
  have hh:=integral_mono (hint x) ((hint y).add (integrable_const
    (1+2*(k:ℝ)/Y*logb 2 (quantitativeMatrixAlphabetK hA J r)))) (fun θ=>by
      have hb:=empirical_entropy_shift_coarse (cubeFrameSymbols A J hJ x θ)
        (cubeFrameSymbols A J hJ y θ) k r
        (fun n=>congrArg (fun z=>cubeSymbolCode (cubeLabel J hJ θ.val z)) (hxy n))
        (cubeFrameAlphabet A J hJ r θ)
        (fun n=>cubeFrameSymbols_word_mem_alphabet A J hJ y θ r n) (hcard r θ) hY
      have hh := (abs_le.mp hb).2
      dsimp only [Pi.add_apply]
      linarith)
  simpa only [Pi.add_apply,integral_add (hint y) (integrable_const _),integral_const,
    probReal_univ,one_smul,LambertDigits.Rates.Parry.integratedWordEntropy] using hh

end LambertDigits.Rates.Pisot
