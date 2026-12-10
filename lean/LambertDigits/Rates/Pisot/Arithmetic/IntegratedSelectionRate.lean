import LambertDigits.Rates.Pisot.Arithmetic.IntegratedRate

/-! A genuine nearby reading scale from the actual integrated Pisot frame. -/
noncomputable section
open Finset Filter Real MeasureTheory LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open LambertDigits.Normality.Divergence (MStarDataDiv)
open scoped Classical Topology BigOperators
namespace LambertDigits.Rates.Pisot.Arithmetic
variable {a q : ℕ}

/-- The actual nearby dilation with its quantitative entropy. -/
theorem natFrameworkScale_near_scale_entropy_at (d : MStarDataDiv a) (padding bottom : ℝ)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v : Fin q→ℝ) (kernel : ℕ→Fin q→ℝ) (x : UnitAddTorus (Fin q))
    (κ : ℝ) (J : ℕ) (hJ : 0<J) (Y : ℕ)
    (hell : 0<multiplicativeEll d padding Y)
    {E theta : ℝ} (htheta : 0<theta) (hthetaMax : theta≤1/6) (hY : 2/theta≤(Y:ℝ))
    (hmean :
      let S:=multiplicativeNatFrameworkScale d padding bottom A β v kernel κ J hJ Y
      ((∑ r : ↥(dilations S.D),
        (logb 2 (quantitativeMatrixAlphabetK hA J S.ell:ℝ)/S.ell-
          LambertDigits.Rates.Parry.integratedWordEntropy (cubeThetaMeasure q J)
            (cubeFrameSymbols A J hJ x) S.ell (S.N (Y:ℝ)/(r.val:ℝ))/S.ell))/(S.M:ℝ))≤E) :
    let S:=multiplicativeNatFrameworkScale d padding bottom A β v kernel κ J hJ Y
    ∃ r : ↥(dilations S.D),
      (Y:ℝ)≤S.N (Y:ℝ)/(r.val:ℝ) ∧ S.N (Y:ℝ)/(r.val:ℝ)≤(1+theta)*(Y:ℝ) ∧
      (S.ell:ℝ)*logb 2 β-3*S.ell*E/theta≤
        LambertDigits.Rates.Parry.integratedWordEntropy (cubeThetaMeasure q J)
          (cubeFrameSymbols A J hJ x) S.ell (S.N (Y:ℝ)/(r.val:ℝ)) := by
  letI : IsProbabilityMeasure (cubeThetaMeasure q J):=cubeThetaMeasure_isProbabilityMeasure q hJ
  dsimp only
  let S:=multiplicativeNatFrameworkScale d padding bottom A β v kernel κ J hJ Y
  let alph:=cubeFrameAlphabet A J hJ S.ell
  let K:=quantitativeMatrixAlphabetK hA J S.ell
  obtain ⟨_,hcard,C,hC,hbound⟩:=quantitativeMatrixAlphabetK_spec hA J hJ
  have hcap : logb 2 β≤logb 2 K/S.ell:=by
    have hh:=(hbound S.ell (show 1≤S.ell by exact hell)).1
    linarith
  exact LambertDigits.Rates.Parry.exists_good_integrated_dilation (cubeThetaMeasure q J) S
    (cubeFrameSymbols A J hJ x) alph K (hcard S.ell)
    (fun θ m=>cubeFrameSymbols_word_mem_alphabet A J hJ x θ S.ell m)
    (measurable_cubeFrameSymbols A J hJ x) (LambertDigits.Rates.Arithmetic.D_pos d Y) hell
    hcap htheta hthetaMax hY hmean

end LambertDigits.Rates.Pisot.Arithmetic
