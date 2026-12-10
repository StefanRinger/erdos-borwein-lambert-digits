import LambertDigits.Rates.Pisot.MatrixEntropyRate

/-! A genuine nearby scale for the actual matrix-series orbit. -/
noncomputable section
open Finset Filter Real MeasureTheory LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open LambertDigits.Normality.Divergence (MStarDataDiv)
open scoped Classical Topology BigOperators
namespace LambertDigits.Rates.Pisot
set_option backward.isDefEq.respectTransparency false
variable {a q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}

/-- The selected reading scale is actual and lies in the prescribed relative window. -/
theorem matrix_near_scale_entropy_rate (d : MStarDataDiv a) (hq : 2≤q)
    (hA : IsPisotMatrix A β) (v : Fin q→ℤ) (hv : v≠0)
    (J : ℕ) (hJ : 0<J) (hgrid : admissibleGrid A J) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ Y : ℕ in atTop,∀ theta : ℝ,0<theta→theta≤1/6→2/theta≤(Y:ℝ)→
      ∃ V : ℝ,(Y:ℝ)≤V ∧ V≤(1+theta)*(Y:ℝ) ∧
        (LambertDigits.Rates.Arithmetic.ell d Y:ℝ)*logb 2 β-
          3*LambertDigits.Rates.Arithmetic.ell d Y*(C*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y))/theta≤
        LambertDigits.Rates.Parry.integratedWordEntropy (cubeThetaMeasure q J)
          (cubeFrameSymbols A J hJ (matrixSeriesPoint A β v d.coeff)) (LambertDigits.Rates.Arithmetic.ell d Y) V := by
  obtain ⟨C,hC,hmean⟩:=matrix_integrated_deficit_rate d hq hA v hv J hJ hgrid
  refine ⟨C,hC,?_⟩
  filter_upwards [hmean,d.wordLengthNat_tendsto.eventually_gt_atTop 0] with Y hm hell
  intro theta ht htm hY
  have hmean':
      let S:=Arithmetic.multiplicativeNatFrameworkScale d 0 0 A β (expandingPart A β v)
        (fun _=>0) 0 J hJ Y
      ((∑ r : ↥(dilations S.D),
        (logb 2 (quantitativeMatrixAlphabetK hA J S.ell:ℝ)/S.ell-
          LambertDigits.Rates.Parry.integratedWordEntropy (cubeThetaMeasure q J)
            (cubeFrameSymbols A J hJ (matrixSeriesPoint A β v d.coeff)) S.ell
            (S.N (Y:ℝ)/(r.val:ℝ))/S.ell))/(S.M:ℝ))≤
        C*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y):=by
    simpa only [matrixIntegratedDeficit,Arithmetic.multiplicativeNatFrameworkScale,
      FrameworkScale.M,FrameworkScale.N,Arithmetic.multiplicativeD,Arithmetic.multiplicativeEll,
      LambertDigits.Rates.Arithmetic.N,Nat.cast_mul] using hm
  obtain ⟨r,hlo,hhi,hH⟩:=Arithmetic.natFrameworkScale_near_scale_entropy_at d 0 0 hA
    (expandingPart A β v) (fun _=>0) (matrixSeriesPoint A β v d.coeff) 0 J hJ Y hell ht htm hY hmean'
  refine ⟨(LambertDigits.Rates.Arithmetic.N d Y:ℝ)/(r.val:ℝ),?_,?_,?_⟩
  · simpa only [Arithmetic.multiplicativeNatFrameworkScale,FrameworkScale.N,
      Arithmetic.multiplicativeD,Arithmetic.multiplicativeEll,LambertDigits.Rates.Arithmetic.N,Nat.cast_mul] using hlo
  · simpa only [Arithmetic.multiplicativeNatFrameworkScale,FrameworkScale.N,
      Arithmetic.multiplicativeD,Arithmetic.multiplicativeEll,LambertDigits.Rates.Arithmetic.N,Nat.cast_mul] using hhi
  · simpa only [Arithmetic.multiplicativeNatFrameworkScale,FrameworkScale.N,
      Arithmetic.multiplicativeD,Arithmetic.multiplicativeEll,LambertDigits.Rates.Arithmetic.N,Nat.cast_mul] using hH

end LambertDigits.Rates.Pisot
