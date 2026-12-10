import LambertDigits.Pisot.Rates.EffectiveAlphabet
import LambertDigits.Rates.Pisot.Arithmetic.IntegratedSelectionRate
import LambertDigits.Pisot.Transfer.CubeLimitingEntropy
import LambertDigits.Pisot.Parry.RadixTorus

/-! # Finite selection at an explicit arithmetic scale

`thm:rate-pisot`: the mean entropy deficit with the supplied
spectral alphabet selects an actual reading scale in the required
window. The original signed power orbit is preserved.
-/

noncomputable section
open Finset Real MeasureTheory LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence
open LambertDigits.Rates LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot LambertDigits.Rates.Pisot.Arithmetic
open scoped Classical BigOperators
namespace LambertDigits.Pisot.Rates
set_option backward.isDefEq.respectTransparency false
variable {a q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}

theorem near_scale_entropy_of_frame_mean (d : MStarDataDiv a) (padding bottom : ℝ)
    (hβ : 1 < β) (D : StableEigenlinesDecomposition A β)
    (v : Fin q → ℝ) (kernel : ℕ → Fin q → ℝ) (x : UnitAddTorus (Fin q))
    (κ : ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℕ) {E theta : ℝ}
    (ht : 0 < theta) (htm : theta ≤ 1/6) (hY : 2/theta ≤ (Y : ℝ))
    (hmean :
      let S := multiplicativeNatFrameworkScale d padding bottom A β v kernel κ J hJ Y
      ((∑ r : ↥(dilations S.D),
        (logb 2 (spectralAlphabet D J S.ell : ℝ)/S.ell -
          LambertDigits.Rates.Parry.integratedWordEntropy (cubeThetaMeasure q J)
            (cubeFrameSymbols A J hJ x) S.ell (S.N (Y : ℝ)/(r.val : ℝ))/S.ell))/(S.M : ℝ)) ≤ E) :
    ∃ V : ℝ, (Y : ℝ) ≤ V ∧ V ≤ (1+theta)*(Y : ℝ) ∧
      (ell d Y : ℝ)*logb 2 β - 3*(ell d Y : ℝ)*E/theta ≤
        LambertDigits.Rates.Parry.integratedWordEntropy (cubeThetaMeasure q J)
          (cubeFrameSymbols A J hJ x) (ell d Y) V := by
  letI : IsProbabilityMeasure (cubeThetaMeasure q J) := cubeThetaMeasure_isProbabilityMeasure q hJ
  let S := multiplicativeNatFrameworkScale d padding bottom A β v kernel κ J hJ Y
  have hell : 0 < S.ell := by
    have hh := LambertDigits.Rates.Effective.word_length_ge_two d Y
    change 0 < ell d Y
    omega
  have hcap : logb 2 β ≤ logb 2 (spectralAlphabet D J S.ell : ℝ)/S.ell := by
    have hh := (spectralAlphabet_excess_of_mass d hβ D J Y).1
    change logb 2 β ≤ logb 2 (spectralAlphabet D J (ell d Y) : ℝ)/(ell d Y : ℝ)
    linarith
  obtain ⟨r,hlo,hhi,hH⟩ := LambertDigits.Rates.Parry.exists_good_integrated_dilation
    (cubeThetaMeasure q J) S (cubeFrameSymbols A J hJ x)
    (cubeFrameAlphabet A J hJ S.ell) (spectralAlphabet D J S.ell)
    (spectralAlphabet_card hβ D J hJ S.ell)
    (fun θ m => cubeFrameSymbols_word_mem_alphabet A J hJ x θ S.ell m)
    (measurable_cubeFrameSymbols A J hJ x) (D_pos d Y) hell hcap ht htm hY hmean
  exact ⟨S.N (Y : ℝ)/(r.val : ℝ),hlo,hhi,hH⟩

/-- The literal averaged-cube entropy form for the original signed
power orbit at the same actual nearby reading scale. -/
theorem near_raw_cube_entropy_of_frame_mean (d : MStarDataDiv a)
    (padding bottom : ℝ) (hβ : IsPisot β)
    (D : StableEigenlinesDecomposition (companionMatrix (minpoly ℤ β)) β)
    (v : Fin (pisotDegree β) → ℝ) (kernel : ℕ → Fin (pisotDegree β) → ℝ)
    (α κ : ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℕ) {E theta : ℝ}
    (ht : 0 < theta) (htm : theta ≤ 1/6) (hY : 2/theta ≤ (Y : ℝ))
    (hmean :
      let S := multiplicativeNatFrameworkScale d padding bottom
        (companionMatrix (minpoly ℤ β)) β v kernel κ J hJ Y
      ((∑ r : ↥(dilations S.D),
        (logb 2 (spectralAlphabet D J S.ell : ℝ)/S.ell -
          LambertDigits.Rates.Parry.integratedWordEntropy (cubeThetaMeasure (pisotDegree β) J)
            (cubeFrameSymbols (companionMatrix (minpoly ℤ β)) J hJ (powerPoint β α))
              S.ell (S.N (Y : ℝ)/(r.val : ℝ))/S.ell))/(S.M : ℝ)) ≤ E) :
    ∃ V : ℝ, (Y : ℝ) ≤ V ∧ V ≤ (1+theta)*(Y : ℝ) ∧
      (ell d Y : ℝ)*logb 2 β - 3*(ell d Y : ℝ)*E/theta ≤
        averagedCubeBlockEntropy (companionMatrix (minpoly ℤ β)) J hJ
          (dyadicOrbitLaw (torusPowerOrbit β α (pisotDegree β)) V) (ell d Y) := by
  obtain ⟨V,hlo,hhi,hH⟩ := near_scale_entropy_of_frame_mean d padding bottom
    hβ.1 D v kernel (powerPoint β α) κ J hJ Y ht htm hY hmean
  refine ⟨V,hlo,hhi,?_⟩
  have hV : 1 ≤ V := (by
    have hh := rate_scale_two_le ht (by linarith) hY
    linarith : 1 ≤ (Y : ℝ)).trans hlo
  have he := averagedCubeBlockEntropy_dyadicOrbitLaw
    (companionMatrix (minpoly ℤ β)) J hJ (powerPoint β α) (ell d Y) hV
  change averagedCubeBlockEntropy _ _ _
    (dyadicOrbitLaw (matrixOrbit _ (powerPoint β α)) V) _ = _ at he
  rw [matrixOrbit_powerPoint hβ.2.1] at he
  rw [he]
  exact hH

end LambertDigits.Pisot.Rates
#print axioms LambertDigits.Pisot.Rates.near_scale_entropy_of_frame_mean
#print axioms LambertDigits.Pisot.Rates.near_raw_cube_entropy_of_frame_mean
