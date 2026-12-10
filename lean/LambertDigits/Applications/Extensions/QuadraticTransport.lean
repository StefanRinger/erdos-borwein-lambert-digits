

import LambertDigits.Applications.Extensions.QuadraticInterfaces
import LambertDigits.Pisot.Transfer.QuadraticScaling
import LambertDigits.Pisot.Transfer.ThinSupportTransport

/-! # Exact assembly of the negative-sign quadratic torus conclusions

They are replaced by their concrete proofs in the final endpoints.
-/

noncomputable section
namespace LambertDigits.NumberFields.Quadratic

open LambertDigits.Pisot.Transfer

theorem negative_u_torus_from_components
    (hKorr : CorrectionAssumptions) (hReihen : NegativeSeriesIdentities)
    (hHaupt : MainSeriesAssumptions) (k : ℤ) (hk : 1 ≤ k) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit (quadraticBeta k (-1))
      (quadraticUSeries k (-1)) 2) := by
  have hp : QuadraticParameters k (-1) := Or.inl ⟨rfl, hk⟩
  have hβ := quadraticBeta_isPisot hp
  have hmain : LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit (quadraticBeta k (-1))
      (LambertDigits.Pisot.Geometry.betaSeries (quadraticBeta k (-1) ^ 2) oddDivisorSum)
      (LambertDigits.Pisot.Geometry.pisotDegree (quadraticBeta k (-1)))) := by
    exact (quadraticBeta_degree hp).symm ▸ hHaupt.u k hk
  have hadd := (haarGeneric_add_sparse_betaSeries_iff (C := 1) hβ hOdd
    (by norm_num) (by intro K; simpa using hKorr.odd_mean K) hKorr.odd_sparse).mpr hmain
  rw [quadraticBeta_degree hp] at hadd
  have hscale := haarGeneric_quadratic_scale hp _ hadd
  rw [← hReihen.u k hk] at hscale
  have hγ : Real.sqrt (quadraticDiscriminant k (-1)) ≠ 0 := by
    apply ne_of_gt
    apply Real.sqrt_pos.mpr
    have := five_le_quadraticDiscriminant hp
    linarith
  simpa only [← mul_assoc, mul_inv_cancel₀ hγ, one_mul] using hscale

theorem negative_v_torus_from_components
    (hKorr : CorrectionAssumptions) (hReihen : NegativeSeriesIdentities)
    (hHaupt : MainSeriesAssumptions) (k : ℤ) (hk : 1 ≤ k) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit (quadraticBeta k (-1))
      (quadraticVSeries k (-1)) 2) := by
  have hp : QuadraticParameters k (-1) := Or.inl ⟨rfl, hk⟩
  have hβ := quadraticBeta_isPisot hp
  have hmain : LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit (quadraticBeta k (-1))
      (LambertDigits.Pisot.Geometry.betaSeries (quadraticBeta k (-1)) oddTau)
      (LambertDigits.Pisot.Geometry.pisotDegree (quadraticBeta k (-1)))) := by
    exact (quadraticBeta_degree hp).symm ▸ hHaupt.v k hk
  have hadd := (haarGeneric_add_sparse_betaSeries_iff (C := 1) hβ hEven
    (by norm_num) (by intro K; simpa using hKorr.even_mean K) hKorr.even_sparse).mpr hmain
  rw [quadraticBeta_degree hp, ← hReihen.v k hk] at hadd
  exact hadd

theorem quadratic_normal_of_torus
    (hBM : LambertDigits.Pisot.Geometry.bertrandMathis1996Noninteger)
    {k ε : ℤ} (hp : QuadraticParameters k ε) {t : ℝ}
    (ht : LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit (quadraticBeta k ε) t 2)) :
    LambertDigits.Pisot.Geometry.IsBetaNormal (quadraticBeta k ε) t := by
  apply (hBM _ (quadraticBeta_isPisot hp) (quadraticBeta_not_integer hp) _).mpr
  exact (quadraticBeta_degree hp).symm ▸ ht

end LambertDigits.NumberFields.Quadratic

#print axioms LambertDigits.NumberFields.Quadratic.negative_u_torus_from_components
#print axioms LambertDigits.NumberFields.Quadratic.negative_v_torus_from_components
#print axioms LambertDigits.NumberFields.Quadratic.quadratic_normal_of_torus
