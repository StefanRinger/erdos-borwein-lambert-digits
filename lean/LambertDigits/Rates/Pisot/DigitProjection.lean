import LambertDigits.Rates.Pisot.EndpointOrbit
import LambertDigits.Pisot.Transfer.GeneralProjection
import LambertDigits.Pisot.Transfer.BilateralTruncation

/-! # The actual expanding projection of a greedy digit lift

The spectral projection is identified by its
normalized orbit limit, so no relation between independently chosen
spectral coordinates is assumed.
-/
noncomputable section
open Finset Filter Real LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Parry LambertDigits.Averages.MatrixCore
open scoped Classical Topology Matrix
namespace LambertDigits.Rates.Pisot
set_option backward.isDefEq.respectTransparency false
variable {β : ℝ} (hβ : IsPisot β)
variable (D : PisotSpectralData (companionMatrix (minpoly ℤ β)) β)

/-- The literal stable conjugate vectors have zero expanding projection. -/
theorem expandingProjection_stableSums (j : ℕ) :
    D.expandingProjection (pisotStableSums hβ j)=0 := by
  have ht : Tendsto (fun n : ℕ=>realMatrixOrbit (companionMatrix (minpoly ℤ β))
      (pisotStableSums hβ j) n) atTop (𝓝 0) := by
    have hs : Tendsto (fun n : ℕ => pisotStableSums hβ (n+j)) atTop (𝓝 0) :=
      (pisotStableSums_tendsto_zero hβ).comp (tendsto_add_atTop_nat j)
    apply hs.congr'
    filter_upwards [] with n
    symm
    rw [realMatrixOrbit_eq_integerEquiv _ (pisot_companionMatrix_det_ne_zero hβ)]
    exact pisotRealEquiv_stable hβ n j
  have hβ0 : 0<β := zero_lt_one.trans hβ.1
  have hi : Tendsto (fun n : ℕ=>(β^n)⁻¹) atTop (𝓝 (0:ℝ)) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr hβ0.le) ((inv_lt_one₀ hβ0).mpr hβ.1)
  have hz : Tendsto (fun n : ℕ=>(β^n)⁻¹ • realMatrixOrbit (companionMatrix (minpoly ℤ β))
      (pisotStableSums hβ j) n) atTop (𝓝 0) := by simpa using hi.smul ht
  exact tendsto_nhds_unique (D.normalized_tendsto hβ.1 _) hz

/-- Every actual finite stable digit past has zero expanding projection. -/
theorem expandingProjection_greedyStablePast (x : ℝ) (n : ℕ) :
    D.expandingProjection (greedyStablePast hβ x n)=0 := by
  unfold greedyStablePast
  rw [map_neg,map_sum]
  simp_rw [map_smul,expandingProjection_stableSums hβ D,smul_zero]
  simp

include hβ in
/-- The genuine expanding power vector is fixed by the spectral projection. -/
theorem expandingProjection_powerVector :
    D.expandingProjection (powerVector (pisotDegree β) β)=powerVector (pisotDegree β) β := by
  have hβ0 : 0<β := zero_lt_one.trans hβ.1
  have he : (fun n : ℕ=>(β^n)⁻¹ • realMatrixOrbit (companionMatrix (minpoly ℤ β))
      (powerVector (pisotDegree β) β) n) = fun _=>powerVector (pisotDegree β) β := by
    funext n
    rw [realMatrixOrbit_eq_integerEquiv _ (pisot_companionMatrix_det_ne_zero hβ)]
    change (β^n)⁻¹ • ((pisotRealEquiv hβ)^n) (powerVector (pisotDegree β) β)=_
    rw [pisotRealEquiv_powerVector,smul_smul,inv_mul_cancel₀ (pow_ne_zero n hβ0.ne'),one_smul]
  have ht := D.normalized_tendsto hβ.1 (powerVector (pisotDegree β) β)
  rw [he] at ht
  exact (tendsto_nhds_unique ht tendsto_const_nhds)

/-- The fixed real representative supplied by the actual greedy past. -/
def greedyOrbitLift (x : ℝ) (n : ℕ) : Fin (pisotDegree β) → ℝ :=
  ((betaMap β)^[n] x) • powerVector (pisotDegree β) β+greedyStablePast hβ x n

theorem expandingProjection_greedyOrbitLift (x : ℝ) (n : ℕ) :
    D.expandingProjection (greedyOrbitLift hβ x n)=
      ((betaMap β)^[n] x) • powerVector (pisotDegree β) β := by
  rw [greedyOrbitLift,map_add,map_smul,expandingProjection_powerVector hβ D,
    expandingProjection_greedyStablePast hβ D,add_zero]

theorem greedyOrbitLift_quotient {x : ℝ} (hx : x∈Set.Icc (0:ℝ) 1) (n : ℕ) :
    torusQuotient (greedyOrbitLift hβ x n)=torusPowerOrbit β x (pisotDegree β) n :=
  (torusPowerOrbit_eq_greedyStablePast hβ hx n).symm

/-- All actual lifts lie in one bounded real box, independently of time. -/
theorem greedyOrbitLift_norm_le {x : ℝ} (hx : x∈Set.Icc (0:ℝ) 1) (n : ℕ) :
    ‖greedyOrbitLift hβ x n‖ ≤ endpointRadius hβ := by
  have hy := betaMap_iterate_mem_Icc β hx n
  have hp := norm_greedyStablePast_le hβ hx n
  have hs : 0≤∑'j : ℕ,‖pisotStableSums hβ j‖ := tsum_nonneg (fun _=>norm_nonneg _)
  have hmain : ‖((betaMap β)^[n] x) • powerVector (pisotDegree β) β‖ ≤
      ‖powerVector (pisotDegree β) β‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hy.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hy.2
  have htri := norm_add_le (((betaMap β)^[n] x) • powerVector (pisotDegree β) β)
    (greedyStablePast hβ x n)
  unfold greedyOrbitLift endpointRadius
  linarith

#print axioms expandingProjection_stableSums
#print axioms expandingProjection_greedyOrbitLift
end LambertDigits.Rates.Pisot
