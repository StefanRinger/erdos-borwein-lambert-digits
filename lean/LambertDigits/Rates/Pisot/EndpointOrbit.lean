import LambertDigits.Pisot.Parry.StableSpace
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval

/-!
# Finiteness of the actual Pisot endpoint orbit

The proof uses the existing integer trace
vectors and their summable stable correction. A bounded integer lift has
finite range; the separating linear form recovers the greedy remainder.
-/
noncomputable section
open Finset Filter Real LambertDigits.Pisot.Geometry LambertDigits.Pisot.Parry LambertDigits.Averages.MatrixCore
open scoped Classical Topology Matrix
namespace LambertDigits.Rates.Pisot

set_option backward.isDefEq.respectTransparency false

variable {β : ℝ}

/-- The actual integer trace vector after `n` companion-matrix steps. -/
def endpointTrace (hβ : IsPisot β) (n : ℕ) : Fin (pisotDegree β) → ℤ :=
  ((companionMatrix (minpoly ℤ β))^n).mulVec (pisotTraceVector hβ)

theorem endpointTrace_cast (hβ : IsPisot β) (n : ℕ) :
    intVectorCast (endpointTrace hβ n) =
      β^n • powerVector (pisotDegree β) β + pisotStableSums hβ n := by
  let E : (Fin (pisotDegree β) → ℝ) ≃ₗ[ℝ] (Fin (pisotDegree β) → ℝ) := integerMatrixEquiv (companionMatrix (minpoly ℤ β))
    (pisot_companionMatrix_det_ne_zero hβ)
  have he : E (powerVector (pisotDegree β) β) = β • powerVector (pisotDegree β) β := by
    rw [integerMatrixEquiv_apply]
    exact companionMatrix_mulVec_powerVector (minpoly ℤ β) (minpoly.monic hβ.2.1)
      β (minpoly.aeval ℤ β)
  have hs := pisotStableSums_power_identity hβ n
  rw [map_sub,integerMatrixEquiv_pow_int] at hs
  change intVectorCast (endpointTrace hβ n) - (E^n) (powerVector (pisotDegree β) β) =
    pisotStableSums hβ n at hs
  rw [linearEquiv_pow_apply_of_eq_smul E he] at hs
  exact sub_eq_iff_eq_add'.mp hs

/-- The bounded real lift whose coordinates are actual integers. -/
def endpointLift (hβ : IsPisot β) (n : ℕ) : Fin (pisotDegree β) → ℝ :=
  ((betaMap β)^[n] 1) • powerVector (pisotDegree β) β +
    greedyStablePast hβ 1 n + pisotStableSums hβ n

theorem endpointLift_integral (hβ : IsPisot β) (n : ℕ) (i : Fin (pisotDegree β)) :
    ∃ z : ℤ, endpointLift hβ n i = z := by
  have horbit := congrFun (torusPowerOrbit_eq_greedyStablePast hβ
    (show (1 : ℝ) ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num) n) i
  have htrace := congrFun (endpointTrace_cast hβ n) i
  change (endpointTrace hβ n i : ℝ) = β^n * β^i.val + pisotStableSums hβ n i at htrace
  change ((β^(n+i.val)*1 : ℝ) : UnitAddCircle) =
    ((((betaMap β)^[n] 1) * β^i.val + greedyStablePast hβ 1 n i : ℝ) : UnitAddCircle) at horbit
  have hz : ((endpointLift hβ n i : ℝ) : AddCircle (1:ℝ))=0 := by
    change (((((betaMap β)^[n] 1)*β^i.val+greedyStablePast hβ 1 n i)+
      pisotStableSums hβ n i : ℝ) : UnitAddCircle)=0
    rw [AddCircle.coe_add,←horbit,←AddCircle.coe_add]
    have he : β^(n+i.val)*1+pisotStableSums hβ n i = (endpointTrace hβ n i : ℝ) := by
      rw [pow_add,mul_one]
      exact htrace.symm
    rw [he]
    exact (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨endpointTrace hβ n i,by simp⟩
  obtain ⟨z,hz⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hz
  exact ⟨z,by simpa using hz.symm⟩

/-- A fixed radius for every integer lift of the actual orbit of one. -/
def endpointRadius (hβ : IsPisot β) : ℝ :=
  ‖powerVector (pisotDegree β) β‖ +
    ((⌊β⌋₊ : ℝ)+1)*(∑' j : ℕ, ‖pisotStableSums hβ j‖)

theorem endpointLift_norm_le (hβ : IsPisot β) (n : ℕ) :
    ‖endpointLift hβ n‖ ≤ endpointRadius hβ := by
  have hy := betaMap_iterate_mem_Icc β (show (1:ℝ)∈Set.Icc (0:ℝ) 1 by constructor <;> norm_num) n
  have hp := norm_greedyStablePast_le hβ
    (show (1:ℝ)∈Set.Icc (0:ℝ) 1 by constructor <;> norm_num) n
  have hs : ‖pisotStableSums hβ n‖ ≤ ∑' j : ℕ, ‖pisotStableSums hβ j‖ :=
    (pisotStableSums_norm_summable hβ).le_tsum n (fun _ _=>norm_nonneg _)
  have hmain : ‖((betaMap β)^[n] 1) • powerVector (pisotDegree β) β‖ ≤
      ‖powerVector (pisotDegree β) β‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hy.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hy.2
  unfold endpointLift endpointRadius
  calc
    _ ≤ (‖((betaMap β)^[n] 1) • powerVector (pisotDegree β) β‖+
      ‖greedyStablePast hβ 1 n‖)+‖pisotStableSums hβ n‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by linarith

/-- Actual integer coordinates, using the canonical floor of the lift. -/
def endpointIntegerLift (hβ : IsPisot β) (n : ℕ) : Fin (pisotDegree β) → ℤ :=
  fun i=>⌊endpointLift hβ n i⌋

theorem endpointIntegerLift_cast (hβ : IsPisot β) (n : ℕ) :
    intVectorCast (endpointIntegerLift hβ n)=endpointLift hβ n := by
  funext i
  obtain ⟨z,hz⟩ := endpointLift_integral hβ n i
  change ((⌊endpointLift hβ n i⌋ : ℤ) : ℝ)=endpointLift hβ n i
  rw [hz,Int.floor_intCast]

theorem endpointIntegerLift_finite (hβ : IsPisot β) :
    (Set.range (endpointIntegerLift hβ)).Finite := by
  let L : ℤ := ⌈endpointRadius hβ⌉
  have hbox : {f : Fin (pisotDegree β)→ℤ | ∀i,f i∈Set.Icc (-L) L}.Finite :=
    Set.Finite.pi' (fun _=>Set.finite_Icc (-L) L)
  apply hbox.subset
  rintro f ⟨n,rfl⟩ i
  have hc := congrFun (endpointIntegerLift_cast hβ n) i
  change (endpointIntegerLift hβ n i : ℝ)=endpointLift hβ n i at hc
  have hnorm := (norm_le_pi_norm (endpointLift hβ n) i).trans (endpointLift_norm_le hβ n)
  rw [Real.norm_eq_abs,←hc] at hnorm
  have hceil : endpointRadius hβ≤(L:ℝ) := Int.le_ceil _
  have hb := abs_le.mp (hnorm.trans hceil)
  constructor
  · exact_mod_cast hb.1
  · exact_mod_cast hb.2

/-- The orbit of one under the literal greedy map is
finite for every Pisot base. No symbolic coding or periodicity hypothesis
is assumed. -/
theorem endpointOrbit_finite (hβ : IsPisot β) :
    (Set.range (fun n : ℕ=>(betaMap β)^[n] (1:ℝ))).Finite := by
  obtain ⟨ℓ,hlu,hls⟩ := exists_pisot_stable_linearForm hβ
  have hrecover (n : ℕ) : ℓ (intVectorCast (endpointIntegerLift hβ n))=(betaMap β)^[n] 1 := by
    rw [endpointIntegerLift_cast,endpointLift,map_add,map_add,map_smul,hlu,hls,
      linearForm_greedyStablePast_eq_zero hβ ℓ hls]
    simp
  apply ((endpointIntegerLift_finite hβ).image (fun z=>ℓ (intVectorCast z))).subset
  rintro x ⟨n,rfl⟩
  exact ⟨endpointIntegerLift hβ n,⟨n,rfl⟩,hrecover n⟩

#print axioms endpointOrbit_finite
end LambertDigits.Rates.Pisot
