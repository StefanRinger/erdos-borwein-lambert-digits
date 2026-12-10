import LambertDigits.Foundations.Canonical.Pisot_Geometry.ApproximationAssembly
import LambertDigits.Pisot.Transfer.AdditiveTruncation

/-!
# One common bilateral point and its actual forward iterates

The cut is made once, before forming an itinerary. Both omitted pieces are
then acted on by the original real companion operator. In particular no
independently chosen lift at each time is used.
-/

noncomputable section
open Finset Filter LambertDigits.Averages.MatrixCore
open scoped Classical BigOperators Topology Matrix

namespace LambertDigits.Pisot.Transfer

def bilateralForwardScalar (β : ℝ) (u : ℕ → ℤ) (m : ℕ) : ℝ :=
  ∑' j : ℕ, (u (m + j + 1) : ℝ) / β ^ (j + 1)

def bilateralForwardCut (β : ℝ) (u : ℕ → ℤ) (m L : ℕ) : ℝ :=
  ∑ j ∈ range L, (u (m + j + 1) : ℝ) / β ^ (j + 1)

def bilateralFullPoint {q : ℕ} (β : ℝ) (u : ℕ → ℤ)
    (v : Fin q → ℝ) (b : ℕ → Fin q → ℝ) (m : ℕ) : Fin q → ℝ :=
  bilateralForwardScalar β u m • v - ∑ j ∈ range m, (u (m - j) : ℝ) • b j

def bilateralTruncatedPoint {q : ℕ} (β : ℝ) (u : ℕ → ℤ)
    (v : Fin q → ℝ) (b : ℕ → Fin q → ℝ) (m L H : ℕ) : Fin q → ℝ :=
  bilateralForwardCut β u m L • v -
    ∑ j ∈ (range m).filter (fun j => j ≤ H), (u (m - j) : ℝ) • b j

def bilateralTruncationError {q : ℕ} (β : ℝ) (u : ℕ → ℤ)
    (v : Fin q → ℝ) (b : ℕ → Fin q → ℝ) (m L H : ℕ) : Fin q → ℝ :=
  bilateralFullPoint β u v b m - bilateralTruncatedPoint β u v b m L H

theorem bilateralTruncatedPoint_rectangular {q : ℕ} (β : ℝ) (u : ℕ → ℤ)
    (v : Fin q → ℝ) (b : ℕ → Fin q → ℝ) {m H : ℕ} (hH : H < m) (L : ℕ) :
    bilateralTruncatedPoint β u v b m L H =
      bilateralForwardCut β u m L • v -
        ∑ j ∈ range (H + 1), (u (m - j) : ℝ) • b j := by
  have heq : (range m).filter (fun j => j ≤ H) = range (H + 1) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  simp only [bilateralTruncatedPoint, heq]

/-- The two omitted parts of the same common cut. -/
theorem bilateralTruncationError_eq {q : ℕ} (β : ℝ) (u : ℕ → ℤ)
    (v : Fin q → ℝ) (b : ℕ → Fin q → ℝ) (m L H : ℕ) :
    bilateralTruncationError β u v b m L H =
      (bilateralForwardScalar β u m - bilateralForwardCut β u m L) • v -
        ∑ j ∈ (range m).filter (fun j => H < j), (u (m - j) : ℝ) • b j := by
  have hsplit := sum_filter_add_sum_filter_not (range m) (fun j => j ≤ H)
    (fun j => (u (m - j) : ℝ) • b j)
  simp only [not_le] at hsplit
  unfold bilateralTruncationError bilateralFullPoint bilateralTruncatedPoint
  rw [← hsplit, sub_smul]
  abel

def pisotRealEquiv {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) :
    (Fin (LambertDigits.Pisot.Geometry.pisotDegree β) → ℝ) ≃ₗ[ℝ] (Fin (LambertDigits.Pisot.Geometry.pisotDegree β) → ℝ) :=
  integerMatrixEquiv (LambertDigits.Pisot.Geometry.companionMatrix (minpoly ℤ β))
    (LambertDigits.Pisot.Geometry.pisot_companionMatrix_det_ne_zero hβ)

theorem pisotRealEquiv_powerVector {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (k : ℕ) :
    (pisotRealEquiv hβ ^ k) (LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β) =
      β ^ k • LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β := by
  apply LambertDigits.Pisot.Geometry.linearEquiv_pow_apply_of_eq_smul
  exact (integerMatrixEquiv_apply (LambertDigits.Pisot.Geometry.companionMatrix (minpoly ℤ β))
    (LambertDigits.Pisot.Geometry.pisot_companionMatrix_det_ne_zero hβ) _).trans
      (LambertDigits.Pisot.Geometry.companionMatrix_mulVec_powerVector (minpoly ℤ β)
        (minpoly.monic hβ.2.1) β (minpoly.aeval ℤ β))

theorem pisotRealEquiv_stable {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (k j : ℕ) :
    (pisotRealEquiv hβ ^ k) (LambertDigits.Pisot.Geometry.pisotStableSums hβ j) =
      LambertDigits.Pisot.Geometry.pisotStableSums hβ (k + j) := by
  rw [← LambertDigits.Pisot.Geometry.pisotStableSums_power_identity hβ j,
    ← LambertDigits.Pisot.Geometry.pisotStableSums_power_identity hβ (k + j)]
  change (pisotRealEquiv hβ ^ k) ((pisotRealEquiv hβ ^ j) _) =
    (pisotRealEquiv hβ ^ (k + j)) _
  rw [pow_add, LinearEquiv.mul_apply]

theorem integerTorusEndomorphism_iterate_torusQuotient {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (hA : A.det ≠ 0) (x : Fin q → ℝ) (k : ℕ) :
    (LambertDigits.Pisot.Geometry.integerTorusEndomorphism A)^[k] (LambertDigits.Pisot.Geometry.torusQuotient x) =
      LambertDigits.Pisot.Geometry.torusQuotient ((integerMatrixEquiv A hA ^ k) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih,
      LambertDigits.Pisot.Geometry.integerTorusEndomorphism_torusQuotient,
      pow_succ', LinearEquiv.mul_apply, integerMatrixEquiv_apply]

/-- The existing full bilateral formula, identified with the common scalar
and stable-kernel notation used here. -/
theorem summable_bilateralForwardScalar_of_hasSum {β α : ℝ} (hβ : β ≠ 0)
    (u : ℕ → ℤ)
    (hs : HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) α) (m : ℕ) :
    Summable (fun j : ℕ => (u (m + j + 1) : ℝ) / β ^ (j + 1)) := by
  have hshift := (summable_nat_add_iff m).mpr hs.summable
  refine (hshift.mul_left (β ^ m)).congr ?_
  intro j
  rw [show j + m + 1 = (j + 1) + m by omega, pow_add]
  have hu : m + j + 1 = j + 1 + m := by omega
  rw [hu]
  field_simp

theorem pisot_fullPoint_quotient {β α : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (u : ℕ → ℤ)
    (hs : HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) α) (m : ℕ) :
    LambertDigits.Pisot.Geometry.torusPowerOrbit β α (LambertDigits.Pisot.Geometry.pisotDegree β) m =
      LambertDigits.Pisot.Geometry.torusQuotient (bilateralFullPoint β u
        (LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β) (LambertDigits.Pisot.Geometry.pisotStableSums hβ) m) := by
  rw [LambertDigits.Pisot.Geometry.pisot_bilateral_identity_of_hasSum hβ u hs m]
  change LambertDigits.Pisot.Geometry.torusQuotient _ = _
  unfold bilateralFullPoint bilateralForwardScalar
  rw [(summable_bilateralForwardScalar_of_hasSum (by linarith [hβ.1] : β ≠ 0) u hs m).tsum_smul_const]

/-- M1 for a common finite bilateral point, valid simultaneously under all
forward iterates. The error is the iterate of one fixed difference. -/
theorem pisot_commonTruncation_M1 {β α : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (u : ℕ → ℤ)
    (hs : HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) α)
    (m L H k : ℕ) :
    (LambertDigits.Pisot.Geometry.integerTorusEndomorphism (LambertDigits.Pisot.Geometry.companionMatrix (minpoly ℤ β)))^[k]
      (LambertDigits.Pisot.Geometry.torusPowerOrbit β α (LambertDigits.Pisot.Geometry.pisotDegree β) m) =
      LambertDigits.Pisot.Geometry.torusQuotient
        ((pisotRealEquiv hβ ^ k) (bilateralTruncatedPoint β u
          (LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β) (LambertDigits.Pisot.Geometry.pisotStableSums hβ) m L H) +
         (pisotRealEquiv hβ ^ k) (bilateralTruncationError β u
          (LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β) (LambertDigits.Pisot.Geometry.pisotStableSums hβ) m L H)) := by
  rw [pisot_fullPoint_quotient hβ u hs m]
  let A : Matrix (Fin (LambertDigits.Pisot.Geometry.pisotDegree β)) (Fin (LambertDigits.Pisot.Geometry.pisotDegree β)) ℤ :=
    LambertDigits.Pisot.Geometry.companionMatrix (minpoly ℤ β)
  change (LambertDigits.Pisot.Geometry.integerTorusEndomorphism A)^[k] (LambertDigits.Pisot.Geometry.torusQuotient _) = _
  rw [integerTorusEndomorphism_iterate_torusQuotient A (LambertDigits.Pisot.Geometry.pisot_companionMatrix_det_ne_zero hβ)]
  apply congrArg LambertDigits.Pisot.Geometry.torusQuotient
  rw [← map_add]
  unfold bilateralTruncationError
  congr 1
  abel

/-- The spectral calculation is proved for the actual companion operator,
including the contracting exponent `k+j`. -/
theorem pisot_iteratedTruncationError_eq {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (u : ℕ → ℤ) (m L H k : ℕ) :
    (pisotRealEquiv hβ ^ k) (bilateralTruncationError β u
      (LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β) (LambertDigits.Pisot.Geometry.pisotStableSums hβ) m L H) =
      (β ^ k * (bilateralForwardScalar β u m - bilateralForwardCut β u m L)) •
        LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β -
      ∑ j ∈ (range m).filter (fun j => H < j),
        (u (m - j) : ℝ) • LambertDigits.Pisot.Geometry.pisotStableSums hβ (k + j) := by
  rw [bilateralTruncationError_eq, map_sub, map_smul, pisotRealEquiv_powerVector,
    smul_smul, mul_comm (bilateralForwardScalar β u m - bilateralForwardCut β u m L),
    map_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [map_smul, pisotRealEquiv_stable]

theorem pisot_iteratedTruncationError_norm_le {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (u : ℕ → ℤ) (m L H k : ℕ) :
    ‖(pisotRealEquiv hβ ^ k) (bilateralTruncationError β u
      (LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β) (LambertDigits.Pisot.Geometry.pisotStableSums hβ) m L H)‖ ≤
      β ^ k * |bilateralForwardScalar β u m - bilateralForwardCut β u m L| *
        ‖LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β‖ +
      ∑ j ∈ (range m).filter (fun j => H < j),
        |(u (m - j) : ℝ)| * ‖LambertDigits.Pisot.Geometry.pisotStableSums hβ (k + j)‖ := by
  rw [pisot_iteratedTruncationError_eq]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by linarith [hβ.1]) _)]
  · exact (norm_sum_le _ _).trans (by simp only [norm_smul, Real.norm_eq_abs]; rfl)

#print axioms pisot_commonTruncation_M1
#print axioms pisot_iteratedTruncationError_eq
#print axioms pisot_iteratedTruncationError_norm_le

end LambertDigits.Pisot.Transfer
