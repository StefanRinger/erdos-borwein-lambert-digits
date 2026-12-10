

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.MetricSpace.UniformConvergence

section TorusPreparation_000

/-!
# The exact bilateral matrix-series identity

The finite algebraic identity underlying the hyperbolic-matrix argument is
proved with its complete prefix and endpoints. Complementarity of the two
linear maps suffices: no commutation or spectral hypothesis is used here.
The finite sums start at coefficient one; the arbitrary value at zero is
absent. This module makes no normality or spectral-convergence claim.
-/

open Finset

namespace LambertDigits.Averages.MatrixCore

section Finite

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

private theorem iterate_cancel_forward (e : V ≃ₗ[R] V) (m k : ℕ) (w : V) :
    (e ^ m) ((e⁻¹ ^ (m + k)) w) = (e⁻¹ ^ k) w := by
  change (e ^ m * e⁻¹ ^ (m + k)) w = _
  rw [pow_add, ← mul_assoc, inv_pow, mul_inv_cancel, one_mul]

private theorem iterate_cancel_prefix (e : V ≃ₗ[R] V) {m k : ℕ}
    (hk : k ≤ m) (w : V) :
    (e ^ m) ((e⁻¹ ^ k) w) = (e ^ (m - k)) w := by
  change (e ^ m * e⁻¹ ^ k) w = _
  rw [show m = (m - k) + k by omega, pow_add, mul_assoc, inv_pow,
    mul_inv_cancel, mul_one, Nat.add_sub_cancel]

/-- The full finite two-sided identity. Both m = 0 and H = 0 are
included, with the corresponding range sums empty. No term reads u 0.
The projections need only be complementary, not invariant under e. -/
theorem finite_bilateral_identity (e : V ≃ₗ[R] V)
    (P S : V →ₗ[R] V) (hPS : P + S = LinearMap.id)
    (v : V) (u : ℕ → R) (m H : ℕ) :
    (e ^ m) (∑ n ∈ range (m + H), u (n + 1) • (e⁻¹ ^ (n + 1)) (P v)) =
      (∑ j ∈ range H, u (m + j + 1) • (e⁻¹ ^ (j + 1)) (P v)) -
      (∑ j ∈ range m, u (m - j) • (e ^ j) (S v)) +
      ∑ j ∈ range m, u (m - j) • (e ^ j) v := by
  have hPv : P v = v - S v := by
    have hv := congrArg (fun T : V →ₗ[R] V => T v) hPS
    simpa only [LinearMap.add_apply, LinearMap.id_apply,
      eq_sub_iff_add_eq] using hv
  have hpre :
      (∑ n ∈ range m, u (n + 1) • (e ^ m) ((e⁻¹ ^ (n + 1)) (P v))) =
        ∑ j ∈ range m, u (m - j) • (e ^ j) (P v) := by
    rw [← sum_range_reflect (fun n => u (n + 1) •
      (e ^ m) ((e⁻¹ ^ (n + 1)) (P v))) m]
    apply sum_congr rfl
    intro j hj
    have hjm : j < m := mem_range.mp hj
    rw [show m - 1 - j + 1 = m - j by omega,
      iterate_cancel_prefix e (Nat.sub_le m j),
      show m - (m - j) = j by omega]
  have htail :
      (∑ n ∈ range H, u (m + n + 1) •
        (e ^ m) ((e⁻¹ ^ (m + n + 1)) (P v))) =
        ∑ j ∈ range H, u (m + j + 1) • (e⁻¹ ^ (j + 1)) (P v) := by
    apply sum_congr rfl
    intro j hj
    rw [show m + j + 1 = m + (j + 1) by omega,
      iterate_cancel_forward]
  simp only [sum_range_add, map_add, map_sum, map_smul]
  rw [hpre, htail, hPv]
  simp only [map_sub, smul_sub, sum_sub_distrib]
  abel

end Finite

section Infinite

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- A convergent forward series has the exact transformed tail sum.
Convergence is the explicit HasSum hypothesis; no spectral convergence
theorem or normality conclusion is asserted here. -/
theorem hasSum_bilateral_tail (e : V ≃ₗ[ℝ] V)
    (P S : V →ₗ[ℝ] V) (hPS : P + S = LinearMap.id)
    (v : V) (u : ℕ → ℝ) {x : V}
    (hx : HasSum (fun n : ℕ => u (n + 1) • (e⁻¹ ^ (n + 1)) (P v)) x)
    (m : ℕ) :
    HasSum (fun j : ℕ => u (m + j + 1) • (e⁻¹ ^ (j + 1)) (P v))
      ((e ^ m) x + (∑ j ∈ range m, u (m - j) • (e ^ j) (S v)) -
        ∑ j ∈ range m, u (m - j) • (e ^ j) v) := by
  let φ : V →L[ℝ] V := (e ^ m).toLinearMap.toContinuousLinearMap
  have hmap : HasSum
      (fun n : ℕ => u (n + 1) • (e ^ m) ((e⁻¹ ^ (n + 1)) (P v)))
      ((e ^ m) x) := by
    simpa only [φ, LinearMap.coe_toContinuousLinearMap',
      LinearEquiv.coe_toLinearMap, map_smul] using hx.mapL φ
  have hpre :
      (∑ n ∈ range m, u (n + 1) • (e ^ m) ((e⁻¹ ^ (n + 1)) (P v))) =
        -(∑ j ∈ range m, u (m - j) • (e ^ j) (S v)) +
          ∑ j ∈ range m, u (m - j) • (e ^ j) v := by
    simpa only [Nat.add_zero, sum_range_zero, zero_sub, map_sum, map_smul] using
      finite_bilateral_identity e P S hPS v u m 0
  have ht := (hasSum_nat_add_iff' m).mpr hmap
  rw [hpre] at ht
  convert ht using 1
  · funext j
    rw [show j + m + 1 = m + (j + 1) by omega, iterate_cancel_forward]
    congr 2
  · abel

/-- The infinite bilateral identity for a specified convergent series.
The stable prefix includes its j = 0 term and stops at m - 1. -/
theorem bilateral_identity_of_hasSum (e : V ≃ₗ[ℝ] V)
    (P S : V →ₗ[ℝ] V) (hPS : P + S = LinearMap.id)
    (v : V) (u : ℕ → ℝ) {x : V}
    (hx : HasSum (fun n : ℕ => u (n + 1) • (e⁻¹ ^ (n + 1)) (P v)) x)
    (m : ℕ) :
    (e ^ m) x =
      (∑' j : ℕ, u (m + j + 1) • (e⁻¹ ^ (j + 1)) (P v)) -
      (∑ j ∈ range m, u (m - j) • (e ^ j) (S v)) +
        ∑ j ∈ range m, u (m - j) • (e ^ j) v := by
  rw [(hasSum_bilateral_tail e P S hPS v u hx m).tsum_eq]
  abel

end Infinite

section IntegerMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinatewise embedding of an integer vector in the real vector space. -/
def intVectorCast (v : ι → ℤ) : ι → ℝ := fun i => (v i : ℝ)

/-- The real linear equivalence induced by a nonsingular integer matrix.
Invertibility is asserted over the reals, not over the integers. -/
noncomputable def integerMatrixEquiv (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) :
    (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
  Matrix.toLinearEquiv (Pi.basisFun ℝ ι) (M.map (Int.castRingHom ℝ))
    (isUnit_iff_ne_zero.mpr (by
      have hdet : (M.map (Int.castRingHom ℝ)).det = (M.det : ℝ) := by
        simpa only [RingHom.mapMatrix_apply, Int.coe_castRingHom] using
          ((Int.castRingHom ℝ).map_det M).symm
      rw [hdet]
      exact Int.cast_ne_zero.mpr hM))

theorem integerMatrixEquiv_apply (M : Matrix ι ι ℤ) (hM : M.det ≠ 0)
    (x : ι → ℝ) :
    integerMatrixEquiv M hM x = (M.map (Int.castRingHom ℝ)).mulVec x := by
  simp only [integerMatrixEquiv, Matrix.toLinearEquiv_apply,
    Matrix.toLin_eq_toLin', Matrix.toLin'_apply]

private theorem integerMatrixEquiv_apply_int (M : Matrix ι ι ℤ)
    (hM : M.det ≠ 0) (v : ι → ℤ) :
    integerMatrixEquiv M hM (intVectorCast v) = intVectorCast (M.mulVec v) := by
  rw [integerMatrixEquiv_apply]
  ext i
  exact ((Int.castRingHom ℝ).map_mulVec M v i).symm

/-- Powers of the real operator on an integral vector agree with the
coordinatewise embedding of the actual integer matrix power. -/
theorem integerMatrixEquiv_pow_int (M : Matrix ι ι ℤ)
    (hM : M.det ≠ 0) (v : ι → ℤ) (j : ℕ) :
    (integerMatrixEquiv M hM ^ j) (intVectorCast v) =
      intVectorCast ((M ^ j).mulVec v) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', LinearEquiv.mul_apply, ih, integerMatrixEquiv_apply_int,
      pow_succ', ← Matrix.mulVec_mulVec]

/-- The explicit integer vector removed in the bilateral congruence. -/
def integerMatrixPrefix (M : Matrix ι ι ℤ) (u : ℕ → ℤ)
    (v : ι → ℤ) (m : ℕ) : ι → ℤ :=
  ∑ j ∈ range m, u (m - j) • (M ^ j).mulVec v

/-- The real prefix is exactly the embedded computed integer vector;
integrality of the prefix is a conclusion, not an extra hypothesis. -/
theorem integerMatrixPrefix_cast (M : Matrix ι ι ℤ) (hM : M.det ≠ 0)
    (u : ℕ → ℤ) (v : ι → ℤ) (m : ℕ) :
    (∑ j ∈ range m, (u (m - j) : ℝ) •
      (integerMatrixEquiv M hM ^ j) (intVectorCast v)) =
      intVectorCast (integerMatrixPrefix M u v m) := by
  simp_rw [integerMatrixEquiv_pow_int]
  ext i
  simp [intVectorCast, integerMatrixPrefix, Finset.sum_apply]

/-- The complete finite matrix identity with its actual integral prefix.
It is valid for every nonsingular integer matrix and every pair of
complementary real linear maps, including empty prefix or tail. -/
theorem integerMatrix_finite_bilateral (M : Matrix ι ι ℤ)
    (hM : M.det ≠ 0) (P S : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hPS : P + S = LinearMap.id) (u : ℕ → ℤ) (v : ι → ℤ) (m H : ℕ) :
    (integerMatrixEquiv M hM ^ m)
        (∑ n ∈ range (m + H), (u (n + 1) : ℝ) •
          ((integerMatrixEquiv M hM)⁻¹ ^ (n + 1)) (P (intVectorCast v))) =
      (∑ j ∈ range H, (u (m + j + 1) : ℝ) •
        ((integerMatrixEquiv M hM)⁻¹ ^ (j + 1)) (P (intVectorCast v))) -
      (∑ j ∈ range m, (u (m - j) : ℝ) •
        (integerMatrixEquiv M hM ^ j) (S (intVectorCast v))) +
      intVectorCast (integerMatrixPrefix M u v m) := by
  rw [finite_bilateral_identity (integerMatrixEquiv M hM) P S hPS
      (intVectorCast v) (fun n => (u n : ℝ)) m H,
    integerMatrixPrefix_cast]

/-- Coordinatewise reduction modulo the integer lattice. -/
def torusClass (x : ι → ℝ) : ι → AddCircle (1 : ℝ) := fun i => (x i : AddCircle (1 : ℝ))

omit [Fintype ι] [DecidableEq ι] in
private theorem torusClass_add_intVectorCast (x : ι → ℝ) (z : ι → ℤ) :
    torusClass (x + intVectorCast z) = torusClass x := by
  ext i
  change (((x i) + (z i : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (x i : AddCircle (1 : ℝ))
  rw [AddCircle.coe_add]
  have hz : ((z i : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨z i, by simp⟩
  rw [hz, add_zero]

/-- The exact finite two-sided identity modulo the integer lattice.
The lattice term is eliminated using its explicit integer witness. -/
theorem integerMatrix_finite_bilateral_mod_one (M : Matrix ι ι ℤ)
    (hM : M.det ≠ 0) (P S : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hPS : P + S = LinearMap.id) (u : ℕ → ℤ) (v : ι → ℤ) (m H : ℕ) :
    torusClass ((integerMatrixEquiv M hM ^ m)
        (∑ n ∈ range (m + H), (u (n + 1) : ℝ) •
          ((integerMatrixEquiv M hM)⁻¹ ^ (n + 1)) (P (intVectorCast v)))) =
      torusClass ((∑ j ∈ range H, (u (m + j + 1) : ℝ) •
        ((integerMatrixEquiv M hM)⁻¹ ^ (j + 1)) (P (intVectorCast v))) -
      (∑ j ∈ range m, (u (m - j) : ℝ) •
        (integerMatrixEquiv M hM ^ j) (S (intVectorCast v)))) := by
  rw [integerMatrix_finite_bilateral M hM P S hPS u v m H,
    torusClass_add_intVectorCast]

/-- The infinite real matrix identity, with convergence as an explicit
HasSum input and with the integer prefix computed from the given data. -/
theorem integerMatrix_bilateral_of_hasSum (M : Matrix ι ι ℤ)
    (hM : M.det ≠ 0) (P S : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hPS : P + S = LinearMap.id) (u : ℕ → ℤ) (v : ι → ℤ) {x : ι → ℝ}
    (hx : HasSum (fun n : ℕ => (u (n + 1) : ℝ) •
      ((integerMatrixEquiv M hM)⁻¹ ^ (n + 1)) (P (intVectorCast v))) x)
    (m : ℕ) :
    (integerMatrixEquiv M hM ^ m) x =
      (∑' j : ℕ, (u (m + j + 1) : ℝ) •
        ((integerMatrixEquiv M hM)⁻¹ ^ (j + 1)) (P (intVectorCast v))) -
      (∑ j ∈ range m, (u (m - j) : ℝ) •
        (integerMatrixEquiv M hM ^ j) (S (intVectorCast v))) +
      intVectorCast (integerMatrixPrefix M u v m) := by
  rw [bilateral_identity_of_hasSum (integerMatrixEquiv M hM) P S hPS
      (intVectorCast v) (fun n => (u n : ℝ)) hx m,
    integerMatrixPrefix_cast]

/-- The convergent bilateral identity modulo the integer lattice.
This is a formula theorem with a displayed convergence premise, not a
formal proof of the hyperbolic convergence or normality assertions. -/
theorem integerMatrix_bilateral_mod_one_of_hasSum (M : Matrix ι ι ℤ)
    (hM : M.det ≠ 0) (P S : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hPS : P + S = LinearMap.id) (u : ℕ → ℤ) (v : ι → ℤ) {x : ι → ℝ}
    (hx : HasSum (fun n : ℕ => (u (n + 1) : ℝ) •
      ((integerMatrixEquiv M hM)⁻¹ ^ (n + 1)) (P (intVectorCast v))) x)
    (m : ℕ) :
    torusClass ((integerMatrixEquiv M hM ^ m) x) =
      torusClass ((∑' j : ℕ, (u (m + j + 1) : ℝ) •
        ((integerMatrixEquiv M hM)⁻¹ ^ (j + 1)) (P (intVectorCast v))) -
      (∑ j ∈ range m, (u (m - j) : ℝ) •
        (integerMatrixEquiv M hM ^ j) (S (intVectorCast v)))) := by
  rw [integerMatrix_bilateral_of_hasSum M hM P S hPS u v hx m,
    torusClass_add_intVectorCast]

end IntegerMatrix

end LambertDigits.Averages.MatrixCore
end TorusPreparation_000

section TorusPreparation_001

/-!
# Joint Weyl criterion for the actual normalized torus Haar measure

Vanishing Cesàro means of every nonzero integer Fourier monomial imply
convergence against every continuous complex test function. The proof
uses the actual dense monomial span and uniformly bounded empirical
functionals; neither density nor the target convergence is assumed.
-/

open Filter Finset MeasureTheory
open scoped Topology

namespace LambertDigits.Averages

/-- The normalized product Haar measure, explicit in every final type. -/
noncomputable def jointTorusHaar (ι : Type*) [Fintype ι] :
    Measure (UnitAddTorus ι) :=
  Measure.pi (fun _ : ι => AddCircle.haarAddCircle)

instance jointTorusHaar_isProbabilityMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (jointTorusHaar ι) := by
  dsimp [jointTorusHaar]
  infer_instance

variable {ι : Type*} [Fintype ι]

/-- The ordinary complex Cesàro mean, with the empty mean equal to zero. -/
noncomputable def jointTorusCesaro (x : ℕ → UnitAddTorus ι)
    (F : C(UnitAddTorus ι, ℂ)) (N : ℕ) : ℂ :=
  (∑ n ∈ range N, F (x n)) / (N : ℂ)

private theorem jointTorus_integrable (F : C(UnitAddTorus ι, ℂ)) :
    Integrable F (jointTorusHaar ι) := by
  apply (integrable_const ‖F‖).mono' F.continuous.aestronglyMeasurable
  exact Filter.Eventually.of_forall F.norm_coe_le_norm

private theorem jointTorus_integral_norm_le (F : C(UnitAddTorus ι, ℂ)) :
    ‖∫ z, F z ∂jointTorusHaar ι‖ ≤ ‖F‖ := by
  simpa using norm_integral_le_of_norm_le_const
    (μ := jointTorusHaar ι) (Filter.Eventually.of_forall F.norm_coe_le_norm)

private theorem jointTorus_integral_add (F G : C(UnitAddTorus ι, ℂ)) :
    (∫ z, (F + G) z ∂jointTorusHaar ι) =
      (∫ z, F z ∂jointTorusHaar ι) + ∫ z, G z ∂jointTorusHaar ι := by
  exact integral_add (jointTorus_integrable F) (jointTorus_integrable G)

private theorem jointTorus_integral_smul (c : ℂ) (F : C(UnitAddTorus ι, ℂ)) :
    (∫ z, (c • F) z ∂jointTorusHaar ι) = c • ∫ z, F z ∂jointTorusHaar ι :=
  integral_smul c F

private theorem jointTorus_integral_lipschitz :
    LipschitzWith 1 (fun F : C(UnitAddTorus ι, ℂ) =>
      ∫ z, F z ∂jointTorusHaar ι) := by
  apply LipschitzWith.of_dist_le_mul
  intro F G
  simp only [dist_eq_norm, NNReal.coe_one, one_mul]
  rw [← integral_sub (jointTorus_integrable F) (jointTorus_integrable G)]
  exact jointTorus_integral_norm_le (F - G)

omit [Fintype ι] in
private theorem jointTorusCesaro_add (x : ℕ → UnitAddTorus ι)
    (F G : C(UnitAddTorus ι, ℂ)) (N : ℕ) :
    jointTorusCesaro x (F + G) N = jointTorusCesaro x F N + jointTorusCesaro x G N := by
  simp [jointTorusCesaro, sum_add_distrib, add_div]

omit [Fintype ι] in
private theorem jointTorusCesaro_sub (x : ℕ → UnitAddTorus ι)
    (F G : C(UnitAddTorus ι, ℂ)) (N : ℕ) :
    jointTorusCesaro x (F - G) N = jointTorusCesaro x F N - jointTorusCesaro x G N := by
  simp [jointTorusCesaro, sum_sub_distrib, sub_div]

omit [Fintype ι] in
private theorem jointTorusCesaro_smul (x : ℕ → UnitAddTorus ι)
    (c : ℂ) (F : C(UnitAddTorus ι, ℂ)) (N : ℕ) :
    jointTorusCesaro x (c • F) N = c • jointTorusCesaro x F N := by
  simp only [jointTorusCesaro, ContinuousMap.smul_apply, smul_eq_mul]
  rw [← mul_sum, mul_div_assoc]

omit [Fintype ι] in
/-- Every empirical mean has norm at most the actual sup norm, including N=0. -/
theorem jointTorusCesaro_norm_le (x : ℕ → UnitAddTorus ι)
    (F : C(UnitAddTorus ι, ℂ)) (N : ℕ) :
    ‖jointTorusCesaro x F N‖ ≤ ‖F‖ := by
  by_cases hN : N = 0
  · simp [jointTorusCesaro, hN]
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  rw [jointTorusCesaro, norm_div, norm_natCast]
  apply (div_le_iff₀ hNr).mpr
  calc ‖∑ n ∈ range N, F (x n)‖ ≤ ∑ n ∈ range N, ‖F (x n)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ range N, ‖F‖ := sum_le_sum (fun n _ => F.norm_coe_le_norm (x n))
    _ = ‖F‖ * (N : ℝ) := by simp [mul_comm]

omit [Fintype ι] in
private theorem jointTorusCesaro_lipschitz (x : ℕ → UnitAddTorus ι) (N : ℕ) :
    LipschitzWith 1 (fun F : C(UnitAddTorus ι, ℂ) => jointTorusCesaro x F N) := by
  apply LipschitzWith.of_dist_le_mul
  intro F G
  simp only [dist_eq_norm, NNReal.coe_one, one_mul, ← jointTorusCesaro_sub]
  exact jointTorusCesaro_norm_le x (F - G) N

/-- Fourier monomials have precisely the normalized Haar integrals. -/
theorem jointTorusHaar_integral_mFourier (a : ι → ℤ) :
    (∫ z, UnitAddTorus.mFourier a z ∂jointTorusHaar ι) = if a = 0 then 1 else 0 := by
  classical
  have hh := (orthonormal_iff_ite.mp
    (UnitAddTorus.orthonormal_mFourier (d := ι))) (0 : ι → ℤ) a
  rw [ContinuousMap.inner_toLp] at hh
  change (∫ z, UnitAddTorus.mFourier a z *
    (starRingEnd ℂ) (UnitAddTorus.mFourier (0 : ι → ℤ) z) ∂jointTorusHaar ι) = _ at hh
  simpa [UnitAddTorus.mFourier_zero, eq_comm] using hh

omit [Fintype ι] in
private theorem tendsto_jointTorusCesaro_one (x : ℕ → UnitAddTorus ι) :
    Tendsto (fun N => jointTorusCesaro x 1 N) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp [jointTorusCesaro, hn]

/-- The complete continuous-test-function Weyl criterion on a finite torus.
The only equidistribution input is vanishing of the actual nonzero Fourier means. -/
theorem tendsto_jointCesaro_of_mFourier (x : ℕ → UnitAddTorus ι)
    (hx : ∀ a : ι → ℤ, a ≠ 0 →
      Tendsto (fun N => jointTorusCesaro x (UnitAddTorus.mFourier a) N) atTop (𝓝 0))
    (F : C(UnitAddTorus ι, ℂ)) :
    Tendsto (fun N => jointTorusCesaro x F N) atTop
      (𝓝 (∫ z, F z ∂jointTorusHaar ι)) := by
  classical
  let S : Submodule ℂ C(UnitAddTorus ι, ℂ) := {
    carrier := {G | Tendsto (fun N => jointTorusCesaro x G N) atTop
      (𝓝 (∫ z, G z ∂jointTorusHaar ι))}
    zero_mem' := by simp [jointTorusCesaro]
    add_mem' := by
      intro G H hG hH
      simpa only [Set.mem_ofPred_eq, jointTorusCesaro_add, jointTorus_integral_add] using hG.add hH
    smul_mem' := by
      intro c G hG
      simpa only [Set.mem_ofPred_eq, jointTorusCesaro_smul, jointTorus_integral_smul] using hG.const_smul c }
  have hclosed : IsClosed (S : Set C(UnitAddTorus ι, ℂ)) :=
    (LipschitzWith.uniformEquicontinuous
      (fun N G => jointTorusCesaro x G N) 1
      (jointTorusCesaro_lipschitz x)).equicontinuous.isClosed_setOfPred_tendsto
        jointTorus_integral_lipschitz.continuous
  have hspan : Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := ι))) ≤ S := by
    apply Submodule.span_le.mpr
    rintro G ⟨a, rfl⟩
    change Tendsto _ _ (𝓝 (∫ z, UnitAddTorus.mFourier a z ∂jointTorusHaar ι))
    rw [jointTorusHaar_integral_mFourier]
    by_cases ha : a = 0
    · subst a
      simpa [UnitAddTorus.mFourier_zero] using tendsto_jointTorusCesaro_one x
    · rw [if_neg ha]
      exact hx a ha
  have htop : (⊤ : Submodule ℂ C(UnitAddTorus ι, ℂ)) ≤ S := by
    rw [← UnitAddTorus.span_mFourier_closure_eq_top]
    exact Submodule.topologicalClosure_minimal _ hspan hclosed
  exact htop (by trivial : F ∈ (⊤ : Submodule ℂ C(UnitAddTorus ι, ℂ)))

end LambertDigits.Averages
end TorusPreparation_001
