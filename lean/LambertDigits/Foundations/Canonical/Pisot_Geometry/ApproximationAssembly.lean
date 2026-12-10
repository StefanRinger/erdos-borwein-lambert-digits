

import Mathlib.Analysis.Normed.Group.AddCircle
import LambertDigits.Foundations.Canonical.Pisot_Geometry.SequencesAssembly
import LambertDigits.Pisot.Geometry.TorusAssembly

section Approximation_000

/-!
# Passing from mean-distance approximants to actual Haar genericity

All distances are the existing Mathlib distances on the finite unit torus.
Uniform continuity and the actual supremum norm of each continuous test
give the mean estimate. No entropy, approximation, or genericity theorem
is assumed. The periodic-addition conclusion starts with a genuine Pisot
power orbit, as required by the residue-class theorem.
-/

noncomputable section

open Filter Finset MeasureTheory
open scoped Topology

namespace LambertDigits.Pisot.Geometry

/-- Ordinary Cesàro mean distance on the finite unit torus. -/
def torusMeanDistance {ι : Type*} [Fintype ι]
    (x y : ℕ → UnitAddTorus ι) (N : ℕ) : ℝ :=
  (∑ n ∈ range N, dist (x n) (y n)) / (N : ℝ)

/-- Approximation by actual periodic torus sequences in Cesàro mean distance. -/
def MeanPeriodicApproximation {ι : Type*} [Fintype ι]
    (e : ℕ → UnitAddTorus ι) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ h : ℕ, 0 < h ∧ ∃ p : ℕ → UnitAddTorus ι,
    Function.Periodic p h ∧
      ∀ᶠ N : ℕ in atTop, torusMeanDistance e p N < ε

theorem torusMeanDistance_nonneg {ι : Type*} [Fintype ι]
    (x y : ℕ → UnitAddTorus ι) (N : ℕ) : 0 ≤ torusMeanDistance x y N := by
  exact div_nonneg (sum_nonneg fun _ _ => dist_nonneg) (Nat.cast_nonneg N)

/-- Translation by the same varying torus point preserves mean distance. -/
theorem torusMeanDistance_add_left {ι : Type*} [Fintype ι]
    (z x y : ℕ → UnitAddTorus ι) (N : ℕ) :
    torusMeanDistance (fun n => z n + x n) (fun n => z n + y n) N =
      torusMeanDistance x y N := by
  simp only [torusMeanDistance, dist_add_left]

/-- Uniform continuity and compact boundedness give an affine distance
majorant for every actual continuous complex test. -/
theorem exists_torusTest_distance_bound {ι : Type*} [Fintype ι]
    (F : C(UnitAddTorus ι, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : UnitAddTorus ι,
      ‖F u - F v‖ ≤ ε + C * dist u v := by
  obtain ⟨δ, hδ, huniform⟩ := F.uniform_continuity ε hε
  let C : ℝ := (2 * ‖F‖ + 1) / δ
  have hC : 0 < C := div_pos (by positivity) hδ
  have hCδ : C * δ = 2 * ‖F‖ + 1 := by
    dsimp [C]
    exact div_mul_cancel₀ _ (ne_of_gt hδ)
  refine ⟨C, hC, ?_⟩
  intro u v
  by_cases huv : dist u v < δ
  · have hsmall : ‖F u - F v‖ < ε := by
      simpa only [dist_eq_norm] using huniform huv
    exact hsmall.le.trans
      (le_add_of_nonneg_right (mul_nonneg hC.le dist_nonneg))
  · calc
      ‖F u - F v‖ ≤ ‖F u‖ + ‖F v‖ := norm_sub_le _ _
      _ ≤ 2 * ‖F‖ := by linarith [F.norm_coe_le_norm u, F.norm_coe_le_norm v]
      _ ≤ C * δ := by rw [hCδ]; linarith
      _ ≤ C * dist u v := mul_le_mul_of_nonneg_left (le_of_not_gt huv) hC.le
      _ ≤ ε + C * dist u v := le_add_of_nonneg_left hε.le

/-- The pointwise affine distance bound passes to actual complex Cesàro
means, with no independence or equidistribution hypothesis. -/
theorem norm_jointTorusCesaro_sub_le {ι : Type*} [Fintype ι]
    (x y : ℕ → UnitAddTorus ι) (F : C(UnitAddTorus ι, ℂ)) {ε C : ℝ}
    (hbound : ∀ u v : UnitAddTorus ι, ‖F u - F v‖ ≤ ε + C * dist u v)
    {N : ℕ} (hN : 0 < N) :
    ‖LambertDigits.Averages.jointTorusCesaro x F N -
        LambertDigits.Averages.jointTorusCesaro y F N‖ ≤
      ε + C * torusMeanDistance x y N := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [LambertDigits.Averages.jointTorusCesaro, ← sub_div,
    ← sum_sub_distrib, norm_div, norm_natCast]
  calc
    _ ≤ (∑ n ∈ range N, ‖F (x n) - F (y n)‖) / (N : ℝ) :=
      div_le_div_of_nonneg_right (norm_sum_le _ _) hNR.le
    _ ≤ (∑ n ∈ range N, (ε + C * dist (x n) (y n))) / (N : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum fun n _ => hbound (x n) (y n)) hNR.le
    _ = ε + C * torusMeanDistance x y N := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
      unfold torusMeanDistance
      field_simp [ne_of_gt hNR]
      <;> ring

/-- Arbitrarily close Haar-generic approximants in eventual Cesàro mean
distance force the actual sequence to be Haar-generic. -/
theorem haarGeneric_of_mean_approximation {ι : Type*} [Fintype ι]
    (x : ℕ → UnitAddTorus ι)
    (happrox : ∀ η : ℝ, 0 < η → ∃ y : ℕ → UnitAddTorus ι,
      HaarGeneric y ∧ ∀ᶠ N : ℕ in atTop, torusMeanDistance x y N < η) :
    HaarGeneric x := by
  intro F
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := exists_torusTest_distance_bound F (show 0 < ε / 4 by positivity)
  obtain ⟨y, hy, hnear⟩ := happrox (ε / (4 * C)) (by positivity)
  have hyF := Metric.tendsto_nhds.mp (hy F) (ε / 2) (by positivity)
  filter_upwards [hnear, hyF, eventually_ge_atTop (1 : ℕ)] with N hmean hyN hN
  have hb := norm_jointTorusCesaro_sub_le x y F hbound (by omega : 0 < N)
  have hsmall : C * torusMeanDistance x y N < ε / 4 := by
    calc
      _ < C * (ε / (4 * C)) := mul_lt_mul_of_pos_left hmean hC
      _ = ε / 4 := by field_simp [ne_of_gt hC]
  have hdist : dist (LambertDigits.Averages.jointTorusCesaro x F N)
      (LambertDigits.Averages.jointTorusCesaro y F N) < ε / 2 := by
    rw [dist_eq_norm]
    linarith
  calc
    _ ≤ dist (LambertDigits.Averages.jointTorusCesaro x F N)
          (LambertDigits.Averages.jointTorusCesaro y F N) +
        dist (LambertDigits.Averages.jointTorusCesaro y F N)
          (∫ z, F z ∂LambertDigits.Averages.jointTorusHaar ι) := dist_triangle _ _ _
    _ < ε := by linarith

/-- Mean-periodic perturbations preserve Haar genericity of a genuine
Pisot power orbit. This is the forward implication used in the relevant section.
-/
theorem haarGeneric_torusPowerOrbit_add_meanPeriodic {β t : ℝ}
    (hβ : IsPisot β)
    (hHaar : HaarGeneric (torusPowerOrbit β t (pisotDegree β)))
    (e : ℕ → UnitAddTorus (Fin (pisotDegree β)))
    (he : MeanPeriodicApproximation e) :
    HaarGeneric (fun n => torusPowerOrbit β t (pisotDegree β) n + e n) := by
  apply haarGeneric_of_mean_approximation
  intro ε hε
  obtain ⟨h, hh, p, hp, hnear⟩ := he ε hε
  refine ⟨fun n => torusPowerOrbit β t (pisotDegree β) n + p n,
    haarGeneric_torusPowerOrbit_add_periodic hβ hHaar hh p hp, ?_⟩
  simpa only [torusMeanDistance_add_left] using hnear

end LambertDigits.Pisot.Geometry

end

#print axioms LambertDigits.Pisot.Geometry.norm_jointTorusCesaro_sub_le
#print axioms LambertDigits.Pisot.Geometry.haarGeneric_of_mean_approximation
#print axioms LambertDigits.Pisot.Geometry.haarGeneric_torusPowerOrbit_add_meanPeriodic
end Approximation_000

section Approximation_001

/-!
# The concrete Pisot bilateral identity

The stable conjugate sums satisfy the actual companion-matrix recurrence.
An auxiliary linear splitting is used only at the integer trace vector.
No global spectral-projection or commutation property is asserted.
-/

noncomputable section
open Finset LambertDigits.Averages.MatrixCore
open scoped Matrix

namespace LambertDigits.Pisot.Geometry

private theorem embedding_minpoly_root (β : ℝ) (σ : PisotField β →ₐ[ℚ] ℂ) :
    Polynomial.aeval (σ (pisotGenerator β)) (minpoly ℤ β) = 0 := by
  have h := minpoly.aeval_algHom ℤ (σ.restrictScalars ℤ) (pisotGenerator β)
  change Polynomial.aeval (σ (pisotGenerator β))
    (minpoly ℤ (pisotGenerator β)) = 0 at h
  simpa only [minpoly_pisotGenerator] using h

private theorem companion_shift_power (p : Polynomial ℤ) (hp : p.Monic)
    (z : ℂ) (hz : Polynomial.aeval z p = 0) (m : ℕ) :
    (companionMatrix p).map (Int.castRingHom ℂ) *ᵥ
        (fun i : Fin p.natDegree => z ^ (m + i.val)) =
      (fun i : Fin p.natDegree => z ^ (m + 1 + i.val)) := by
  have hvec : (fun i : Fin p.natDegree => z ^ (m + i.val)) =
      z ^ m • powerVector p.natDegree z := by
    funext i
    simp only [powerVector, Pi.smul_apply, smul_eq_mul, pow_add]
  rw [hvec, Matrix.mulVec_smul, companionMatrix_mulVec_powerVector p hp z hz,
    smul_smul]
  funext i
  simp only [powerVector, Pi.smul_apply, smul_eq_mul, pow_add, pow_succ,
    pow_one, mul_assoc]

private theorem integerMatrix_mulVec_re {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℤ) (z : ι → ℂ) :
    A.map (Int.castRingHom ℝ) *ᵥ (fun i => (z i).re) =
      (fun i => ((A.map (Int.castRingHom ℂ) *ᵥ z) i).re) := by
  funext i
  change (∑ j, (A i j : ℝ) * (z j).re) =
    (∑ j, (A i j : ℂ) * z j).re
  have hs : (∑ j, (A i j : ℂ) * z j).re =
      ∑ j, ((A i j : ℂ) * z j).re :=
    map_sum Complex.reAddGroupHom (fun j => (A i j : ℂ) * z j) Finset.univ
  rw [hs]
  simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    zero_mul, sub_zero]

/-- The explicit stable conjugate sums satisfy the genuine matrix recurrence. -/
theorem pisotStableSums_recurrence {β : ℝ} (hβ : IsPisot β) (m : ℕ) :
    (companionMatrix (minpoly ℤ β)).map (Int.castRingHom ℝ) *ᵥ
        pisotStableSums hβ m = pisotStableSums hβ (m + 1) := by
  classical
  let M : Matrix (Fin (pisotDegree β)) (Fin (pisotDegree β)) ℤ :=
    companionMatrix (minpoly ℤ β)
  let A : Matrix (Fin (pisotDegree β)) (Fin (pisotDegree β)) ℂ :=
    M.map (Int.castRingHom ℂ)
  let C : ℕ → Fin (pisotDegree β) → ℂ := fun n =>
    ∑ σ ∈ pisotOtherEmbeddings hβ,
      (fun i => (σ (pisotGenerator β)) ^ (n + i.val))
  have hC : A *ᵥ C m = C (m + 1) := by
    dsimp [C]
    rw [Matrix.mulVec_sum]
    apply Finset.sum_congr rfl
    intro σ _
    exact companion_shift_power (minpoly ℤ β) (minpoly.monic hβ.2.1)
      (σ (pisotGenerator β)) (embedding_minpoly_root β σ) m
  have hRe : ∀ n, (fun i => (C n i).re) = pisotStableSums hβ n := by
    intro n
    funext i
    simp only [C, Finset.sum_apply, pisotStableSums]
  have hmain : M.map (Int.castRingHom ℝ) *ᵥ pisotStableSums hβ m =
      pisotStableSums hβ (m + 1) := by
    calc
      _ = M.map (Int.castRingHom ℝ) *ᵥ (fun i => (C m i).re) :=
        congrArg (fun x : Fin (pisotDegree β) → ℝ =>
          M.map (Int.castRingHom ℝ) *ᵥ x) (hRe m).symm
      _ = (fun i => ((A *ᵥ C m) i).re) := integerMatrix_mulVec_re M (C m)
      _ = (fun i => (C (m + 1) i).re) :=
        congrArg (fun x : Fin (pisotDegree β) → ℂ => fun i => (x i).re) hC
      _ = _ := hRe (m + 1)
  exact hmain

theorem pisotTraceVector_sub_powerVector {β : ℝ} (hβ : IsPisot β) :
    intVectorCast (pisotTraceVector hβ) - powerVector (pisotDegree β) β =
      pisotStableSums hβ 0 := by
  funext i
  change (pisotTraceVector hβ i : ℝ) - β ^ i.val = pisotStableSums hβ 0 i
  rw [pisotTraceVector_real_decomposition hβ i]
  abel

/-- Every power of the actual real matrix operator on the stable initial
vector equals the explicit summable conjugate kernel. -/
theorem pisotStableSums_power_identity {β : ℝ} (hβ : IsPisot β) (m : ℕ) :
    (integerMatrixEquiv (companionMatrix (minpoly ℤ β))
        (pisot_companionMatrix_det_ne_zero hβ) ^ m)
      (intVectorCast (pisotTraceVector hβ) - powerVector (pisotDegree β) β) =
        pisotStableSums hβ m := by
  let M : Matrix (Fin (pisotDegree β)) (Fin (pisotDegree β)) ℤ :=
    companionMatrix (minpoly ℤ β)
  let E : (Fin (pisotDegree β) → ℝ) ≃ₗ[ℝ] (Fin (pisotDegree β) → ℝ) :=
    integerMatrixEquiv M (pisot_companionMatrix_det_ne_zero hβ)
  let x : Fin (pisotDegree β) → ℝ :=
    intVectorCast (pisotTraceVector hβ) - powerVector (pisotDegree β) β
  have hmain (n : ℕ) : (E ^ n) x = pisotStableSums hβ n := by
    induction n with
    | zero =>
      change x = pisotStableSums hβ 0
      exact pisotTraceVector_sub_powerVector hβ
    | succ n ih =>
      calc
        (E ^ (n + 1)) x = E ((E ^ n) x) := by
          rw [pow_succ', LinearEquiv.mul_apply]
        _ = E (pisotStableSums hβ n) := congrArg E ih
        _ = M.map (Int.castRingHom ℝ) *ᵥ pisotStableSums hβ n :=
          integerMatrixEquiv_apply M _ _
        _ = _ := pisotStableSums_recurrence hβ n
  exact hmain m

/-- This auxiliary splitting is only used at the trace vector. It is not
asserted to be the spectral projection on arbitrary vectors. -/
private def pisotTraceSplitter {β : ℝ} (hβ : IsPisot β) :
    (Fin (pisotDegree β) → ℝ) →ₗ[ℝ] (Fin (pisotDegree β) → ℝ) where
  toFun x := (x ⟨0, pisotDegree_pos_of_isIntegral hβ.2.1⟩ /
    (pisotTraceVector hβ ⟨0, pisotDegree_pos_of_isIntegral hβ.2.1⟩ : ℝ)) •
      powerVector (pisotDegree β) β
  map_add' x y := by
    simp only [Pi.add_apply, add_div, add_smul]
  map_smul' c x := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_div_assoc, smul_smul]

private theorem pisotTraceSplitter_trace {β : ℝ} (hβ : IsPisot β) :
    pisotTraceSplitter hβ (intVectorCast (pisotTraceVector hβ)) =
      powerVector (pisotDegree β) β := by
  have hc : (pisotTraceVector hβ
      ⟨0, pisotDegree_pos_of_isIntegral hβ.2.1⟩ : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (ne_of_gt (pisotTraceVector_first_pos hβ))
  change ((pisotTraceVector hβ ⟨0, pisotDegree_pos_of_isIntegral hβ.2.1⟩ : ℝ) /
    (pisotTraceVector hβ ⟨0, pisotDegree_pos_of_isIntegral hβ.2.1⟩ : ℝ)) •
      powerVector (pisotDegree β) β = _
  rw [div_self hc, one_smul]

/-- The literal M1 identity for the paper's consecutive-power torus point.
All matrix, trace-vector and stable-kernel identifications are conclusions;
the remaining `HasSum` premise is the actual scalar series convergence. -/
theorem pisot_bilateral_identity_of_hasSum {β α : ℝ} (hβ : IsPisot β)
    (u : ℕ → ℤ)
    (hs : HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) α) (m : ℕ) :
    torusPowerOrbit β α (pisotDegree β) m =
      torusClass ((∑' j : ℕ, ((u (m + j + 1) : ℝ) / β ^ (j + 1)) •
          powerVector (pisotDegree β) β) -
        ∑ j ∈ Finset.range m, (u (m - j) : ℝ) • pisotStableSums hβ j) := by
  let M : Matrix (Fin (pisotDegree β)) (Fin (pisotDegree β)) ℤ :=
    companionMatrix (minpoly ℤ β)
  let E : (Fin (pisotDegree β) → ℝ) ≃ₗ[ℝ]
      (Fin (pisotDegree β) → ℝ) :=
    integerMatrixEquiv M (pisot_companionMatrix_det_ne_zero hβ)
  let v : Fin (pisotDegree β) → ℤ := pisotTraceVector hβ
  let w : Fin (pisotDegree β) → ℝ := powerVector (pisotDegree β) β
  let P : (Fin (pisotDegree β) → ℝ) →ₗ[ℝ]
      (Fin (pisotDegree β) → ℝ) := pisotTraceSplitter hβ
  let S : (Fin (pisotDegree β) → ℝ) →ₗ[ℝ]
      (Fin (pisotDegree β) → ℝ) :=
    LinearMap.id - P
  have hPS : P + S = LinearMap.id := by dsimp [S]; abel
  have hPv : P (intVectorCast v) = w := pisotTraceSplitter_trace hβ
  have hEw : E w = β • w := by
    calc
      E w = M.map (Int.castRingHom ℝ) *ᵥ w := integerMatrixEquiv_apply M _ w
      _ = β • w := companionMatrix_mulVec_powerVector (minpoly ℤ β)
        (minpoly.monic hβ.2.1) β (minpoly.aeval ℤ β)
  have hSv : S (intVectorCast v) = intVectorCast v - w := by
    change intVectorCast v - P (intVectorCast v) = _
    rw [hPv]
  have hstable : ∀ j : ℕ, (E ^ j) (S (intVectorCast v)) = pisotStableSums hβ j := by
    intro j
    rw [hSv]
    exact pisotStableSums_power_identity hβ j
  have h := beta_bilateral_identity_of_hasSum M (pisot_companionMatrix_det_ne_zero hβ)
    P S hPS u v (lt_trans zero_lt_one hβ.1).ne'
    (by rw [hPv]; exact hEw) hs m
  change torusClass ((E ^ m) (α • P (intVectorCast v))) =
    torusClass ((∑' j : ℕ, ((u (m + j + 1) : ℝ) / β ^ (j + 1)) •
      P (intVectorCast v)) - ∑ j ∈ Finset.range m,
        (u (m - j) : ℝ) • (E ^ j) (S (intVectorCast v))) at h
  rw [hPv] at h
  have hleft : torusClass ((E ^ m) (α • w)) =
      torusPowerOrbit β α (pisotDegree β) m := by
    calc
      _ = torusClass (α • ((E ^ m) w)) :=
        congrArg torusClass ((E ^ m).map_smul α w)
      _ = torusClass (α • (β ^ m • w)) :=
        congrArg (fun x : Fin (pisotDegree β) → ℝ => torusClass (α • x))
          (linearEquiv_pow_apply_of_eq_smul E hEw m)
      _ = _ := by
        funext i
        change ((α * (β ^ m * β ^ i.val) : ℝ) : UnitAddCircle) =
          ((β ^ (m + i.val) * α : ℝ) : UnitAddCircle)
        apply congrArg (fun x : ℝ => (x : UnitAddCircle))
        rw [pow_add]
        ring
  apply hleft.symm.trans
  simpa only [hstable] using h

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.pisotStableSums_recurrence
#print axioms LambertDigits.Pisot.Geometry.pisotStableSums_power_identity
#print axioms LambertDigits.Pisot.Geometry.pisot_bilateral_identity_of_hasSum
end
end Approximation_001

section Approximation_002

/-! # Concrete estimates for thin divisor perturbations in a Pisot base

The quotient distance and both kernels are the actual objects occurring in
the Pisot bilateral identity. No additivity assumption on the coefficients
is used. All norms on finite real vector spaces are Mathlib's product norm.
-/

noncomputable section

open Filter Finset LambertDigits.Averages.MatrixCore
open scoped Topology

namespace LambertDigits.Pisot.Geometry

/-- The coordinate quotient to the unit torus does not increase distance. -/
theorem torusClass_dist_le_norm {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    dist (torusClass x) (torusClass y) ≤ ‖x - y‖ := by
  apply (dist_pi_le_iff (norm_nonneg (x - y))).mpr
  intro i
  calc
    dist (torusClass x i) (torusClass y i) =
        ‖((x i - y i : ℝ) : UnitAddCircle)‖ := by
      change dist ((x i : ℝ) : UnitAddCircle) ((y i : ℝ) : UnitAddCircle) = _
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
    _ ≤ ‖x i - y i‖ := QuotientAddGroup.norm_mk_le_norm
    _ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) i

/-- The first moment of the actual stable Pisot kernel is summable. -/
theorem pisotStableSums_firstMoment_norm_summable {β : ℝ} (hβ : IsPisot β) :
    Summable (fun m : ℕ => (m : ℝ) * ‖pisotStableSums hβ m‖) := by
  classical
  have hcoord (i : Fin (pisotDegree β)) :
      Summable (fun m : ℕ => (m : ℝ) * pisotStableSums hβ m i) := by
    have hc : Summable (fun m : ℕ =>
        ∑ σ ∈ pisotOtherEmbeddings hβ,
          (m : ℂ) * (σ (pisotGenerator β)) ^ (m + i.val)) := by
      apply summable_sum
      intro σ hσ
      have hg := summable_pow_mul_geometric_of_norm_lt_one 1
        (pisot_embedding_strict_contraction hβ σ
          ((mem_pisotOtherEmbeddings hβ σ).mp hσ))
      simpa only [pow_one, pow_add, mul_assoc] using
        hg.mul_right ((σ (pisotGenerator β)) ^ i.val)
    convert (Complex.hasSum_re hc.hasSum).summable using 1
    funext m
    rw [← Finset.mul_sum]
    simp only [pisotStableSums, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero]
  have hv : Summable (fun m : ℕ => (m : ℝ) • pisotStableSums hβ m) :=
    Pi.summable.mpr hcoord
  simpa only [norm_smul, Real.norm_natCast] using hv.norm

/-- A convenient first-moment weight, matching the forward convolution
estimate already proved in the convolution-means component. -/
theorem pisotStableSums_weighted_norm_summable {β : ℝ} (hβ : IsPisot β) :
    Summable (fun m : ℕ => ((m : ℝ) + 2) * ‖pisotStableSums hβ m‖) := by
  convert (pisotStableSums_firstMoment_norm_summable hβ).add
    ((pisotStableSums_norm_summable hβ).mul_left 2) using 1
  funext m
  ring

/-- The expanding eigenline gives a summable first-moment forward kernel
for every real base greater than one and every fixed normed real vector. -/
theorem summable_weighted_inverse_power_smul
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {β : ℝ} (hβ : 1 < β) (v : V) :
    Summable (fun j : ℕ => ((j : ℝ) + 2) * ‖(β ^ (j + 1))⁻¹ • v‖) := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  have hr : ‖β⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hβ0.le)]
    exact inv_lt_one_of_one_lt₀ hβ
  have hg : Summable (fun j : ℕ => (β⁻¹) ^ j) :=
    summable_geometric_of_norm_lt_one hr
  have hj : Summable (fun j : ℕ => (j : ℝ) * (β⁻¹) ^ j) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
  have hw : Summable (fun j : ℕ => ((j : ℝ) + 2) * (β⁻¹) ^ j) := by
    convert hj.add (hg.mul_left 2) using 1
    funext j
    ring
  refine Summable.congr (hw.mul_right (β⁻¹ * ‖v‖)) ?_
  intro j
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hβ0.le _)), inv_pow, pow_succ]
  ring

/-- The literal forward kernel from the companion-matrix eigenline. -/
def pisotForwardKernel (β : ℝ) (j : ℕ) : Fin (pisotDegree β) → ℝ :=
  (β ^ (j + 1))⁻¹ • powerVector (pisotDegree β) β

theorem pisotForwardKernel_weighted_norm_summable {β : ℝ} (hβ : IsPisot β) :
    Summable (fun j : ℕ => ((j : ℝ) + 2) * ‖pisotForwardKernel β j‖) :=
  summable_weighted_inverse_power_smul hβ.1 _

/-- The finite constant controlling both bilateral coefficient tails. -/
def pisotKernelMass {β : ℝ} (hβ : IsPisot β) : ℝ :=
  (∑' j : ℕ, ((j : ℝ) + 2) * ‖pisotForwardKernel β j‖) +
    ∑' j : ℕ, ‖pisotStableSums hβ j‖

theorem pisotKernelMass_nonneg {β : ℝ} (hβ : IsPisot β) :
    0 ≤ pisotKernelMass hβ := by
  apply add_nonneg
  · exact tsum_nonneg (fun j => mul_nonneg (by positivity) (norm_nonneg _))
  · exact tsum_nonneg (fun j => norm_nonneg _)

/-- The genuine power orbit of an integer series has mean distance
controlled by the absolute coefficient prefix constant. Both sides use
the kernels already identified by the companion-matrix bilateral theorem. -/
theorem sum_dist_pisotPowerOrbit_le_of_prefix {β α C : ℝ}
    (hβ : IsPisot β) (u : ℕ → ℤ)
    (hs : HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) α)
    (hC : 0 ≤ C)
    (hmean : ∀ K : ℕ, ∑ n ∈ Icc 1 K, |(u n : ℝ)| ≤ C * K)
    {N : ℕ} (hN : 1 ≤ N) :
    (∑ m ∈ Icc 1 N, dist (torusPowerOrbit β α (pisotDegree β) m) 0) ≤
      C * N * pisotKernelMass hβ := by
  let a := pisotForwardKernel β
  let b := pisotStableSums hβ
  have ha : Summable (fun j : ℕ => ((j : ℝ) + 2) * ‖a j‖) :=
    pisotForwardKernel_weighted_norm_summable hβ
  have hb : Summable (fun j : ℕ => ‖b j‖) := pisotStableSums_norm_summable hβ
  have hforward (m : ℕ) :
      (∑' j : ℕ, ((u (m + j + 1) : ℝ) / β ^ (j + 1)) •
        powerVector (pisotDegree β) β) =
      ∑' j : ℕ, (u (m + j + 1) : ℝ) • a j := by
    apply tsum_congr
    intro j
    simp only [a, pisotForwardKernel, smul_smul, div_eq_mul_inv]
  have hpoint (m : ℕ) :
      dist (torusPowerOrbit β α (pisotDegree β) m) 0 ≤
        (∑' j : ℕ, |(u (m + j + 1) : ℝ)| * ‖a j‖) +
          ∑ j ∈ range m, |(u (m - j) : ℝ)| * ‖b j‖ := by
    rw [pisot_bilateral_identity_of_hasSum hβ u hs m, hforward m]
    let F : Fin (pisotDegree β) → ℝ :=
      ∑' j : ℕ, (u (m + j + 1) : ℝ) • a j
    let G : Fin (pisotDegree β) → ℝ :=
      ∑ j ∈ range m, (u (m - j) : ℝ) • b j
    have hf := summable_abs_forward_convolution hC hmean
      (fun j => norm_nonneg (a j)) ha m
    have hfnorm : ‖F‖ ≤ ∑' j : ℕ, |(u (m + j + 1) : ℝ)| * ‖a j‖ := by
      apply tsum_of_norm_bounded hf.hasSum
      intro j
      simp only [norm_smul, Real.norm_eq_abs]
      exact le_rfl
    have hgnorm : ‖G‖ ≤ ∑ j ∈ range m, |(u (m - j) : ℝ)| * ‖b j‖ := by
      calc
        _ ≤ ∑ j ∈ range m, ‖(u (m - j) : ℝ) • b j‖ := norm_sum_le _ _
        _ = _ := by simp only [norm_smul, Real.norm_eq_abs]
    have hquot : dist (torusClass (F - G)) 0 ≤ ‖F - G‖ := by
      have hz : torusClass (0 : Fin (pisotDegree β) → ℝ) =
          (0 : UnitAddTorus (Fin (pisotDegree β))) := by
        funext i
        change ((0 : ℝ) : AddCircle (1 : ℝ)) = 0
        rfl
      simpa only [sub_zero, hz] using
        torusClass_dist_le_norm (F - G) 0
    exact hquot.trans ((norm_sub_le F G).trans (add_le_add hfnorm hgnorm))
  calc
    _ ≤ ∑ m ∈ Icc 1 N,
        ((∑' j : ℕ, |(u (m + j + 1) : ℝ)| * ‖a j‖) +
          ∑ j ∈ range m, |(u (m - j) : ℝ)| * ‖b j‖) :=
      Finset.sum_le_sum (fun m _ => hpoint m)
    _ = (∑ m ∈ Icc 1 N, ∑' j : ℕ, |(u (m + j + 1) : ℝ)| * ‖a j‖) +
        ∑ m ∈ Icc 1 N, ∑ j ∈ range m, |(u (m - j) : ℝ)| * ‖b j‖ :=
      Finset.sum_add_distrib
    _ ≤ (C * N * ∑' j : ℕ, ((j : ℝ) + 2) * ‖a j‖) +
        C * N * ∑' j : ℕ, ‖b j‖ :=
      add_le_add
        (sum_abs_forward_convolution_le hC hmean (fun j => norm_nonneg (a j)) ha hN)
        (sum_abs_backward_convolution_le hC hmean (fun j => norm_nonneg (b j)) hb N)
    _ = _ := by simp only [pisotKernelMass, a, b]; ring

/-- The finite divisor cutoff is bounded on every positive natural index,
so its actual beta series converges without any condition on `c`. -/
theorem hasSum_betaSeries_periodicDivisorCutoff {β : ℝ} (hβ : 1 < β)
    (c : ℕ → ℤ) (Q : ℕ) :
    HasSum (fun n : ℕ =>
      (periodicDivisorCutoff c Q (n + 1 : ℕ) : ℝ) / β ^ (n + 1))
      (betaSeries β (fun n : ℕ => periodicDivisorCutoff c Q (n : ℤ))) := by
  let u : ℕ → ℤ := fun n => periodicDivisorCutoff c Q (n : ℤ)
  let K : ℝ := ∑ a ∈ Icc 1 Q, |(c a : ℝ)|
  have hK : 0 ≤ K := sum_nonneg (fun _ _ => abs_nonneg _)
  have hbound : ∀ n : ℕ, 1 ≤ n → |(u n : ℝ)| ≤ K * (n : ℝ) := by
    intro n hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    calc
      _ ≤ K := abs_periodicDivisorCutoff_real_le c Q (n : ℤ)
      _ = K * 1 := (mul_one K).symm
      _ ≤ K * n := mul_le_mul_of_nonneg_left hnR hK
  exact hasSum_betaSeries_of_linear_bound (β := β) hβ (u := u) (C := K) hbound

/-- The actual periodic torus approximant obtained by completing both
tails of the cutoff coefficient sequence on all integer times. -/
def pisotPeriodicDivisorApprox {β : ℝ} (hβ : IsPisot β)
    (c : ℕ → ℤ) (Q : ℕ) : ℕ → UnitAddTorus (Fin (pisotDegree β)) := fun m =>
  torusClass (periodicBilateral
    (fun n : ℤ => (periodicDivisorCutoff c Q n : ℝ))
    (pisotForwardKernel β) (pisotStableSums hβ) (m : ℤ))

theorem pisotPeriodicDivisorApprox_periodic {β : ℝ} (hβ : IsPisot β)
    (c : ℕ → ℤ) (Q : ℕ) :
    Function.Periodic (pisotPeriodicDivisorApprox hβ c Q) Q.factorial := by
  have hu : Function.Periodic
      (fun n : ℤ => (periodicDivisorCutoff c Q n : ℝ)) (Q.factorial : ℤ) := by
    intro n
    exact congrArg (fun z : ℤ => (z : ℝ)) (periodicDivisorCutoff_periodic c Q n)
  have hp := periodicBilateral_periodic
    (fun n : ℤ => (periodicDivisorCutoff c Q n : ℝ))
    (pisotForwardKernel β) (pisotStableSums hβ) hu
  intro m
  apply congrArg torusClass
  simpa only [Nat.cast_add] using hp (m : ℤ)

/-- The cutoff series has precisely the finite-backward expression whose
completion was proved to have vanishing error. -/
theorem torusPowerOrbit_cutoff_eq_finiteBackwardBilateral
    {β : ℝ} (hβ : IsPisot β) (c : ℕ → ℤ) (Q m : ℕ) :
    torusPowerOrbit β
      (betaSeries β (fun n : ℕ => periodicDivisorCutoff c Q (n : ℤ)))
      (pisotDegree β) m =
    torusClass (finiteBackwardBilateral
      (fun n : ℤ => (periodicDivisorCutoff c Q n : ℝ))
      (pisotForwardKernel β) (pisotStableSums hβ) m) := by
  rw [pisot_bilateral_identity_of_hasSum hβ
    (fun n : ℕ => periodicDivisorCutoff c Q (n : ℤ))
    (hasSum_betaSeries_periodicDivisorCutoff hβ.1 c Q) m]
  apply congrArg torusClass
  unfold finiteBackwardBilateral
  congr 1
  · apply tsum_congr
    intro j
    simp only [pisotForwardKernel, smul_smul, div_eq_mul_inv,
      Nat.cast_add, Nat.cast_one]
  · apply Finset.sum_congr rfl
    intro j hj
    have hjm : j ≤ m := Nat.le_of_lt (mem_range.mp hj)
    rw [Nat.cast_sub hjm]

/-- For each cutoff, replacing the finite backward expression by the
periodic completion changes the true torus orbit by a distance tending
to zero. This is an ordinary pointwise limit. -/
theorem torusPowerOrbit_cutoff_distance_tendsto_zero
    {β : ℝ} (hβ : IsPisot β) (c : ℕ → ℤ) (Q : ℕ) :
    Tendsto (fun m : ℕ => dist
      (torusPowerOrbit β
        (betaSeries β (fun n : ℕ => periodicDivisorCutoff c Q (n : ℤ)))
        (pisotDegree β) m)
      (pisotPeriodicDivisorApprox hβ c Q m)) atTop (𝓝 0) := by
  let u : ℤ → ℝ := fun n => (periodicDivisorCutoff c Q n : ℝ)
  let a := pisotForwardKernel β
  let b := pisotStableSums hβ
  let K : ℝ := ∑ a ∈ Icc 1 Q, |(c a : ℝ)|
  have hK : 0 ≤ K := sum_nonneg (fun _ _ => abs_nonneg _)
  have hu : ∀ n : ℤ, |u n| ≤ K := abs_periodicDivisorCutoff_real_le c Q
  have he := finiteBackwardBilateral_error_tendsto_zero u a b hK hu
    (pisotStableSums_norm_summable hβ)
  have hn : Tendsto (fun m : ℕ =>
      ‖finiteBackwardBilateral u a b m - periodicBilateral u a b (m : ℤ)‖)
      atTop (𝓝 0) := by
    simpa only [norm_zero] using he.norm
  apply squeeze_zero (fun _ => dist_nonneg) _ hn
  intro m
  rw [torusPowerOrbit_cutoff_eq_finiteBackwardBilateral hβ c Q m]
  exact torusClass_dist_le_norm _ _

/-- The pointwise completion error also has Cesàro mean zero. -/
theorem torusMeanDistance_cutoff_tendsto_zero
    {β : ℝ} (hβ : IsPisot β) (c : ℕ → ℤ) (Q : ℕ) :
    Tendsto (fun N : ℕ => torusMeanDistance
      (torusPowerOrbit β
        (betaSeries β (fun n : ℕ => periodicDivisorCutoff c Q (n : ℤ)))
        (pisotDegree β))
      (pisotPeriodicDivisorApprox hβ c Q) N) atTop (𝓝 0) := by
  simpa only [torusMeanDistance, div_eq_mul_inv, mul_comm] using
    (torusPowerOrbit_cutoff_distance_tendsto_zero hβ c Q).cesaro

/-- The paper's positive-prefix estimate controls the `range N` mean;
the sole additional term is the actual distance at time zero. -/
theorem torusMeanDistance_le_of_Icc {ι : Type*} [Fintype ι]
    (x y : ℕ → UnitAddTorus ι) {A : ℝ}
    (hA : ∀ N : ℕ, 1 ≤ N →
      (∑ n ∈ Icc 1 N, dist (x n) (y n)) ≤ (N : ℝ) * A)
    {N : ℕ} (hN : 1 ≤ N) :
    torusMeanDistance x y N ≤ dist (x 0) (y 0) / (N : ℝ) + A := by
  have hsub : range N ⊆ insert 0 (Icc 1 N) := by
    intro n hn
    simp only [mem_range] at hn
    simp only [mem_insert, mem_Icc]
    omega
  have hsum : (∑ n ∈ range N, dist (x n) (y n)) ≤
      dist (x 0) (y 0) + (N : ℝ) * A := by
    calc
      _ ≤ ∑ n ∈ insert 0 (Icc 1 N), dist (x n) (y n) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => dist_nonneg)
      _ = dist (x 0) (y 0) + ∑ n ∈ Icc 1 N, dist (x n) (y n) := by
        rw [sum_insert (by simp)]
      _ ≤ _ := add_le_add le_rfl (hA N hN)
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  calc
    _ ≤ (dist (x 0) (y 0) + (N : ℝ) * A) / (N : ℝ) :=
      div_le_div_of_nonneg_right hsum (Nat.cast_nonneg N)
    _ = _ := by rw [add_div, mul_div_cancel_left₀ _ hN0]

/-- Arbitrary integer divisor coefficients with summable reciprocal
absolute mass give an actual Pisot torus orbit approximable in Cesàro
mean distance by periodic torus sequences. Additivity is not assumed. -/
theorem meanPeriodicApproximation_fullDivisorSum {β : ℝ} (hβ : IsPisot β)
    {c : ℕ → ℤ} (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a)) :
    MeanPeriodicApproximation
      (torusPowerOrbit β (betaSeries β (fullDivisorSum c)) (pisotDegree β)) := by
  intro ε hε
  let K := pisotKernelMass hβ
  have hK : 0 ≤ K := pisotKernelMass_nonneg hβ
  have hK1 : 0 < K + 1 := by linarith
  have hε3 : 0 < ε / 3 := by positivity
  have hsmall : ∀ᶠ Q : ℕ in atTop,
      LambertDigits.Averages.reciprocalCoeffMass
        (LambertDigits.Averages.divisorCoeffTail c Q) < (ε / 3) / (K + 1) :=
    (LambertDigits.Averages.tendsto_reciprocalCoeffMass_tail hc).eventually_lt_const
      (div_pos hε3 hK1)
  obtain ⟨Q, hQ, hsmallQ⟩ := ((eventually_ge_atTop (1 : ℕ)).and hsmall).exists
  let d := LambertDigits.Averages.reciprocalCoeffMass
    (LambertDigits.Averages.divisorCoeffTail c Q)
  have hd : 0 ≤ d := LambertDigits.Averages.reciprocalCoeffMass_nonneg _
  have hdK : d * K < ε / 3 := by
    calc
      d * K ≤ d * (K + 1) := mul_le_mul_of_nonneg_left (by linarith) hd
      _ < ε / 3 := (lt_div_iff₀ hK1).mp hsmallQ
  let α := betaSeries β (fullDivisorSum c)
  let γ := betaSeries β (fun n : ℕ => periodicDivisorCutoff c Q (n : ℤ))
  let e := torusPowerOrbit β α (pisotDegree β)
  let x := torusPowerOrbit β γ (pisotDegree β)
  let p := pisotPeriodicDivisorApprox hβ c Q
  let g : ℕ → ℤ := fun n =>
    fullDivisorSum c n - periodicDivisorCutoff c Q (n : ℤ)
  have hsg : HasSum (fun n : ℕ => (g (n + 1) : ℝ) / β ^ (n + 1)) (α - γ) := by
    refine HasSum.congr_fun ((hasSum_betaSeries_fullDivisorSum hβ.1 hc).sub
      (hasSum_betaSeries_periodicDivisorCutoff hβ.1 c Q)) ?_
    intro n
    simp only [g, Int.cast_sub, sub_div]
  have hmean : ∀ X : ℕ, (∑ n ∈ Icc 1 X, |(g n : ℝ)|) ≤ d * X := by
    intro X
    simpa only [g, d, mul_comm] using
      sum_abs_fullDivisorSum_sub_periodicDivisorCutoff_le hc hQ X
  have hdist (m : ℕ) : dist (e m) (x m) =
      dist (torusPowerOrbit β (α - γ) (pisotDegree β) m) 0 := by
    have hsub : torusPowerOrbit β (α - γ) (pisotDegree β) m = e m - x m := by
      funext i
      simp only [e, x, torusPowerOrbit, Pi.sub_apply, mul_sub, AddCircle.coe_sub]
    rw [hsub, dist_eq_norm, dist_eq_norm, sub_zero]
  have hIcc (N : ℕ) (hN : 1 ≤ N) :
      (∑ m ∈ Icc 1 N, dist (e m) (x m)) ≤ (N : ℝ) * (d * K) := by
    calc
      _ = ∑ m ∈ Icc 1 N,
          dist (torusPowerOrbit β (α - γ) (pisotDegree β) m) 0 :=
        sum_congr rfl (fun m _ => hdist m)
      _ ≤ d * N * pisotKernelMass hβ :=
        sum_dist_pisotPowerOrbit_le_of_prefix hβ g hsg hd hmean hN
      _ = _ := by dsimp only [K]; ring
  have hcomplete : Tendsto (fun N => torusMeanDistance x p N) atTop (𝓝 0) :=
    torusMeanDistance_cutoff_tendsto_zero hβ c Q
  have hfirst : Tendsto (fun N : ℕ => dist (e 0) (x 0) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have htriangle (N : ℕ) : torusMeanDistance e p N ≤
      torusMeanDistance e x N + torusMeanDistance x p N := by
    calc
      _ ≤ (∑ n ∈ range N, (dist (e n) (x n) + dist (x n) (p n))) / (N : ℝ) :=
        div_le_div_of_nonneg_right
          (sum_le_sum (fun n _ => dist_triangle (e n) (x n) (p n)))
          (Nat.cast_nonneg N)
      _ = _ := by rw [sum_add_distrib, add_div]; rfl
  refine ⟨Q.factorial, Nat.factorial_pos Q, p,
    pisotPeriodicDivisorApprox_periodic hβ c Q, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hfirst.eventually_lt_const hε3, hcomplete.eventually_lt_const hε3] with N hN hfirstN hcompleteN
  have hmain := torusMeanDistance_le_of_Icc e x hIcc hN
  exact lt_of_le_of_lt (htriangle N) (by linarith)

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.torusClass_dist_le_norm
#print axioms LambertDigits.Pisot.Geometry.pisotStableSums_firstMoment_norm_summable
#print axioms LambertDigits.Pisot.Geometry.pisotStableSums_weighted_norm_summable
#print axioms LambertDigits.Pisot.Geometry.pisotForwardKernel_weighted_norm_summable
#print axioms LambertDigits.Pisot.Geometry.sum_dist_pisotPowerOrbit_le_of_prefix
#print axioms LambertDigits.Pisot.Geometry.pisotPeriodicDivisorApprox_periodic
#print axioms LambertDigits.Pisot.Geometry.torusPowerOrbit_cutoff_distance_tendsto_zero
#print axioms LambertDigits.Pisot.Geometry.torusMeanDistance_cutoff_tendsto_zero
#print axioms LambertDigits.Pisot.Geometry.meanPeriodicApproximation_fullDivisorSum
end
end Approximation_002

section Approximation_003

/-!
# Removing a mean-periodic genuine torus orbit

The reverse implication starts from the actual power orbit of `t+s`
and adds the actual orbit of `-s`. It asserts no reverse implication
for an arbitrary generic sequence. Series addition uses actual summability
and requires no arithmetic additivity of the sum of coefficient functions.
-/

namespace LambertDigits.Pisot.Geometry

/-- Real addition of starting values is exactly pointwise torus addition. -/
theorem torusPowerOrbit_add (β t s : ℝ) (q : ℕ) :
    torusPowerOrbit β (t + s) q =
      fun n => torusPowerOrbit β t q n + torusPowerOrbit β s q n := by
  funext n i
  simp only [torusPowerOrbit, Pi.add_apply, mul_add, AddCircle.coe_add]

/-- Real negation of the starting value is exactly pointwise torus negation. -/
theorem torusPowerOrbit_neg (β s : ℝ) (q : ℕ) :
    torusPowerOrbit β (-s) q = fun n => -torusPowerOrbit β s q n := by
  funext n i
  simp only [torusPowerOrbit, Pi.neg_apply, mul_neg, AddCircle.coe_neg]

/-- Negating each periodic approximant preserves the same mean error. -/
theorem MeanPeriodicApproximation.neg {ι : Type*} [Fintype ι]
    {e : ℕ → UnitAddTorus ι} (he : MeanPeriodicApproximation e) :
    MeanPeriodicApproximation (fun n => -e n) := by
  intro ε hε
  obtain ⟨h, hh, p, hp, hnear⟩ := he ε hε
  refine ⟨h, hh, fun n => -p n, ?_, ?_⟩
  · intro n
    exact congrArg Neg.neg (hp n)
  · simpa only [torusMeanDistance, dist_neg_neg] using hnear

/-- Adding a mean-periodic genuine power orbit preserves Haar genericity
in both directions. Both uses of the forward theorem concern true Pisot orbits. -/
theorem haarGeneric_torusPowerOrbit_add_iff {β t s : ℝ}
    (hβ : IsPisot β)
    (he : MeanPeriodicApproximation (torusPowerOrbit β s (pisotDegree β))) :
    HaarGeneric (torusPowerOrbit β (t + s) (pisotDegree β)) ↔
      HaarGeneric (torusPowerOrbit β t (pisotDegree β)) := by
  constructor
  · intro hsum
    have hneg : MeanPeriodicApproximation
        (torusPowerOrbit β (-s) (pisotDegree β)) := by
      rw [torusPowerOrbit_neg]
      exact he.neg
    have hrestore : HaarGeneric
        (torusPowerOrbit β ((t + s) + (-s)) (pisotDegree β)) := by
      rw [torusPowerOrbit_add]
      exact haarGeneric_torusPowerOrbit_add_meanPeriodic hβ hsum _ hneg
    simpa only [add_neg_cancel_right] using hrestore
  · intro ht
    rw [torusPowerOrbit_add]
    exact haarGeneric_torusPowerOrbit_add_meanPeriodic hβ ht _ he

/-- Actual convergent beta series add coefficientwise. Neither coefficient
function nor their sum is required to be arithmetically additive. -/
theorem betaSeries_add {β : ℝ} {u e : ℕ → ℤ}
    (hu : Summable (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)))
    (he : Summable (fun n : ℕ => (e (n + 1) : ℝ) / β ^ (n + 1))) :
    betaSeries β (fun n => u n + e n) = betaSeries β u + betaSeries β e := by
  simp only [betaSeries_eq_tsum_succ, Int.cast_add, add_div]
  exact hu.tsum_add he

/-- The sum of two actual beta-series convergence proofs has the actual
coefficientwise-sum beta series as its value. -/
theorem hasSum_betaSeries_add {β : ℝ} {u e : ℕ → ℤ}
    (hu : HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) (betaSeries β u))
    (he : HasSum (fun n : ℕ => (e (n + 1) : ℝ) / β ^ (n + 1)) (betaSeries β e)) :
    HasSum (fun n : ℕ => ((u (n + 1) + e (n + 1) : ℤ) : ℝ) / β ^ (n + 1))
      (betaSeries β (fun n => u n + e n)) := by
  rw [betaSeries_add hu.summable he.summable]
  simpa only [Int.cast_add, add_div] using hu.add he

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.torusPowerOrbit_add
#print axioms LambertDigits.Pisot.Geometry.MeanPeriodicApproximation.neg
#print axioms LambertDigits.Pisot.Geometry.haarGeneric_torusPowerOrbit_add_iff
#print axioms LambertDigits.Pisot.Geometry.betaSeries_add
#print axioms LambertDigits.Pisot.Geometry.hasSum_betaSeries_add
end Approximation_003

section Approximation_004

/-!
# A Haar-generic Pisot power orbit is not approximable by periodic sequences

The paper's periodic-approximation and preservation argument has a short
final contradiction: if the orbit itself were approximable, its negative
would be approximable as well. Preservation would make the constant zero
orbit Haar-generic, contradicting the already proved nonzero-character
obstruction. The preservation theorem is established independently from
full-orbit translation correlations, so this argument is not circular.

The actual Mathlib torus distance and `MeanPeriodicApproximation` are used
unchanged. There is no bound depending on the approximating period.
-/

noncomputable section

open Filter
open scoped Topology

namespace LambertDigits.Pisot.Geometry

/-- The zero power orbit fails the actual Haar tests in every positive
dimension, by the existing integer-approximation Fourier obstruction. -/
theorem not_haarGeneric_zero_powerOrbit (β : ℝ) (q : ℕ) (hq : 0 < q) :
    ¬ HaarGeneric (torusPowerOrbit β 0 q) := by
  apply not_haarGeneric_torusPowerOrbit_of_integer_approx β 0 q hq
    (1 : ℤ) one_ne_zero (fun _ => 0)
  simpa only [Int.cast_one, Int.cast_zero, mul_zero, zero_mul, sub_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

/-- The necessity obstruction in the relevant section: a genuine Haar-generic Pisot orbit
cannot itself be approximated in Cesàro mean distance by periodic sequences.
-/
theorem not_meanPeriodicApproximation_of_powerOrbit_haar {β t : ℝ}
    (hβ : IsPisot β)
    (hHaar : HaarGeneric (torusPowerOrbit β t (pisotDegree β))) :
    ¬ MeanPeriodicApproximation (torusPowerOrbit β t (pisotDegree β)) := by
  intro happrox
  have hcancel := haarGeneric_torusPowerOrbit_add_meanPeriodic hβ hHaar
    (fun n => -torusPowerOrbit β t (pisotDegree β) n) happrox.neg
  have hzero : HaarGeneric (torusPowerOrbit β 0 (pisotDegree β)) := by
    have horbit : torusPowerOrbit β 0 (pisotDegree β) =
        (fun _ : ℕ => (0 : UnitAddTorus (Fin (pisotDegree β)))) := by
      funext n i
      simp [torusPowerOrbit]
    rw [horbit]
    simpa only [add_neg_cancel] using hcancel
  exact not_haarGeneric_zero_powerOrbit β (pisotDegree β)
    (pisotDegree_pos_of_isIntegral hβ.2.1) hzero

/-- The directly usable contrapositive for the additive necessity proof. -/
theorem not_haarGeneric_of_powerOrbit_meanPeriodic {β t : ℝ}
    (hβ : IsPisot β)
    (happrox : MeanPeriodicApproximation (torusPowerOrbit β t (pisotDegree β))) :
    ¬ HaarGeneric (torusPowerOrbit β t (pisotDegree β)) :=
  fun hHaar => not_meanPeriodicApproximation_of_powerOrbit_haar hβ hHaar happrox

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.not_haarGeneric_zero_powerOrbit
#print axioms LambertDigits.Pisot.Geometry.not_meanPeriodicApproximation_of_powerOrbit_haar
#print axioms LambertDigits.Pisot.Geometry.not_haarGeneric_of_powerOrbit_meanPeriodic
end
end Approximation_004

section Approximation_005

/-!
# Necessity in the additive Pisot criterion

The existing complete additive divisor decomposition supplies the signed
coefficients. Their actual Pisot orbit is periodically approximable when
the active-prime sum converges. The already established mean-perturbation
transfer then excludes Haar genericity. No entropy sufficiency is used.
-/

namespace LambertDigits.Pisot.Geometry

/-- The full divisor representation has no constant artifact: its coefficient
at one vanishes. The value of the arithmetic function at zero is irrelevant. -/
theorem betaSeries_eq_fullDivisorSum_additive (β : ℝ) {f : ℕ → ℤ}
    (hf : LambertDigits.Averages.IsArithmeticAdditive f) :
    betaSeries β f =
      betaSeries β (fullDivisorSum (LambertDigits.Averages.additiveDivisorCoefficients f)) := by
  rw [betaSeries_eq_tsum_succ, betaSeries_eq_tsum_succ]
  apply tsum_congr
  intro n
  rw [fullDivisorSum_eq_c1_add_lambertDivisorSum _ (by omega : n + 1 ≠ 0),
    LambertDigits.Averages.additiveDivisorCoefficients_eq_zero_of_lt_two f (by decide : 1 < 2),
    zero_add,
    LambertDigits.Averages.lambertDivisorSum_additiveDivisorCoefficients hf (by omega : n + 1 ≠ 0)]

/-- The necessary direction of Theorem on its literal consecutive-power
torus orbit, for every Pisot base including the integer ones.
-/
theorem activePrimeDivergence_of_powerOrbit_haar {β : ℝ} (hβ : IsPisot β)
    (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
    (hHaar : HaarGeneric
      (torusPowerOrbit β (betaSeries β f) (pisotDegree β))) :
    ActivePrimeDivergence f := by
  classical
  by_contra hdiv
  have hnot : ¬ LambertDigits.Averages.HasDivergentActivePrimes f :=
    fun h => hdiv ((active_prime_divergence_iff_preparation f).mpr h)
  change ¬ ¬ Summable (LambertDigits.Averages.activePrimeReciprocals f) at hnot
  have hsum := not_not.mp hnot
  obtain ⟨C, hC⟩ := hgrowth
  have htwo : |(f 2 : ℝ)| ≤ C := by
    simpa only [pow_one, Nat.cast_one, mul_one] using hC 2 1 Nat.prime_two le_rfl
  have hC0 : 0 ≤ C := (abs_nonneg _).trans htwo
  have hc := LambertDigits.Averages.summable_additiveDivisorCoefficients hC0 hC hsum
  have happrox := meanPeriodicApproximation_fullDivisorSum hβ hc
  rw [← betaSeries_eq_fullDivisorSum_additive β hf] at happrox
  exact not_meanPeriodicApproximation_of_powerOrbit_haar hβ hHaar happrox

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.betaSeries_eq_fullDivisorSum_additive
#print axioms LambertDigits.Pisot.Geometry.activePrimeDivergence_of_powerOrbit_haar
end Approximation_005

section Approximation_006

/-!
# Removing the higher prime-power increments

This is the actual orbit equivalence between an additive function and its
strongly additive prime part. The signed divisor coefficients and their
weighted summability are the previously proved ones. No arithmetic
additivity of a general thin perturbation is used by the transport theorem.
-/

namespace LambertDigits.Pisot.Geometry

/-- The signed prime-power remainder itself has the paper's mean-periodic
Pisot orbit, in every Pisot base including degree one. -/
theorem meanPeriodicApproximation_primePowerRemainder {β : ℝ}
    (hβ : IsPisot β) {f : ℕ → ℤ}
    (hf : LambertDigits.Averages.IsArithmeticAdditive f) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : LambertDigits.Averages.PrimePowerBound f C) :
    MeanPeriodicApproximation
      (torusPowerOrbit β (betaSeries β (primePowerRemainder f)) (pisotDegree β)) := by
  have hseries : betaSeries β (primePowerRemainder f) =
      betaSeries β (fullDivisorSum (primePowerRemainderCoefficients f)) :=
    betaSeries_eq_fullDivisorSum_additive β (primePowerRemainder_isArithmeticAdditive hf)
  rw [hseries]
  exact meanPeriodicApproximation_fullDivisorSum hβ
    (summable_primePowerRemainderCoefficients hC0 hC)

/-- The prime-power removal step of Theorem, as an exact equivalence
for the actual consecutive-power torus orbits.
-/
theorem haarGeneric_additive_iff_stronglyAdditive {β : ℝ}
    (hβ : IsPisot β) {f : ℕ → ℤ}
    (hf : LambertDigits.Averages.IsArithmeticAdditive f) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : LambertDigits.Averages.PrimePowerBound f C) :
    HaarGeneric (torusPowerOrbit β (betaSeries β f) (pisotDegree β)) ↔
      HaarGeneric (torusPowerOrbit β
        (betaSeries β (LambertDigits.Averages.stronglyAdditiveCompanion f)) (pisotDegree β)) := by
  have hF := hasSum_betaSeries_of_primePowerBound hβ.1
    (LambertDigits.Averages.stronglyAdditiveCompanion_isArithmeticAdditive f)
    (LambertDigits.Averages.stronglyAdditiveCompanion_primePowerBound hC0 hC)
  have he := hasSum_betaSeries_of_primePowerBound hβ.1
    (primePowerRemainder_isArithmeticAdditive hf)
    (primePowerRemainder_primePowerBound hC0 hC)
  have hcoef : (fun n => LambertDigits.Averages.stronglyAdditiveCompanion f n +
      primePowerRemainder f n) = f := by
    funext n
    dsimp only [primePowerRemainder]
    ring
  have hseries := betaSeries_add hF.summable he.summable
  rw [hcoef] at hseries
  rw [hseries]
  exact haarGeneric_torusPowerOrbit_add_iff hβ
    (meanPeriodicApproximation_primePowerRemainder hβ hf hC0 hC)

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.meanPeriodicApproximation_primePowerRemainder
#print axioms LambertDigits.Pisot.Geometry.haarGeneric_additive_iff_stronglyAdditive
end Approximation_006

section Approximation_007

/-!
# Exponential decay of the concrete stable Pisot kernel

The kernel is the already defined finite sum of the other embeddings.
The empty set of other embeddings is included by starting the finite
maximum at `1 / 2`. No global spectral projection is asserted.
-/

noncomputable section

open Finset

namespace LambertDigits.Pisot.Geometry

private theorem exists_uniform_contraction_bound {ι : Type*}
    (s : Finset ι) (r : ι → ℝ) :
    (∀ i ∈ s, r i < 1) →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ i ∈ s, r i ≤ ρ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro _
      refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      simp
  | @insert a s ha ih =>
      intro hr
      obtain ⟨ρ, hρ0, hρ1, hρ⟩ := ih (fun i hi => hr i (mem_insert_of_mem hi))
      refine ⟨max ρ (r a), lt_of_lt_of_le hρ0 (le_max_left _ _),
        max_lt_iff.mpr ⟨hρ1, hr a (mem_insert_self _ _)⟩, ?_⟩
      intro i hi
      rcases mem_insert.mp hi with hia | his
      · subst i
        exact le_max_right _ _
      · exact (hρ i his).trans (le_max_left _ _)

/-- The actual stable kernel has a geometric norm bound. The constants
depend only on the fixed Pisot number, and the degree-one case is included. -/
theorem pisotStableSums_exponential_decay {β : ℝ} (hβ : IsPisot β) :
    ∃ C : ℝ, 0 < C ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ m : ℕ, ‖pisotStableSums hβ m‖ ≤ C * ρ ^ m := by
  classical
  let s := pisotOtherEmbeddings hβ
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ :=
    exists_uniform_contraction_bound s (fun σ => ‖σ (pisotGenerator β)‖)
      (fun σ hσ => pisot_embedding_strict_contraction hβ σ
        ((mem_pisotOtherEmbeddings hβ σ).mp hσ))
  refine ⟨(s.card : ℝ) + 1, by positivity, ρ, hρ0, hρ1, ?_⟩
  intro m
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change |(∑ σ ∈ s, (σ (pisotGenerator β)) ^ (m + i.val)).re| ≤
    ((s.card : ℝ) + 1) * ρ ^ m
  calc
    _ ≤ ‖∑ σ ∈ s, (σ (pisotGenerator β)) ^ (m + i.val)‖ :=
      Complex.abs_re_le_norm _
    _ ≤ ∑ σ ∈ s, ‖(σ (pisotGenerator β)) ^ (m + i.val)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _σ ∈ s, ρ ^ m := by
      apply Finset.sum_le_sum
      intro σ hσ
      rw [norm_pow, pow_add]
      have hσ1 : ‖σ (pisotGenerator β)‖ ≤ 1 :=
        (hρ σ hσ).trans hρ1.le
      calc
        _ ≤ ‖σ (pisotGenerator β)‖ ^ m * 1 :=
          mul_le_mul_of_nonneg_left
            (pow_le_one₀ (norm_nonneg _) hσ1) (pow_nonneg (norm_nonneg _) _)
        _ ≤ ρ ^ m := by
          simpa only [mul_one] using
            pow_le_pow_left₀ (norm_nonneg _) (hρ σ hσ) m
    _ = (s.card : ℝ) * ρ ^ m := by simp
    _ ≤ ((s.card : ℝ) + 1) * ρ ^ m :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hρ0.le _)

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.pisotStableSums_exponential_decay
end
end Approximation_007
