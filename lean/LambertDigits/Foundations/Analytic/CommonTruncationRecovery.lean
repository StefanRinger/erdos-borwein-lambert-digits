

import LambertDigits.Foundations.Analytic.CommonTruncationUniform
import LambertDigits.Normality.Divergence.PisotBilateral

noncomputable section
open Finset Filter MeasureTheory LambertDigits.Pisot.Transfer LambertDigits.Pisot.Geometry
open scoped Classical BigOperators Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:truncation (Lemma A.12), the original two-stage law,
with a harmless totalization only before its sample is nonempty. -/
def commonArithmeticSample (N : ℝ) (Q : ℕ) : LambertDigits.Averages.Sample ℕ :=
  if h : 0 < Q ∧ 2*(Q:ℝ) ≤ N then arithmeticSourceSample N Q h.1 h.2
  else LambertDigits.Averages.Sample.uniformOn {0} (by simp)

/-- Paper: lem:truncation (Lemma A.12), literal original support and weights. -/
theorem commonArithmeticSampleExact {N : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hQN : 2*(Q:ℝ) ≤ N) :
    (commonArithmeticSample N Q).s = LambertDigits.Arithmetic.Model.sample N ∧
    (commonArithmeticSample N Q).w = LambertDigits.Arithmetic.Model.pointMass N Q := by
  have h : 0 < Q ∧ 2*(Q:ℝ) ≤ N := ⟨hQ,hQN⟩
  simp only [commonArithmeticSample, dif_pos h, arithmeticSourceSample, and_self]

/-- Paper: lem:truncation (Lemma A.12), exactly the retained rows and times. -/
abbrev CommonCubeIndex (D ell : ℕ) := ↥(LambertDigits.Foundations.Entropy.dilations D) × Fin ell

/-- Paper: lem:truncation (Lemma A.12), labels of the genuinely common
truncated points at all outer times k<ell. -/
def commonTruncatedCubeArray {q : ℕ}
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ)) (β : ℝ) (u : ℕ → ℤ)
    (v w : Fin q → ℝ) (D ell H J : ℕ) (hJ : 0 < J)
    (θ : CubeTheta q J) (n : ℕ) (dk : CommonCubeIndex D ell) : Fin q → Fin J :=
  cubeLabel J hJ θ.val (torusQuotient ((E^dk.2.val)
    (bilateralTruncatedPoint β u v (fun j => (E^j) w)
      (LambertDigits.Arithmetic.Model.coverIndex dk.1.val n) (ell+H) H)))

/-- Paper: lem:truncation (Lemma A.12), labels of the full bilateral point. -/
def commonFullCubeArray {q : ℕ}
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ)) (β : ℝ) (u : ℕ → ℤ)
    (v w : Fin q → ℝ) (D ell J : ℕ) (hJ : 0 < J)
    (θ : CubeTheta q J) (n : ℕ) (dk : CommonCubeIndex D ell) : Fin q → Fin J :=
  cubeLabel J hJ θ.val (torusQuotient ((E^dk.2.val)
    (bilateralFullPoint β u v (fun j => (E^j) w)
      (LambertDigits.Arithmetic.Model.coverIndex dk.1.val n))))

/-- Paper: lem:truncation (Lemma A.12), the full labels are the original
matrix orbit labels, not a comparison orbit or an abstract name process. -/
theorem commonFullCubeArrayIsOrbit {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (σ : PisotSpectralData A β) (v : Fin q → ℤ) (u : ℕ → ℤ)
    (hpoly : ∃ C : ℝ, 0 < C ∧ ∃ e : ℕ,
      ∀ n : ℕ, 0 < n → |(u n:ℝ)| ≤ C*(n:ℝ)^e)
    (D ell J : ℕ) (hJ : 0 < J) (θ : CubeTheta q J) (n : ℕ)
    (dk : CommonCubeIndex D ell) :
    commonFullCubeArray (LambertDigits.Averages.MatrixCore.integerMatrixEquiv A hA.det_ne_zero)
      β u (expandingPart A β v)
      (σ.stableProjection (LambertDigits.Averages.MatrixCore.intVectorCast v))
      D ell J hJ θ n dk =
    cubeLabel J hJ θ.val (matrixOrbit A (matrixSeriesPoint A β v u)
      (LambertDigits.Arithmetic.Model.coverIndex dk.1.val n + dk.2.val)) := by
  obtain ⟨C,hC,e,hbound⟩ := hpoly
  have hs := LambertDigits.Normality.Divergence.hasSum_betaSeries_of_polynomial_bound hA.1 hbound
  unfold commonFullCubeArray
  apply congrArg (cubeLabel J hJ θ.val)
  rw [← LambertDigits.Pisot.Transfer.integerTorusEndomorphism_iterate_torusQuotient
    A hA.det_ne_zero, ← LambertDigits.Normality.Divergence.matrix_fullPoint_quotient hA σ v u hs]
  change (integerTorusEndomorphism A)^[dk.2.val]
      ((integerTorusEndomorphism A)^[LambertDigits.Arithmetic.Model.coverIndex dk.1.val n]
        (matrixSeriesPoint A β v u)) =
    (integerTorusEndomorphism A)^[LambertDigits.Arithmetic.Model.coverIndex dk.1.val n + dk.2.val]
      (matrixSeriesPoint A β v u)
  rw [← Function.iterate_add_apply, Nat.add_comm]

/-- Paper: lem:truncation (Lemma A.12), actual fractional moments at all
real scales imply both recovery directions for the actual common cut.
The sample modulus may be any Q with Q/N→0; Appendix uses `frameworkModulus D`.
The proof is valid for every H, hence also for the stated H=o(ell).
-/
theorem commonTruncationRecoveryAtRealScales {q : ℕ}
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ)) {β ρ η B : ℝ}
    (hβ : 1 < β) (hη : 0 < η) (hη1 : η ≤ 1) (hB : 0 ≤ B)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {v : Fin q → ℝ} (hv : E v = β • v) (w : Fin q → ℝ)
    (u : ℕ → ℤ)
    (hpoly : ∃ C : ℝ, 0 < C ∧ ∃ e : ℕ,
      ∀ n : ℕ, 0 < n → |(u n:ℝ)| ≤ C*(n:ℝ)^e)
    (hdecay : ∀ j, ‖(E^j) w‖ ≤ B*ρ^j)
    (D ell H Q : ℝ → ℕ) (A : ℝ → ℝ)
    (hD : Tendsto D atTop atTop)
    (hell : Tendsto (fun Y : ℝ => (ell Y:ℝ)/Y) atTop (𝓝 0))
    (hQ : ∀ Y, 0 < Q Y)
    (hmod : Tendsto (fun Y : ℝ => (Q Y:ℝ)/((D Y:ℝ)*Y)) atTop (𝓝 0))
    (hmoment : ∀ᶠ Y : ℝ in atTop,
      ∀ d ∈ LambertDigits.Foundations.Entropy.dilations (D Y), ∀ j : ℤ, |(j:ℝ)| ≤ (D Y:ℝ)*Y →
        (∑ n ∈ LambertDigits.Arithmetic.Model.sample ((D Y:ℝ)*Y),
          LambertDigits.Arithmetic.Model.pointMass ((D Y:ℝ)*Y) (Q Y) n *
          |zeroExtendedCoefficient (fun k => (u k:ℝ))
            ((LambertDigits.Arithmetic.Model.coverIndex d n:ℤ)+j)|^η) ≤ A Y)
    (hsmall : Tendsto (fun Y : ℝ => A Y *
      (β^(-η*(H Y:ℝ))+ρ^(η*(H Y:ℝ)))) atTop (𝓝 0))
    (J : ℕ) (hJ : 0 < J) :
    ∃ rate : ℝ → ℝ, Tendsto rate atTop (𝓝 0) ∧
      ∀ᶠ Y : ℝ in atTop,
        (∫ θ, LambertDigits.Foundations.Entropy.conditionalEntropyBit
          (LambertDigits.Foundations.Entropy.samplesMass (commonArithmeticSample ((D Y:ℝ)*Y) (Q Y)))
          (commonTruncatedCubeArray E β u v w (D Y) (ell Y) (H Y) J hJ θ)
          (commonFullCubeArray E β u v w (D Y) (ell Y) J hJ θ)
          ∂cubeThetaMeasure q J) ≤
          ((LambertDigits.Foundations.Entropy.dilations (D Y)).card:ℝ)*(ell Y:ℝ)*rate Y ∧
        (∫ θ, LambertDigits.Foundations.Entropy.conditionalEntropyBit
          (LambertDigits.Foundations.Entropy.samplesMass (commonArithmeticSample ((D Y:ℝ)*Y) (Q Y)))
          (commonFullCubeArray E β u v w (D Y) (ell Y) J hJ θ)
          (commonTruncatedCubeArray E β u v w (D Y) (ell Y) (H Y) J hJ θ)
          ∂cubeThetaMeasure q J) ≤
          ((LambertDigits.Foundations.Entropy.dilations (D Y)).card:ℝ)*(ell Y:ℝ)*rate Y := by
  obtain ⟨C,hC,e,hbound⟩ := hpoly
  let N := fun Y : ℝ => (D Y:ℝ)*Y
  have hNlim : Tendsto N atTop atTop := by
    apply tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [hD.eventually_ge_atTop 1, eventually_ge_atTop (0:ℝ)] with Y hDY hY
    dsimp [N]
    have hDr : (1:ℝ) ≤ D Y := by exact_mod_cast hDY
    nlinarith
  let err := fun Y : ℝ => commonTruncationConstant v β ρ η B * A Y *
      (β^(-η*(H Y:ℝ))+ρ^(η*(H Y:ℝ))) +
      commonTruncationFarError v β η (C+1) e (N Y)
  have herr : Tendsto err atTop (𝓝 0) := by
    have hh := (hsmall.const_mul (commonTruncationConstant v β ρ η B)).add
      ((commonTruncationFarErrorTendsto v hβ hη (C+1) e).comp hNlim)
    simpa only [err, Function.comp_def, mul_assoc, mul_zero, add_zero] using hh
  let rate := fun Y : ℝ => perturbationEntropyCost (J^q) ((J:ℝ)^η*err Y)
  have hε : Tendsto (fun Y : ℝ => (J:ℝ)^η*err Y) atTop (𝓝 0) := by
    simpa only [mul_zero] using herr.const_mul ((J:ℝ)^η)
  refine ⟨rate,(perturbationEntropyCost_tendsto_zero _).comp hε,?_⟩
  filter_upwards [hmoment,hD.eventually_ge_atTop 4,hNlim.eventually_ge_atTop 6,
    eventually_gt_atTop (0:ℝ),hell.eventually_le_const (by norm_num : (0:ℝ)<1),
    hmod.eventually_le_const (by norm_num : (0:ℝ)<1/2),
    hε.eventually_lt_const (by norm_num : (0:ℝ)<1/2)]
    with Y hm hDY hNY hY hellY hQY hεY
  have hDr : (4:ℝ) ≤ D Y := by exact_mod_cast hDY
  have hNpos : 0 < N Y := by linarith
  have hQN : 2*(Q Y:ℝ) ≤ N Y := by
    have hh := (div_le_iff₀ hNpos).mp hQY
    linarith
  have hellN : 2*(ell Y:ℝ) ≤ N Y := by
    have hle := (div_le_iff₀ hY).mp hellY
    dsimp [N]
    nlinarith
  have hdself : D Y ∈ LambertDigits.Foundations.Entropy.dilations (D Y) :=
    mem_Ioc.mpr ⟨Nat.div_lt_self (by omega) (by decide : 1 < (2:ℕ)), le_rfl⟩
  have hAY : 0 ≤ A Y := by
    have hh := hm (D Y) hdself 0 (by simpa using hNpos.le)
    exact (sum_nonneg (fun n hn => mul_nonneg
      (LambertDigits.Arithmetic.Model.point_mass_nonneg _ _ _) (Real.rpow_nonneg (abs_nonneg _) η))).trans hh
  let S := commonArithmeticSample (N Y) (Q Y)
  have hS := commonArithmeticSampleExact (hQ Y) hQN
  have hmax := commonTruncationRealSampleBound E hβ hη hη1 hC.le hAY hB
    hρ0 hρ1 hv w u hbound hNY hDY (hQ Y) hQN hellN hm hdecay (H Y)
  let x := fun n : ℕ => fun dk : CommonCubeIndex (D Y) (ell Y) =>
    (E^dk.2.val) (bilateralTruncatedPoint β u v (fun j => (E^j) w)
      (LambertDigits.Arithmetic.Model.coverIndex dk.1.val n) (ell Y+H Y) (H Y))
  let δ := fun n : ℕ => fun dk : CommonCubeIndex (D Y) (ell Y) =>
    (E^dk.2.val) (bilateralTruncationError β u v (fun j => (E^j) w)
      (LambertDigits.Arithmetic.Model.coverIndex dk.1.val n) (ell Y+H Y) (H Y))
  have hpoint (dk : CommonCubeIndex (D Y) (ell Y)) :
      (∑ n ∈ S.s,S.w n*(∑ i:Fin q,|δ n dk i|)^η) ≤ err Y := by
    rw [show S.s = LambertDigits.Arithmetic.Model.sample (N Y) from hS.1,
      show S.w = LambertDigits.Arithmetic.Model.pointMass (N Y) (Q Y) from hS.2]
    have hle := le_finiteRealMaximum
      ((LambertDigits.Foundations.Entropy.dilations (D Y)).product (range (ell Y)))
      (fun nk : ℕ × ℕ => ∑ n ∈ LambertDigits.Arithmetic.Model.sample (N Y),
        LambertDigits.Arithmetic.Model.pointMass (N Y) (Q Y) n *
          (∑ i : Fin q, |((E^nk.2) (bilateralTruncationError β u v
            (fun j => (E^j) w) (LambertDigits.Arithmetic.Model.coverIndex nk.1 n)
            (ell Y+H Y) (H Y))) i|)^η)
      (i := (dk.1.val,dk.2.val))
      (mem_product.mpr ⟨dk.1.property,mem_range.mpr dk.2.isLt⟩)
    exact hle.trans hmax
  have hh := cube_array_M3 J hJ S x δ hη.le hη1 hpoint hεY.le
  have heq (θ : CubeTheta q J) :
      (fun n dk => cubeLabel J hJ θ.val (torusQuotient (x n dk+δ n dk))) =
        commonFullCubeArray E β u v w (D Y) (ell Y) J hJ θ := by
    funext n dk
    apply congrArg (cubeLabel J hJ θ.val)
    apply congrArg torusQuotient
    exact (commonTruncationFullPoint E β u v w _ _ _ _).symm
  dsimp only at hh
  simp only [heq,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.cast_mul] at hh
  exact hh

end LambertDigits.Foundations.Analytic

#check @LambertDigits.Foundations.Analytic.commonArithmeticSampleExact
#print axioms LambertDigits.Foundations.Analytic.commonArithmeticSampleExact
#check @LambertDigits.Foundations.Analytic.commonFullCubeArrayIsOrbit
#print axioms LambertDigits.Foundations.Analytic.commonFullCubeArrayIsOrbit
#check @LambertDigits.Foundations.Analytic.commonTruncationRecoveryAtRealScales
#print axioms LambertDigits.Foundations.Analytic.commonTruncationRecoveryAtRealScales
