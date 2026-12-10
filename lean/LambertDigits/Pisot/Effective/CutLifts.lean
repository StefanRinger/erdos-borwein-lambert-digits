import LambertDigits.Rates.Pisot.FinitePartition
import Mathlib.Algebra.Algebra.Hom.Rat

/-! # Integral lifts of the cuts of the Pisot partition -/

noncomputable section
open Finset LambertDigits.Pisot.Geometry LambertDigits.Rates.Pisot
namespace LambertDigits.Pisot.Rates.Effective

variable {β : ℝ}

private theorem generator_root (σ : PisotField β →+* ℂ) :
    Polynomial.aeval (σ (pisotGenerator β)) (minpoly ℤ β) = 0 := by
  rw [← minpoly_pisotGenerator]
  exact minpoly.aeval_algHom ℤ (σ.toRatAlgHom.restrictScalars ℤ) (pisotGenerator β)

private theorem real_image (σ : PisotField β →+* ℂ) (he : σ (pisotGenerator β) = β)
    (u : PisotField β) : σ u = ((u : ℝ) : ℂ) := by
  have h : σ.toRatAlgHom = pisotRealEmbedding β := by
    apply IntermediateField.adjoin_algHom_ext ℚ
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact he
  exact DFunLike.congr_fun h u

variable (hβ : IsPisot β) {r j : ℝ} (hr : β ≤ r) (hj : 0 < j)
  (hgap : ∀ z : ℂ, Polynomial.aeval z (minpoly ℤ β) = 0 →
    z ≠ (β : ℂ) → 1 / j ≤ 1 - ‖z‖)

include hβ hr hj hgap

/-- The digit recurrence keeps the stable images in a fixed disk.
The real image stays in the unit interval. -/
private theorem endpoint_lift (n : ℕ) :
    ∃ u : PisotField β, (u : ℝ) = (betaMap β)^[n] 1 ∧ IsIntegral ℤ u ∧
      ∀ σ : PisotField β →+* ℂ, ‖σ u‖ ≤ 1 + r * j := by
  have hb := zero_lt_one.trans hβ.1
  have hr' := hb.trans_le hr
  have hR : 1 ≤ 1 + r * j := le_add_of_nonneg_right (mul_pos hr' hj).le
  induction n with
  | zero =>
      refine ⟨1, rfl, isIntegral_one, fun σ => ?_⟩
      rwa [map_one, norm_one]
  | succ n ih =>
      obtain ⟨u, hu, hi, hs⟩ := ih
      let d : ℤ := ⌊β * ((betaMap β)^[n] 1)⌋
      let v : PisotField β := pisotGenerator β * u - d
      have hv : (v : ℝ) = (betaMap β)^[n+1] 1 := by
        change (PisotField β).val (pisotGenerator β * u - d) = _
        rw [map_sub, map_mul, map_intCast, Function.iterate_succ_apply']
        change β * (u : ℝ) - (d : ℝ) = _
        rw [hu]
        rfl
      refine ⟨v, hv, ((isIntegral_pisotGenerator hβ).mul hi).sub (isIntegral_intCast _), ?_⟩
      intro σ
      by_cases he : σ (pisotGenerator β) = (β : ℂ)
      · have hm := betaMap_iterate_one_mem_Icc β (n+1)
        rw [real_image σ he v, hv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm.1]
        exact hm.2.trans hR
      have hg := hgap _ (generator_root σ) he
      have hc := (div_le_iff₀ hj).mp hg
      have h0 := (one_div_pos.mpr hj).le.trans hg
      have hm := betaMap_iterate_one_mem_Icc β n
      have hd : ‖(d : ℂ)‖ ≤ r := by
        have hn : 0 ≤ d := Int.floor_nonneg.mpr (mul_nonneg hb.le hm.1)
        rw [Complex.norm_intCast, abs_of_nonneg (Int.cast_nonneg hn)]
        exact (Int.floor_le _).trans ((mul_le_of_le_one_right hb.le hm.2).trans hr)
      unfold v
      rw [map_sub, map_mul, map_intCast]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      apply (add_le_add (mul_le_mul_of_nonneg_left (hs σ) (norm_nonneg _)) hd).trans
      linarith only [h0, mul_le_mul_of_nonneg_left hc hr'.le]

/-- Multiplication by the base clears the denominator at a digit
discontinuity and preserves integrality at an orbit point. -/
theorem cut_lift {x : ℝ} (hx : x ∈ (pisotPartition hβ).cuts) :
    ∃ u : PisotField β, (u : ℝ) = β * x ∧ IsIntegral ℤ u ∧
      ∀ σ : PisotField β →+* ℂ, ‖σ u‖ ≤ r * (1 + r * j) := by
  have hb := zero_lt_one.trans hβ.1
  have hr' := hb.trans_le hr
  rcases mem_insert.mp hx with rfl | hx
  · refine ⟨0, (mul_zero _).symm, isIntegral_zero, fun σ => ?_⟩
    rw [map_zero, norm_zero]
    positivity
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨n,rfl⟩ := (endpointOrbit_finite hβ).mem_toFinset.mp hx
    obtain ⟨u, hu, hi, hs⟩ := endpoint_lift hβ hr hj hgap n
    refine ⟨pisotGenerator β * u, ?_, (isIntegral_pisotGenerator hβ).mul hi, ?_⟩
    · change β * (u : ℝ) = _
      rw [hu]
    intro σ
    rw [map_mul, norm_mul]
    apply mul_le_mul _ (hs σ) (norm_nonneg _) hr'.le
    by_cases he : σ (pisotGenerator β) = (β : ℂ)
    · rwa [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb.le]
    exact (hβ.2.2 _ (generator_root σ) he).le.trans (hβ.1.le.trans hr)
  · obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    obtain ⟨hd₀, hd₁⟩ := mem_Icc.mp hd
    refine ⟨d, ?_, isIntegral_intCast _, fun σ => ?_⟩
    · change (PisotField β).val (d : PisotField β) = _
      rw [map_intCast, mul_div_cancel₀ _ hb.ne']
    rw [map_intCast, Complex.norm_intCast, abs_of_nonneg (Int.cast_nonneg hd₀)]
    exact ((Int.le_floor.mp hd₁).trans hr).trans
      (le_mul_of_one_le_right hr'.le (le_add_of_nonneg_right (mul_pos hr' hj).le))

end LambertDigits.Pisot.Rates.Effective
