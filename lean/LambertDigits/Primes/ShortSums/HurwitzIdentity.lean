import LambertDigits.Primes.ShortSums.HurwitzSeries
import Mathlib.NumberTheory.LSeries.HurwitzZeta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex

/-! # Identifying the holomorphic error series with Mathlib’s Hurwitz function -/

noncomputable section
open Complex Set Metric Filter Finset
open scoped Topology BigOperators

namespace LambertDigits.Primes.ShortSums

def hurwitzExtension (u : ℝ) (s : ℂ) : ℂ :=
  (u : ℂ) ^ (-s) - hurwitzRoot (1 + u) s + hurwitzErrorSeries u s

/-- Finite cells sum by telescoping the antiderivative. -/
theorem sum_hurwitz_error_term (u : ℝ) (s : ℂ) (M : ℕ) :
    (∑ n ∈ range M, hurwitzErrorTerm u n s) =
      (∑ n ∈ range M, (((n : ℝ) + 1 + u : ℝ) : ℂ) ^ (-s)) -
        hurwitzRoot ((M : ℝ) + 1 + u) s + hurwitzRoot (1 + u) s := by
  have hstep (n : ℕ) : hurwitzRoot ((n : ℝ) + 1 + u + 1) s =
      hurwitzRoot (((n + 1 : ℕ) : ℝ) + 1 + u) s := by
    congr 1
    push_cast
    ring
  simp_rw [hurwitzErrorTerm, hurwitzCellsError, hstep]
  rw [Finset.sum_sub_distrib,
    Finset.sum_range_sub (fun n => hurwitzRoot ((n : ℝ) + 1 + u) s) M]
  simp only [Nat.cast_zero, zero_add]
  ring

theorem tendsto_hurwitz_root_nat_at_top {u : ℝ} {s : ℂ}
    (hu : 0 ≤ u) (hs : 1 < s.re) :
    Tendsto (fun M : ℕ => hurwitzRoot ((M : ℝ) + 1 + u) s) atTop (𝓝 0) := by
  have hbase : Tendsto (fun M : ℕ => (M : ℝ) + 1 + u) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hreal := (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp hbase
  have hpow : Tendsto (fun M : ℕ => ((((M : ℝ) + 1 + u : ℝ) : ℂ) ^ (-s + 1)))
      atTop (𝓝 (0 : ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply hreal.congr'
    filter_upwards with M
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : 0 < (M : ℝ) + 1 + u)]
    simp only [Function.comp_apply, Complex.sub_re, Complex.add_re,
      Complex.neg_re, Complex.one_re, neg_sub, neg_add_eq_sub]
  simpa only [hurwitzRoot, zero_div] using hpow.div_const (-s + 1)

/-- To the right of one, the identity follows directly from the
convergent Dirichlet series, without assuming analytic continuation. -/
theorem hurwitz_extension_eq_of_one_lt_re {u : ℝ} {s : ℂ}
    (hu : 0 < u) (hu₁ : u ≤ 1) (hs : 1 < s.re) :
    hurwitzExtension u s = HurwitzZeta.hurwitzZeta (u : UnitAddCircle) s := by
  have hsre : 0 < s.re := by linarith
  have hsone : s ≠ 1 := by intro h; simpa [h] using hs
  have hfull : HasSum (fun n : ℕ => ((n : ℂ) + (u : ℂ)) ^ (-s))
      (HurwitzZeta.hurwitzZeta (u : UnitAddCircle) s) := by
    simpa only [Complex.cpow_neg, one_div] using
      HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (mem_Icc.mpr ⟨hu.le, hu₁⟩) hs
  have htail : HasSum (fun n : ℕ => (((n : ℝ) + 1 + u : ℝ) : ℂ) ^ (-s))
      (HurwitzZeta.hurwitzZeta (u : UnitAddCircle) s - (u : ℂ) ^ (-s)) := by
    simpa only [Finset.sum_range_one, Nat.cast_zero, zero_add, Nat.cast_add,
      Nat.cast_one, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
      using (hasSum_nat_add_iff' 1).mpr hfull
  have hsum := (summable_hurwitz_error_term hu.le hsre hsone).hasSum.tendsto_sum_nat
  have hlim := (htail.tendsto_sum_nat.sub (tendsto_hurwitz_root_nat_at_top hu.le hs)).add_const
    (hurwitzRoot (1 + u) s)
  have hlim' : Tendsto (fun M : ℕ => ∑ n ∈ range M, hurwitzErrorTerm u n s) atTop
      (𝓝 (HurwitzZeta.hurwitzZeta (u : UnitAddCircle) s - (u : ℂ) ^ (-s) +
        hurwitzRoot (1 + u) s)) := by
    simpa only [sum_hurwitz_error_term, sub_zero] using hlim
  have heq : hurwitzErrorSeries u s = HurwitzZeta.hurwitzZeta (u : UnitAddCircle) s -
      (u : ℂ) ^ (-s) + hurwitzRoot (1 + u) s := tendsto_nhds_unique hsum hlim'
  unfold hurwitzExtension
  rw [heq]
  ring

theorem differentiable_at_hurwitz_extension {u : ℝ} {s : ℂ}
    (hu : 0 < u) (hsre : 0 < s.re) (hs : s ≠ 1) :
    DifferentiableAt ℂ (hurwitzExtension u) s := by
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  exact (((differentiableAt_id.neg).const_cpow (Or.inl huC)).sub
    (differentiable_at_hurwitz_root_s (by linarith) hs)).add
      (differentiable_at_hurwitz_error_series hu.le hsre hs)

/-- The identity theorem extends the elementary cell formula from
`Re s>1` to each open half-plane with a prescribed sign of the imaginary part. -/
theorem hurwitz_extension_eq {u : ℝ} {s : ℂ}
    (hu : 0 < u) (hu₁ : u ≤ 1) (hsre : 0 < s.re) (hsim : s.im ≠ 0) :
    hurwitzExtension u s = HurwitzZeta.hurwitzZeta (u : UnitAddCircle) s := by
  let U : Set ℂ := {z | 0 < z.re} ∩ {z | 0 < s.im * z.im}
  have hlin : IsLinearMap ℝ (fun z : ℂ => s.im * z.im) :=
    ⟨by intro z w; simp only [Complex.add_im, mul_add],
      by intro c z; simp only [Complex.smul_im, smul_eq_mul]; ring⟩
  have hUconv : Convex ℝ U :=
    (convex_halfSpace_gt (IsLinearMap.mk Complex.add_re Complex.smul_re) 0).inter
      (convex_halfSpace_gt hlin 0)
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im))
  have hne (z : ℂ) (hz : z ∈ U) : z ≠ 1 := by
    intro heq
    have := hz.2
    simpa [heq] using this
  have hf : AnalyticOnNhd ℂ (hurwitzExtension u) U := by
    apply DifferentiableOn.analyticOnNhd _ hUopen
    intro z hz
    exact (differentiable_at_hurwitz_extension hu hz.1 (hne z hz)).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ (HurwitzZeta.hurwitzZeta (u : UnitAddCircle)) U := by
    apply DifferentiableOn.analyticOnNhd _ hUopen
    intro z hz
    exact (HurwitzZeta.differentiableAt_hurwitzZeta _ (hne z hz)).differentiableWithinAt
  let z₀ : ℂ := ⟨2, s.im⟩
  have h₀ : z₀ ∈ U := ⟨by norm_num [z₀], by exact mul_self_pos.mpr hsim⟩
  have heq : hurwitzExtension u =ᶠ[𝓝 z₀]
      HurwitzZeta.hurwitzZeta (u : UnitAddCircle) := by
    have hnb : {z : ℂ | 1 < z.re} ∈ 𝓝 z₀ :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num [z₀])
    filter_upwards [hnb] with z hz
    exact hurwitz_extension_eq_of_one_lt_re hu hu₁ hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hUconv.isPreconnected h₀ heq
    ⟨hsre, mul_self_pos.mpr hsim⟩

theorem sum_hurwitz_Icc_eq_range (u : ℝ) (s : ℂ) (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, ((n : ℂ) + (u : ℂ)) ^ (-s)) =
      ∑ n ∈ range M, ((((n : ℝ) + 1 + u : ℝ) : ℂ) ^ (-s)) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, add_comm 1]

/-- Exact truncation: the only infinite quantity is an absolutely
convergent error series; the visible main remainder is an antiderivative. -/
theorem hurwitz_truncation_exact {u : ℝ} {s : ℂ}
    (hu : 0 < u) (hu₁ : u ≤ 1) (hsre : 0 < s.re) (hsim : s.im ≠ 0) (M : ℕ) :
    HurwitzZeta.hurwitzZeta (u : UnitAddCircle) s - (u : ℂ) ^ (-s) -
      ∑ n ∈ Finset.Icc 1 M, ((n : ℂ) + (u : ℂ)) ^ (-s) =
        -hurwitzRoot ((M : ℝ) + 1 + u) s +
          ∑' n : ℕ, hurwitzErrorTerm u (n + M) s := by
  have hs : s ≠ 1 := by intro h; exact hsim (by simp [h])
  have hsplit := (summable_hurwitz_error_term hu.le hsre hs).sum_add_tsum_nat_add M
  rw [sum_hurwitz_error_term] at hsplit
  rw [← hurwitz_extension_eq hu hu₁ hsre hsim, hurwitzExtension,
    sum_hurwitz_Icc_eq_range]
  change _ = _ at hsplit
  unfold hurwitzErrorSeries
  linear_combination -hsplit

#print axioms sum_hurwitz_error_term
#print axioms hurwitz_extension_eq_of_one_lt_re
#print axioms hurwitz_extension_eq
#print axioms hurwitz_truncation_exact

end LambertDigits.Primes.ShortSums
