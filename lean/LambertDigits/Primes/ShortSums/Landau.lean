import LambertDigits.Primes.ShortSums.LandauCenter
import LambertDigits.Primes.ShortSums.Assumptions
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # The established generic local Landau lemma

No L-function, zero-free region, or literature assumption is used.
The absolute constant is explicitly 5.
-/

noncomputable section
open Complex Metric Set Filter
open scoped Topology

namespace LambertDigits.Primes.ShortSums

/-- Translation of the fully established center theorem. -/
theorem landau_local {f : ℂ → ℂ} {z₀ : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 1 ≤ M)
    (hf : DifferentiableOn ℂ f (ball z₀ R)) (h0 : f z₀ ≠ 0)
    (hbound : ∀ z ∈ ball z₀ R, ‖f z‖ ≤ Real.exp M * ‖f z₀‖)
    (hleft : ∀ z ∈ ball z₀ R, f z = 0 → z.re ≤ z₀.re) :
    negReLogDeriv f z₀ ≤ 5 * M / R ∧
      ∀ ρ ∈ ball z₀ (R / 4), f ρ = 0 → ρ.im = z₀.im → ρ.re < z₀.re →
        negReLogDeriv f z₀ ≤ 5 * M / R - 1 / (z₀.re - ρ.re) := by
  let F : ℂ → ℂ := fun z => f (z₀ + z)
  have hmap : MapsTo (fun z : ℂ => z₀ + z) (ball 0 R) (ball z₀ R) := by
    intro z hz
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hz
  have hF : DifferentiableOn ℂ F (ball 0 R) :=
    hf.comp (differentiableOn_id.const_add z₀) hmap
  have hF0 : F 0 ≠ 0 := by simpa only [F, add_zero] using h0
  have hFb : ∀ z ∈ ball 0 R, ‖F z‖ ≤ Real.exp M * ‖F 0‖ := by
    intro z hz
    simpa only [F, add_zero] using hbound (z₀ + z) (hmap hz)
  have hFl : ∀ z ∈ ball 0 R, F z = 0 → z.re ≤ 0 := by
    intro z hz hzero
    have hl := hleft (z₀ + z) (hmap hz) hzero
    simpa only [Complex.add_re, add_le_iff_nonpos_right] using hl
  obtain ⟨hb, hp⟩ := landau_in_zero_point hR hM hF hF0 hFb hFl
  have hlog : logDeriv F 0 = logDeriv f z₀ := by
    simp only [logDeriv, F, Pi.div_apply, deriv_comp_const_add, add_zero]
  have hneg : -(logDeriv F 0).re = negReLogDeriv f z₀ := by
    rw [hlog]
    rfl
  rw [hneg] at hb hp
  constructor
  · have hM0 : 0 ≤ M := (by norm_num : (0 : ℝ) ≤ 1).trans hM
    have hcoeff : 4 * M / R ≤ 5 * M / R := by gcongr; norm_num
    exact hb.trans hcoeff
  · intro ρ hρ hfρ him hre
    let d : ℝ := z₀.re - ρ.re
    have hd : 0 < d := sub_pos.mpr hre
    have heq : z₀ + (-(d : ℂ)) = ρ := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, d]
        ring
      · simpa only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero,
          add_zero] using him.symm
    have hnorm : ‖ρ - z₀‖ = d := by
      rw [← heq]
      simp only [add_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hd]
    have hdr : d < R / 4 := by
      simpa only [mem_ball, dist_eq_norm, hnorm] using hρ
    exact hp d hd hdr (by simpa only [F, heq] using hfρ)

/-- The bound with constant 5. -/
theorem local_landau_lemma : localLandauLemma := by
  refine ⟨5, by norm_num, ?_⟩
  intro f z₀ R M hR hM hf h0 hbound hleft
  exact landau_local hR hM hf h0 hbound hleft

#print axioms landau_local
#print axioms local_landau_lemma

end LambertDigits.Primes.ShortSums
