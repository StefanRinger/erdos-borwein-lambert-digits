import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.DyadicShortDeficit

/-!
# Growing actual long-word entropy implies ordinary normality

The long-word length tends to infinity but is sublinear in the sampling
scale. Fixed short words are extracted first, using the proved finite
subblock inequality. Only then is fixed-alphabet continuity used.
-/

open Finset Real Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.EntropyTransfer

noncomputable section

theorem dyadicEntropy_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (X : ℕ → α) (N : ℕ) : 0 ≤ dyadicEntropy X N := by
  unfold dyadicEntropy finiteEntropy
  exact sum_nonneg fun a _ => Real.negMulLog_nonneg
    (dyadicLaw_mem_Icc X N a).1 (dyadicLaw_mem_Icc X N a).2

theorem dyadicWordDeficit_le_one {B : ℕ} (hB : 2 ≤ B) (x : ℝ)
    (r N : ℕ) : dyadicWordDeficit (by omega : 0 < B) x r N ≤ 1 := by
  have hlog : 0 ≤ log (B : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega))
  have hnonneg := div_nonneg (dyadicEntropy_nonneg (orbitWord (by omega : 0 < B) r x) N)
    (mul_nonneg (Nat.cast_nonneg r) hlog)
  unfold dyadicWordDeficit
  linarith

/-- A vanishing normalized deficit is exactly maximal fixed-word entropy. -/
theorem tendsto_dyadicWordEntropy_of_deficit {B : ℕ} (hB : 2 ≤ B) (x : ℝ)
    {r : ℕ} (hr : 0 < r)
    (h : Tendsto (fun N => dyadicWordDeficit (by omega : 0 < B) x r N) atTop (𝓝 0)) :
    Tendsto (fun N => dyadicEntropy (orbitWord (by omega : 0 < B) r x) N)
      atTop (𝓝 ((r : ℝ)*log B)) := by
  have hlog : 0 < log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hcap : (r : ℝ)*log B ≠ 0 := (mul_pos (by exact_mod_cast hr) hlog).ne'
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hh := (hone.sub h).mul_const ((r : ℝ)*log B)
  simp only [sub_zero, one_mul] at hh
  apply hh.congr' (Eventually.of_forall fun N => ?_)
  unfold dyadicWordDeficit
  field_simp
  ring

/-- Full all-scale fixed-word deficits follow from growing genuine long words. -/
theorem fixed_deficit_tendsto_zero_of_longWords {B : ℕ} (hB : 2 ≤ B) (x : ℝ)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop)
    (hscale : Tendsto (fun N => (L N : ℝ)/(N : ℝ)) atTop (𝓝 0))
    (hlong : Tendsto (fun N => dyadicWordDeficit (by omega : 0 < B) x (L N) N)
      atTop (𝓝 0)) {r : ℕ} (hr : 0 < r) :
    Tendsto (fun N => dyadicWordDeficit (by omega : 0 < B) x r N) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hshort⟩ := exists_delta_dyadic_short_deficit hB x hr (ε := ε/3) (by positivity)
  have hscale' : Tendsto (fun N => 2*(L N : ℝ)/(N : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using hscale.const_mul 2
  have hrem : Tendsto (fun N => (r : ℝ)/(L N : ℝ)) atTop (𝓝 0) := by
    have hh := (tendsto_one_div_atTop_nhds_zero_nat.comp hL).const_mul (r : ℝ)
    simpa only [Function.comp_apply, mul_zero, mul_one_div] using hh
  filter_upwards [hL.eventually_ge_atTop r, eventually_gt_atTop (0 : ℕ),
    hscale'.eventually (gt_mem_nhds hδ),
    hrem.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε/3)),
    hlong.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε/3))]
      with N hrL hN hscaleN hremN hlongN
  have hh := hshort (L N) N hrL hN hscaleN.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dyadicWordDeficit_nonneg hB x hr N)]
  linarith

/-- Ordinary normality, with the original floor-word predicate unchanged. -/
theorem isNormal_of_dyadicLongWordEntropy {B : ℕ} (hB : 2 ≤ B) (x : ℝ)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop)
    (hscale : Tendsto (fun N => (L N : ℝ)/(N : ℝ)) atTop (𝓝 0))
    (hlong : Tendsto (fun N => dyadicWordDeficit (by omega : 0 < B) x (L N) N)
      atTop (𝓝 0)) : BinaryObstruction.IsNormal B x := by
  apply isNormal_of_dyadicWordEntropy (by omega : 0 < B) x
  intro r hr
  exact tendsto_dyadicWordEntropy_of_deficit hB x hr
    (fixed_deficit_tendsto_zero_of_longWords hB x L hL hscale hlong hr)

end
end LambertDigits.Digits.Foundation.EntropyTransfer
