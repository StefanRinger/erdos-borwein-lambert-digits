import LambertDigits.Correlation.Scale.Contract
import LambertDigits.Correlation.Scale.PairLowerValue
import LambertDigits.Sieve.Endpoints
import LambertDigits.Probability.Coupling.FiniteContracts
import LambertDigits.Probability.Coupling.Budget
import LambertDigits.Probability.Coupling.Projection
import LambertDigits.Foundations.Canonical.Poisson_Hits.MomentsTauFirst
import LambertDigits.Foundations.Canonical.Poisson_Hits.MarksPairBound

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
open scoped Classical Topology

namespace LambertDigits.Correlation.Scale
set_option backward.isDefEq.respectTransparency false

/-- A lower bound for the mark sum at all scales, from the first moment and pair transfer. -/
theorem tau_lower_bound : tauLowerBound := by
  intro R hR ε hε
  let π := LambertDigits.Digits.Laws.elementaryMarkDensity
  let G : ℝ := TauArray.G R
  have hG : 0 < G := by
    change (0 : ℝ) < (TauArray.G R : ℝ)
    exact_mod_cast TauArray.G_pos R hR
  let a : ℝ := ∑ γ : LambertDigits.Digits.Laws.OddResidue R, (π R γ) ^ 2
  let F := fun Y => tauModelFamily Y R hR
  let j (Y : ℝ) : ℝ := (J Y (1 / 2) * TauArray.G R : ℕ)
  let i (Y : ℝ) : ℝ := I Y (1 / 2)
  let first (Y : ℝ) := (F Y).fTarget (fun _ => TauArray.target π R) / j Y
  let k (Y : ℝ) := (codegree Y : ℝ) * (F Y).Kbar / j Y
  let s (Y : ℝ) := (F Y).s2Star (I Y (1 / 2)) (mStar Y) (eta0 Y) / j Y
  let L (Y : ℝ) := 2 * first Y - a / G - s Y - 2 * (k Y + 2 * Real.sqrt (3 * (i Y / j Y) * k Y))
  let c (Y : ℝ) := 2 * (1 + 4 * (Q Y : ℝ) / N Y)
  let err (Y : ℝ) := G * collisionBoundaryMean Y (1 / 2)
  have hF : ∀ᶠ Y in atTop, isTauModel Y R hR (F Y) :=
    tau_model_family_eventually LambertDigits.Sieve.model_lemma26 R hR
  have hj : ∀ᶠ Y in atTop, 0 < j Y := minus_cell_incidence_pos.mono fun Y hY => by
    change (0 : ℝ) < ((J Y (1 / 2) * TauArray.G R : ℕ) : ℝ)
    exact_mod_cast Nat.mul_pos hY.1 (TauArray.G_pos R hR)
  have hi : ∀ᶠ Y in atTop, 0 < i Y := minus_cell_incidence_pos.mono fun Y hY => by
    change (0 : ℝ) < (I Y (1 / 2) : ℝ)
    exact_mod_cast hY.2
  have hratio : Tendsto (fun Y => i Y / j Y) atTop (𝓝 (1 / G)) := tau_incidence_cell_ratio R
  have hfirst : Tendsto first atTop (𝓝 (a / G)) := by
    have h := (tau_weighted_first_moment_sources R hR le_rfl F hF).mul hratio
    simp only [mul_one_div] at h
    apply h.congr'
    filter_upwards [hi] with Y hY
    change (F Y).fTarget (fun _ => TauArray.target π R) / i Y * (i Y / j Y) = _
    unfold first
    field_simp [hY.ne']
  have hk : Tendsto k atTop (𝓝 0) := by
    simpa only [k, j, arith_to_kernel_kbar] using tau_kernel_codegree_budget_tendsto
      LambertDigits.Probability.Coupling.core_budget_contract LambertDigits.Probability.Coupling.core_projection_contract R hR le_rfl F hF
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa only [s, j, arith_to_kernel_s2_star] using tau_kernel_s2_star_tendsto
      LambertDigits.Probability.Coupling.core_budget_contract LambertDigits.Probability.Coupling.core_projection_contract R hR le_rfl F hF
  have hL : Tendsto L atTop (𝓝 (a / G)) := by
    have hroot := (((hratio.const_mul 3).mul hk).sqrt)
    simp only [mul_zero, Real.sqrt_zero] at hroot
    have h := (((hfirst.const_mul 2).sub_const (a / G)).sub hs).sub
      ((hk.add (hroot.const_mul 2)).const_mul 2)
    have ha : 2 * (a / G) - a / G - 0 - 2 * (0 + 2 * 0) = a / G := by ring
    rw [ha] at h
    exact h
  have hc : Tendsto c atTop (𝓝 2) := by
    simpa only [c, mul_div_assoc, mul_zero, add_zero, mul_one] using
      (((Q_div_N_tendsto.const_mul 4).const_add 1).const_mul 2)
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa only [err, mul_zero] using collisionBoundaryMean_half_tendsto.const_mul G
  have hmodel : ∀ᶠ Y in atTop, L Y ≤ (F Y).Ptwo / j Y := by
    filter_upwards [tau_kernel_geometry_eventually R hR le_rfl F hF,
      tau_kernel_reference_eventually LambertDigits.Probability.Coupling.core_budget_contract
        LambertDigits.Probability.Coupling.core_projection_contract R hR le_rfl F hF,
      minus_reference_parameter_eventually, minus_cell_incidence_pos, hj] with Y hgeom href heta hJI hJ
    have hgeo : Geometry (F Y) (I Y (1 / 2)) (codegree Y) (mStar Y)
        (arrayMultiplicity Y (1 / 2) (goodClass Y)) :=
      ⟨hgeom.list, hgeom.sum, hgeom.single, hgeom.codegree, hgeom.c_pos⟩
    have hraw := LambertDigits.Probability.Coupling.core_collision_contract (F Y) _ _ _ _ hgeo
      (Nat.mul_pos hJI.1 (TauArray.G_pos R hR)) (eta0 Y) heta.1 heta.2.1
      (fun s i a => by simpa only [arith_to_kernel_reference_hits] using href s i a)
      1 (fun _ => TauArray.target π R) (fun _ a => ⟨TauArray.target_nonneg
        LambertDigits.Digits.Laws.elementaryMarkDensity_spec R hR a, TauArray.target_le_one
        LambertDigits.Digits.Laws.elementaryMarkDensity_spec R hR a⟩) 3 (by norm_num)
    have hQ : (F Y).qTarget (fun _ => TauArray.target π R) / j Y = a / G :=
      tau_q_target_normalized π R hJI.1 (F Y)
    have hsqrt : Real.sqrt ((codegree Y : ℝ) * 3 * i Y * (F Y).Kbar) / j Y =
        Real.sqrt (3 * (i Y / j Y) * k Y) := by
      calc
        _ = Real.sqrt (((codegree Y : ℝ) * 3 * i Y * (F Y).Kbar) / (j Y) ^ 2) := by
          rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hJ.le]
        _ = _ := by
          congr 1
          unfold k
          field_simp [hJ.ne']
    calc
      L Y = (2 * (F Y).fTarget (fun _ => TauArray.target π R) -
          (F Y).qTarget (fun _ => TauArray.target π R) -
          (F Y).s2Star (I Y (1 / 2)) (mStar Y) (eta0 Y) -
          2 * ((codegree Y : ℝ) * (F Y).Kbar +
            2 * Real.sqrt ((codegree Y : ℝ) * 3 * i Y * (F Y).Kbar))) / j Y := by
        unfold L first s
        rw [← hsqrt, ← hQ]
        unfold k
        ring
      _ ≤ (F Y).Ptwo / j Y := div_le_div_of_nonneg_right hraw hJ.le
  have htransfer : ∀ᶠ Y in atTop,
      L Y ≤ (c Y * ((∑ γ : LambertDigits.Digits.Laws.OddResidue R, LambertDigits.Poisson.Hits.tauCollisionMean R γ Y) +
        err Y) + tauPairError Y) * (i Y / j Y) := by
    filter_upwards [hmodel, tau_model_pair_transfer_eventually R hR le_rfl F hF,
      hi, hj] with Y hmodel hpair hI hJ
    have h := mul_le_mul_of_nonneg_right hpair (div_nonneg hI.le hJ.le)
    have heq : (F Y).Ptwo / i Y * (i Y / j Y) = (F Y).Ptwo / j Y := by field_simp [hI.ne']
    change (F Y).Ptwo / i Y * (i Y / j Y) ≤ _ at h
    rw [heq] at h
    exact hmodel.trans h
  have hlow := pair_lower_value_of_normalization
    (show 0 < 1 / G by positivity) (show 0 < (2 : ℝ) by norm_num)
    hL hratio hc tauPairError_tendsto herr htransfer hε
  rw [div_div_div_cancel_right₀ hG.ne', div_one] at hlow
  filter_upwards [hlow] with Y hY
  unfold tauDeviation tauTarget
  rw [← sum_div]
  change -ε ≤ (∑ γ : LambertDigits.Digits.Laws.OddResidue R, LambertDigits.Poisson.Hits.tauCollisionMean R γ Y) - a / 2
  linarith only [hY]

#check @tau_lower_bound
#print axioms tau_lower_bound
end LambertDigits.Correlation.Scale
