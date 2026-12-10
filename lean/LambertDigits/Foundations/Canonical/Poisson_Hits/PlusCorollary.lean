import LambertDigits.Foundations.Canonical.Poisson_Hits.PlusOneStep
import LambertDigits.Poisson.Hits.MomentsPoissonScales
import LambertDigits.Foundations.Canonical.Poisson_Hits.EndpointsPlus

/-! # Corollary: logarithmic densities of the representation counts

The one-dimensional special case of the joint plus law has the scalar
Poisson characteristic function. The established point-mass and
logarithmic transfer removes the fixed window shift and gives the limit
for all real endpoints X.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology

namespace LambertDigits.Poisson.Hits
set_option backward.isDefEq.respectTransparency false

/-- Heights with exactly k representations as n+ω(n) have logarithmic
density e⁻¹/k!. The only hypothesis of this analytic conclusion is the
full plus hit-count law on a logarithmically full set. -/
theorem corollary331_from_hit_law_plus_scales
    (h : hitLawPlusScales) (k : ℕ) :
    Tendsto (fun X : ℝ =>
      (∑ n ∈ Icc 1 ⌊X⌋₊,
        if LambertDigits.Arithmetic.Model.Hplus n = k then (1 : ℝ) / n else 0) / Real.log X)
      atTop (𝓝 (Real.exp (-1) / (Nat.factorial k : ℝ))) := by
  rcases h with ⟨Ys, hYs, htreffer⟩
  exact poisson_log_density_of_one_step_characteristic LambertDigits.Arithmetic.Model.Hplus hYs
    (hits_plus_one_step htreffer) k

/-- The same statement, formulated directly through the full source fiber;
Hplus agrees exactly with this cardinality. -/
theorem corollary331_sources_from_hit_law_plus_scales
    (h : hitLawPlusScales) (k : ℕ) :
    Tendsto (fun X : ℝ =>
      (∑ n ∈ Icc 1 ⌊X⌋₊,
        if (sourcesPlus n).card = k then (1 : ℝ) / n else 0) / Real.log X)
      atTop (𝓝 (Real.exp (-1) / (Nat.factorial k : ℝ))) := by
  exact (corollary331_from_hit_law_plus_scales h k).congr (fun _ => rfl)

/-- Special case with no representation. -/
theorem corollary331_zero (h : hitLawPlusScales) :
    Tendsto (fun X : ℝ =>
      (∑ n ∈ Icc 1 ⌊X⌋₊,
        if LambertDigits.Arithmetic.Model.Hplus n = 0 then (1 : ℝ) / n else 0) / Real.log X)
      atTop (𝓝 (Real.exp (-1))) := by
  simpa using corollary331_from_hit_law_plus_scales h 0

/-- Special case with exactly one representation. -/
theorem corollary331_one (h : hitLawPlusScales) :
    Tendsto (fun X : ℝ =>
      (∑ n ∈ Icc 1 ⌊X⌋₊,
        if LambertDigits.Arithmetic.Model.Hplus n = 1 then (1 : ℝ) / n else 0) / Real.log X)
      atTop (𝓝 (Real.exp (-1))) := by
  simpa using corollary331_from_hit_law_plus_scales h 1

/-- Total mass already follows from the zero Fourier test and the
existing logarithmic transfer. -/
theorem plus_log_total_mass_tendsto (h : hitLawPlusScales) :
    Tendsto (fun X : ℝ =>
      (∑ n ∈ Icc 1 ⌊X⌋₊, (1 : ℝ) / n) / Real.log X) atTop (𝓝 1) := by
  rcases h with ⟨Ys, hYs, ht⟩
  have hc : Tendsto (LambertDigits.Digits.Laws.scaleMean (fun _ => (1 : ℂ)))
      (atTop ⊓ 𝓟 Ys) (𝓝 1) := by
    simpa [LambertDigits.Digits.Laws.expI] using hits_plus_one_step ht 0
  have hr : Tendsto (LambertDigits.Digits.Laws.realScaleMean (fun _ => (1 : ℝ)))
      (atTop ⊓ 𝓟 Ys) (𝓝 1) := by
    have hre := (Complex.continuous_re.tendsto _).comp hc
    change Tendsto (fun Y : ℝ =>
      (∑ _n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (1 : ℝ)) / Y)
      (atTop ⊓ 𝓟 Ys) (𝓝 1)
    simpa [LambertDigits.Digits.Laws.realScaleMean, LambertDigits.Digits.Laws.scaleMean, Function.comp_def] using hre
  exact LambertDigits.Digits.Laws.scale_to_realLogMean (fun _ => (1 : ℝ))
    (C := 1) (by norm_num) (by intro n; norm_num) hYs hr

/-- Represented heights have logarithmic density 1−e⁻¹.
Only the finite complement of the zero-count fiber is used. -/
theorem corollary331_represented (h : hitLawPlusScales) :
    Tendsto (fun X : ℝ =>
      (∑ n ∈ Icc 1 ⌊X⌋₊,
        if 1 ≤ LambertDigits.Arithmetic.Model.Hplus n then (1 : ℝ) / n else 0) / Real.log X)
      atTop (𝓝 (1 - Real.exp (-1))) := by
  have he (n : ℕ) :
      (if 1 ≤ LambertDigits.Arithmetic.Model.Hplus n then (1 : ℝ) / n else 0) =
        1 / n - (if LambertDigits.Arithmetic.Model.Hplus n = 0 then (1 : ℝ) / n else 0) := by
    by_cases hz : LambertDigits.Arithmetic.Model.Hplus n = 0
    · simp [hz]
    · simp [hz, show 1 ≤ LambertDigits.Arithmetic.Model.Hplus n by omega]
  simpa only [he, sum_sub_distrib, sub_div] using
    (plus_log_total_mass_tendsto h).sub (corollary331_zero h)

/-- Heights with at least two representations have logarithmic density
1−2e⁻¹. Exactly two individual fibers are subtracted. -/
theorem corollary331_multiple (h : hitLawPlusScales) :
    Tendsto (fun X : ℝ =>
      (∑ n ∈ Icc 1 ⌊X⌋₊,
        if 2 ≤ LambertDigits.Arithmetic.Model.Hplus n then (1 : ℝ) / n else 0) / Real.log X)
      atTop (𝓝 (1 - 2 * Real.exp (-1))) := by
  have he (n : ℕ) :
      (if 2 ≤ LambertDigits.Arithmetic.Model.Hplus n then (1 : ℝ) / n else 0) =
        1 / n - (if LambertDigits.Arithmetic.Model.Hplus n = 0 then (1 : ℝ) / n else 0) -
          (if LambertDigits.Arithmetic.Model.Hplus n = 1 then (1 : ℝ) / n else 0) := by
    by_cases hz : LambertDigits.Arithmetic.Model.Hplus n = 0
    · simp [hz]
    · by_cases ho : LambertDigits.Arithmetic.Model.Hplus n = 1
      · simp [ho]
      · simp [hz, ho, show 2 ≤ LambertDigits.Arithmetic.Model.Hplus n by omega]
  have ht := ((plus_log_total_mass_tendsto h).sub (corollary331_zero h)).sub
    (corollary331_one h)
  have hr : 1 - Real.exp (-1) - Real.exp (-1) = 1 - 2 * Real.exp (-1) := by ring
  rw [hr] at ht
  simpa only [he, sum_sub_distrib, sub_div] using ht

/-- The five original LambertDigits.Arithmetic.Model inputs remain explicit in the theorem statement.
-/
theorem corollary331_from_excess
    (h26 : LambertDigits.Arithmetic.Model.modelLemma26)
    (hV : LambertDigits.Arithmetic.Model.kernelContractEmpty) (hK : LambertDigits.Arithmetic.Model.kernelContractCollision)
    (hB : LambertDigits.Arithmetic.Model.kernelContractBudget) (hP : LambertDigits.Arithmetic.Model.kernelContractProjection)
    (hEx : LambertDigits.Sieve.Shared.hasVanishingPlusExcess) (k : ℕ) :
    Tendsto (fun X : ℝ =>
      (∑ n ∈ Icc 1 ⌊X⌋₊,
        if LambertDigits.Arithmetic.Model.Hplus n = k then (1 : ℝ) / n else 0) / Real.log X)
      atTop (𝓝 (Real.exp (-1) / (Nat.factorial k : ℝ))) :=
  corollary331_from_hit_law_plus_scales
    (excess_plus_imp_hit_law_plus_scales h26 hV hK hB hP hEx) k

#print axioms corollary331_from_hit_law_plus_scales
#print axioms corollary331_sources_from_hit_law_plus_scales
#print axioms plus_log_total_mass_tendsto
#print axioms corollary331_represented
#print axioms corollary331_multiple
#print axioms corollary331_from_excess

end LambertDigits.Poisson.Hits
