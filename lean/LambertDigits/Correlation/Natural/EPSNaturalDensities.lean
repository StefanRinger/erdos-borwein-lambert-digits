import LambertDigits.Pairs.Logarithmic.BoundaryBounds
import LambertDigits.Pairs.Logarithmic.DyadicReconstruction
import LambertDigits.Arithmetic.Model.CollisionTransferRates
import LambertDigits.Arithmetic.Model.Globalization
import LambertDigits.Probability.Coupling.Budget
import LambertDigits.Probability.Coupling.Projection
import LambertDigits.Sieve.Endpoints
import LambertDigits.Foundations.Canonical.Poisson_Hits.JensenPlus
import LambertDigits.Foundations.Canonical.Poisson_Hits.Undilation
import LambertDigits.Foundations.Canonical.Poisson_Hits.PlusOneStep
import LambertDigits.Poisson.Hits.MomentsPoissonScales

/-! # All scales from the cumulative half constant

The sole assumption is the cumulative limit N2(x)/x -> 1/2.
Boundary comparison first gives the local limit Cplus(u) -> 1/2;
only then is the positive dilation excess estimated uniformly over the
finite word family. No local statement is inferred from the cumulative
lower bound alone.

The Jensen and dilation-removal argument preserves every prescribed scale
set, including Set.univ. Neither EPS-III nor a correlation import appears
in a theorem statement or proof term of this module. The model, budget and
projection inputs are established exports. Generic dyadic reconstruction
transfers the scale point masses to natural prefix densities.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Correlation.Natural.EPSDensities
open LambertDigits.Pairs.Logarithmic

/-- A local all-scale limit controls all arguments D(Y)Y/d simultaneously:
each is at least Y. The finite family may depend on Y. -/
theorem excess_plus_tendsto_of_cplus_tendsto
    (hC : Tendsto LambertDigits.Arithmetic.Model.Cplus atTop (𝓝 (1 / 2))) :
    Tendsto LambertDigits.Sieve.Shared.excessPlus atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact Eventually.of_forall (fun Y =>
      lt_of_lt_of_le ha (LambertDigits.Poisson.Hits.excess_plus_nonneg Y))
  · intro b hb
    have hsmall : ∀ᶠ u : ℝ in atTop, LambertDigits.Arithmetic.Model.Cplus u < 1 / 2 + b / 2 :=
      (tendsto_order.mp hC).2 _ (by linarith)
    obtain ⟨Y0, hY0⟩ := eventually_atTop.1 hsmall
    filter_upwards [eventually_ge_atTop (max 0 Y0)] with Y hY
    have hYpos : 0 ≤ Y := (le_max_left _ _).trans hY
    have hYY0 : Y0 ≤ Y := (le_max_right _ _).trans hY
    have hM : (LambertDigits.Arithmetic.Model.PaperArray.fullWords Y).Nonempty := by
      rw [← LambertDigits.Arithmetic.Model.PaperArray.words_half_eq_full]
      exact card_pos.mp (LambertDigits.Arithmetic.Model.PaperArray.M_pos Y
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num))
    have hMreal : (0 : ℝ) < (LambertDigits.Arithmetic.Model.PaperArray.fullWords Y).card := by
      exact_mod_cast hM.card_pos
    have hupper : LambertDigits.Sieve.Shared.excessPlus Y ≤ b / 2 := by
      unfold LambertDigits.Sieve.Shared.excessPlus
      apply (div_le_iff₀ hMreal).mpr
      calc
        (∑ d ∈ LambertDigits.Arithmetic.Model.PaperArray.fullWords Y,
            max 0 (LambertDigits.Arithmetic.Model.Cplus ((LambertDigits.Arithmetic.Model.PaperParameter.D Y : ℝ) * Y / d) -
              1 / 2)) ≤ ∑ _d ∈ LambertDigits.Arithmetic.Model.PaperArray.fullWords Y, b / 2 := by
          apply sum_le_sum
          intro d hd
          have hdhalf : d ∈ LambertDigits.Arithmetic.Model.PaperArray.words Y (1 / 2) := by
            simpa only [LambertDigits.Arithmetic.Model.PaperArray.words_half_eq_full] using hd
          have harg : Y ≤ (LambertDigits.Arithmetic.Model.PaperParameter.D Y : ℝ) * Y / d := by
            simpa only [LambertDigits.Arithmetic.Model.PaperParameter.N] using
              (LambertDigits.Arithmetic.Model.PaperArray.half_dilation_scale_bounds hYpos hdhalf).1
          apply max_le (by linarith)
          have h := hY0 _ (hYY0.trans harg)
          linarith
        _ = b / 2 * (LambertDigits.Arithmetic.Model.PaperArray.fullWords Y).card := by
          simp only [sum_const, nsmul_eq_mul]
          ring
    exact lt_of_le_of_lt hupper (by linarith)

/-- The cumulative half constant makes the full positive dilation excess
small at all scales. -/
theorem excess_plus_tendsto_of_n2_tendsto
    (hN : Tendsto (fun x : ℝ => (N2 x : ℝ) / x) atTop (𝓝 (1 / 2))) :
    Tendsto LambertDigits.Sieve.Shared.excessPlus atTop (𝓝 0) :=
  excess_plus_tendsto_of_cplus_tendsto (Cplus_tendsto_of_N2_tendsto hN)

/-- The reduced existing characteristic-function route on Set.univ.
The adapter uses only the model, budget and projection contracts
actually needed in the proof. -/
theorem hits_plus_all_scales_of_n2_tendsto
    (hN : Tendsto (fun x : ℝ => (N2 x : ℝ) / x) atTop (𝓝 (1 / 2))) :
    LambertDigits.Poisson.Hits.hitsPlusOn Set.univ := by
  have hEx : Tendsto LambertDigits.Sieve.Shared.excessPlus
      (atTop ⊓ 𝓟 (Set.univ : Set ℝ)) (𝓝 0) := by
    simpa using excess_plus_tendsto_of_n2_tendsto hN
  intro R hR theta
  exact LambertDigits.Poisson.Hits.undilation_on _
    (fun m => (LambertDigits.Poisson.Hits.norm_testPlus R theta m).le) Set.univ _
    (LambertDigits.Poisson.Hits.plus_dilation_error_tendsto LambertDigits.Sieve.model_lemma26
      LambertDigits.Probability.Coupling.core_budget_contract LambertDigits.Probability.Coupling.core_projection_contract
      inf_le_left hEx R (by omega) theta)

/-- The fixed window offset m+1 is removed with the existing shift lemma
before applying the scalar Poisson theorem. -/
theorem characteristic_plus_all_scales_of_n2_tendsto
    (hN : Tendsto (fun x : ℝ => (N2 x : ℝ) / x) atTop (𝓝 (1 / 2)))
    (theta : ℝ) :
    Tendsto (LambertDigits.Digits.Laws.scaleMean (fun m =>
      LambertDigits.Digits.Laws.expI (theta * (LambertDigits.Arithmetic.Model.Hplus m : ℝ)))) atTop
      (𝓝 (Complex.exp (LambertDigits.Digits.Laws.expI theta - 1))) := by
  have hshift : Tendsto (LambertDigits.Digits.Laws.scaleMean (fun m =>
      LambertDigits.Digits.Laws.expI (theta * (LambertDigits.Arithmetic.Model.Hplus (m + 1) : ℝ)))) atTop
      (𝓝 (Complex.exp (LambertDigits.Digits.Laws.expI theta - 1))) := by
    simpa using LambertDigits.Poisson.Hits.hits_plus_one_step
      (hits_plus_all_scales_of_n2_tendsto hN) theta
  exact LambertDigits.Poisson.Hits.scales_limit_of_shift _
    (fun m => (LambertDigits.Digits.Laws.norm_expI _).le) le_rfl 1 _ hshift

/-- N2(x)/x -> 1/2 gives Poisson frequencies on every dyadic interval,
for each fixed k and without exceptional scales. -/
theorem poisson_dyadic_all_scales_of_n2_tendsto
    (hN : Tendsto (fun x : ℝ => (N2 x : ℝ) / x) atTop (𝓝 (1 / 2)))
    (k : ℕ) :
    Tendsto (fun Y : ℝ =>
      (LambertDigits.Arithmetic.Model.dyadicCount (fun m => LambertDigits.Arithmetic.Model.Hplus m = k) Y : ℝ) / Y)
      atTop (𝓝 (poissonWeight k)) := by
  have h := LambertDigits.Poisson.Hits.poisson_point_mass_scales LambertDigits.Arithmetic.Model.Hplus le_rfl
    (characteristic_plus_all_scales_of_n2_tendsto hN) k
  apply h.congr'
  filter_upwards [] with Y
  unfold LambertDigits.Arithmetic.Model.dyadicCount LambertDigits.Digits.Laws.realScaleMean
  apply congrArg (fun z : ℝ => z / Y)
  rw [card_filter]
  simp only [Nat.cast_sum]
  apply sum_congr rfl
  intro n hn
  by_cases hnk : LambertDigits.Arithmetic.Model.Hplus n = k <;> simp [hnk]

/-- The trivial bound Sk(k,x) <= x pays for the remaining prefix remainder.
For each fixed k, convergence follows by the same all-scale route without
choosing an exceptional set. -/
theorem Sk_tendsto_of_N2_tendsto
    (hN : Tendsto (fun x : ℝ => (N2 x : ℝ) / x) atTop (𝓝 (1 / 2)))
    (k : ℕ) :
    Tendsto (fun x : ℝ => (Sk k x : ℝ) / x) atTop (𝓝 (poissonWeight k)) := by
  apply dyadic_reconstruction (fun x : ℝ => (Sk k x : ℝ))
    (l := atTop) (C := 1) (a := poissonWeight k) le_rfl (by norm_num)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact ⟨Nat.cast_nonneg _, by simpa only [one_mul] using Sk_le k hx⟩
  · intro j
    have hscale : Tendsto
        (fun x : ℝ => (1 / (2 : ℝ) ^ (j + 1)) * x) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    have h := (poisson_dyadic_all_scales_of_n2_tendsto hN k).comp hscale
    apply h.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hy : 0 ≤ (1 / (2 : ℝ) ^ (j + 1)) * x :=
      mul_nonneg (by positivity) hx
    have hsum : (Sk k ((1 / (2 : ℝ) ^ (j + 1)) * x) : ℝ) +
        (LambertDigits.Arithmetic.Model.dyadicCount (fun m => LambertDigits.Arithmetic.Model.Hplus m = k)
          ((1 / (2 : ℝ) ^ (j + 1)) * x) : ℝ) =
        (Sk k (2 * ((1 / (2 : ℝ) ^ (j + 1)) * x)) : ℝ) := by
      exact_mod_cast LambertDigits.Arithmetic.Model.prefixCount_add_dyadicCount
        (fun m => LambertDigits.Arithmetic.Model.Hplus m = k) ((1 / (2 : ℝ) ^ (j + 1)) * x) hy
    have hsub : (Sk k (2 * ((1 / (2 : ℝ) ^ (j + 1)) * x)) : ℝ) -
        (Sk k ((1 / (2 : ℝ) ^ (j + 1)) * x) : ℝ) =
        (LambertDigits.Arithmetic.Model.dyadicCount (fun m => LambertDigits.Arithmetic.Model.Hplus m = k)
          ((1 / (2 : ℝ) ^ (j + 1)) * x) : ℝ) := by
      linarith
    exact congrArg (fun z : ℝ => z / ((1 / (2 : ℝ) ^ (j + 1)) * x)) hsub.symm

/-- The singleton prefix and source boundary vanishing at every scale
give the required natural source density. -/
theorem N1_tendsto_of_N2_tendsto
    (hN : Tendsto (fun x : ℝ => (N2 x : ℝ) / x) atTop (𝓝 (1 / 2))) :
    Tendsto (fun x : ℝ => (N1 x : ℝ) / x) atTop (𝓝 (1 - Real.exp (-1))) := by
  apply N1_tendsto_of_singletons le_rfl
  simpa [poissonWeight] using Sk_tendsto_of_N2_tendsto hN 1

/-- The density supplement to Corollary written out explicitly.
Its sole assumption is the cumulative pair limit.
-/
theorem natural_densities_of_n2_tendsto
    (hN : Tendsto (fun x : ℝ => (N2 x : ℝ) / x) atTop (𝓝 (1 / 2))) :
    Tendsto (fun x : ℝ => (N1 x : ℝ) / x) atTop (𝓝 (1 - Real.exp (-1))) ∧
      ∀ k : ℕ, Tendsto (fun x : ℝ => (Sk k x : ℝ) / x) atTop
        (𝓝 (poissonWeight k)) :=
  ⟨N1_tendsto_of_N2_tendsto hN, Sk_tendsto_of_N2_tendsto hN⟩

theorem natural_asymptotics_of_n2_tendsto
    (hN : Tendsto (fun x : ℝ => (N2 x : ℝ) / x) atTop (𝓝 (1 / 2))) :
    asymptoticsOn atTop :=
  ⟨N1_tendsto_of_N2_tendsto hN, hN, Sk_tendsto_of_N2_tendsto hN⟩

#print axioms excess_plus_tendsto_of_cplus_tendsto
#print axioms excess_plus_tendsto_of_n2_tendsto
#print axioms hits_plus_all_scales_of_n2_tendsto
#print axioms characteristic_plus_all_scales_of_n2_tendsto
#print axioms poisson_dyadic_all_scales_of_n2_tendsto
#print axioms Sk_tendsto_of_N2_tendsto
#print axioms N1_tendsto_of_N2_tendsto
#print axioms natural_densities_of_n2_tendsto
#print axioms natural_asymptotics_of_n2_tendsto

end LambertDigits.Correlation.Natural.EPSDensities
