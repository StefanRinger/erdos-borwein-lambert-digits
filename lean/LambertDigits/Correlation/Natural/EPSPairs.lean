import LambertDigits.Pairs.Logarithmic.BoundaryBounds
import LambertDigits.Pairs.Logarithmic.DyadicReconstruction
import LambertDigits.Correlation.Natural.DyadicMajorant

/-! # The cumulative EPS pair asymptotic from the local plus-collision limit

Source and cross-boundary counts come from `LambertDigits.Pairs.Logarithmic`. A linear majorant
for the cumulative pair count is derived directly from its local increment.
This statement needs neither a hitting or Poisson route nor an EPS-III import.
It already contains the complete pairwise conclusion.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Correlation.Natural

/-- Local source pairs and the explicit cross boundary give exactly
the increment of the cumulative unordered pair count. -/
theorem n2_increment_tendsto_from_cplus
    (hC : Tendsto LambertDigits.Arithmetic.Model.Cplus atTop (𝓝 (1 / 2))) :
    Tendsto (fun u : ℝ =>
      ((LambertDigits.Pairs.Logarithmic.N2 (2 * u) : ℝ) - (LambertDigits.Pairs.Logarithmic.N2 u : ℝ)) / u)
      atTop (𝓝 (1 / 2)) := by
  have hh := hC.add LambertDigits.Pairs.Logarithmic.Q_div_tendsto
  simp only [add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [LambertDigits.Pairs.Logarithmic.N2_increment_eq hu]
  field_simp [hu.ne']

/-- `N₂(x) ∼ x/2` from the collision limit at all real scales.
The required linear majorant is produced from that same local input. -/
theorem n2_tendsto_from_cplus
    (hC : Tendsto LambertDigits.Arithmetic.Model.Cplus atTop (𝓝 (1 / 2))) :
    Tendsto (fun x : ℝ => (LambertDigits.Pairs.Logarithmic.N2 x : ℝ) / x) atTop (𝓝 (1 / 2)) := by
  have hi := n2_increment_tendsto_from_cplus hC
  have hinc : ∀ᶠ u : ℝ in atTop,
      (LambertDigits.Pairs.Logarithmic.N2 (2 * u) : ℝ) - (LambertDigits.Pairs.Logarithmic.N2 u : ℝ) ≤ u := by
    filter_upwards [hi.eventually_lt_const (by norm_num : (1 / 2 : ℝ) < 1),
      eventually_gt_atTop (0 : ℝ)] with u hh hu
    have hb := (div_lt_iff₀ hu).mp hh
    simpa only [one_mul] using hb.le
  have hm : Monotone (fun x : ℝ => (LambertDigits.Pairs.Logarithmic.N2 x : ℝ)) := by
    intro x y hxy
    change (LambertDigits.Pairs.Logarithmic.N2 x : ℝ) ≤ (LambertDigits.Pairs.Logarithmic.N2 y : ℝ)
    exact_mod_cast LambertDigits.Pairs.Logarithmic.N2_mono hxy
  obtain ⟨C, hCpos, x₀, _, hb⟩ :=
    linear_majorant_from_dyadic_increments _ hm hinc
  apply LambertDigits.Pairs.Logarithmic.dyadic_reconstruction (fun x : ℝ => (LambertDigits.Pairs.Logarithmic.N2 x : ℝ))
    le_rfl hCpos.le
  · filter_upwards [eventually_ge_atTop x₀] with x hx
    exact ⟨Nat.cast_nonneg _, hb x hx⟩
  · intro j
    exact hi.comp (tendsto_id.const_mul_atTop
      (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ (j + 1)))

#print axioms linear_majorant_from_dyadic_increments
#print axioms n2_increment_tendsto_from_cplus
#print axioms n2_tendsto_from_cplus

end LambertDigits.Correlation.Natural
