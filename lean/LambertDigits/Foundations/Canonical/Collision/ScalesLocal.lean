import LambertDigits.Foundations.Canonical.Collision.ScalesBasis

/-! # Local integrability of the actual collision statistics

The inherited statements use Bochner integrals. Before converting them to
the extended nonnegative window hypothesis of Lemma, their actual
local integrability is established here. No zero value of a nonintegrable
Bochner integral is used.
-/
noncomputable section
open Filter Finset MeasureTheory Set
open scoped BigOperators Topology Classical ENNReal
namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

private theorem filtered_source_pairs_le (a b : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    (((Finset.Ioc a b) ×ˢ (Finset.Ioc a b)).filter P).card ≤ b * b := by
  calc
    _ ≤ ((Finset.Ioc a b) ×ˢ (Finset.Ioc a b)).card := Finset.card_filter_le _ _
    _ = (b - a) * (b - a) := by rw [Finset.card_product, Nat.card_Ioc]
    _ ≤ b * b := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)

private theorem count_div_le_four_mul {N : ℕ} {u : ℝ} (hu : 0 < u)
    (hN : N ≤ ⌊2 * u⌋₊ * ⌊2 * u⌋₊) : (N : ℝ) / u ≤ 4 * u := by
  have hcast : (N : ℝ) ≤ (⌊2 * u⌋₊ : ℝ) * ⌊2 * u⌋₊ := by exact_mod_cast hN
  have hf : (⌊2 * u⌋₊ : ℝ) ≤ 2 * u := Nat.floor_le (by positivity)
  have hsq := mul_le_mul hf hf (Nat.cast_nonneg _) (by positivity : (0 : ℝ) ≤ 2 * u)
  apply (div_le_iff₀ hu).mpr
  nlinarith

theorem Cminus_le_four_mul {u : ℝ} (hu : 0 < u) : LambertDigits.Arithmetic.Model.Cminus u ≤ 4 * u := by
  apply count_div_le_four_mul hu
  unfold LambertDigits.Arithmetic.Model.intervalCollisionCountMinus LambertDigits.Arithmetic.Model.collisionPairsMinus
  exact filtered_source_pairs_le ⌊u⌋₊ ⌊2 * u⌋₊
    (fun p => p.1 < p.2 ∧ LambertDigits.Arithmetic.Model.hMinus p.1 = LambertDigits.Arithmetic.Model.hMinus p.2)

theorem Cplus_le_four_mul {u : ℝ} (hu : 0 < u) : LambertDigits.Arithmetic.Model.Cplus u ≤ 4 * u := by
  apply count_div_le_four_mul hu
  unfold LambertDigits.Arithmetic.Model.intervalCollisionCount LambertDigits.Arithmetic.Model.collisionPairs
  exact filtered_source_pairs_le ⌊u⌋₊ ⌊2 * u⌋₊
    (fun p => p.1 < p.2 ∧ LambertDigits.Arithmetic.Model.hPlus p.1 = LambertDigits.Arithmetic.Model.hPlus p.2)

theorem Ctau_nonneg (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ LambertDigits.Sieve.Shared.Ctau R γ u := by
  unfold LambertDigits.Sieve.Shared.Ctau
  positivity

theorem Ctau_le_four_mul (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) {u : ℝ} (hu : 0 < u) :
    LambertDigits.Sieve.Shared.Ctau R γ u ≤ 4 * u := by
  apply count_div_le_four_mul hu
  unfold LambertDigits.Sieve.Shared.tauCollisionPairs
  exact filtered_source_pairs_le ⌊u⌋₊ ⌊2 * u⌋₊
    (fun p => p.1 < p.2 ∧ LambertDigits.Digits.Laws.hTau p.1 = LambertDigits.Digits.Laws.hTau p.2 ∧
      LambertDigits.Digits.Laws.markU p.1 % 2 ^ R = γ.val.val ∧ LambertDigits.Digits.Laws.markU p.2 % 2 ^ R = γ.val.val)

private theorem abs_collision_sub_bound {c u b v : ℝ} (hc : 0 ≤ c)
    (hcu : c ≤ 4 * u) (hub : u ≤ b) : |c - v| ≤ 4 * b + |v| := by
  calc
    |c - v| ≤ |c| + |v| := abs_sub _ _
    _ = c + |v| := by rw [abs_of_nonneg hc]
    _ ≤ 4 * b + |v| := by linarith

theorem absolute_minus_local_bound {a b u : ℝ} (ha : 1 ≤ a) (hu : u ∈ Set.Icc a b) :
    |absoluteMinus u| ≤ 4 * max b 0 + 1 / 2 := by
  have hu0 : 0 < u := by linarith [hu.1]
  rw [abs_of_nonneg (absolute_minus_nonneg _)]
  have hb := abs_collision_sub_bound (LambertDigits.Arithmetic.Model.Cminus_nonneg hu0.le)
    (Cminus_le_four_mul hu0) (hu.2.trans (le_max_left b 0)) (v := (1 / 2 : ℝ))
  simpa [absoluteMinus] using hb

theorem absolute_plus_local_bound {a b u : ℝ} (ha : 1 ≤ a) (hu : u ∈ Set.Icc a b) :
    |absolutePlus u| ≤ 4 * max b 0 + 1 / 2 := by
  have hu0 : 0 < u := by linarith [hu.1]
  rw [abs_of_nonneg (absolute_plus_nonneg _)]
  have hb := abs_collision_sub_bound (LambertDigits.Arithmetic.Model.Cplus_nonneg hu0.le)
    (Cplus_le_four_mul hu0) (hu.2.trans (le_max_left b 0)) (v := (1 / 2 : ℝ))
  simpa [absolutePlus] using hb

theorem absolute_tau_local_bound (π : LambertDigits.Digits.Laws.MarkDensity) (R : ℕ)
    {a b u : ℝ} (ha : 1 ≤ a) (hu : u ∈ Set.Icc a b) :
    |absoluteTau π R u| ≤
      ∑ γ : LambertDigits.Digits.Laws.OddResidue R, (4 * max b 0 + |(π R γ) ^ 2 / 2|) := by
  have hu0 : 0 < u := by linarith [hu.1]
  rw [abs_of_nonneg (absolute_tau_nonneg _ _ _)]
  apply Finset.sum_le_sum
  intro γ hγ
  exact abs_collision_sub_bound (Ctau_nonneg R γ hu0.le)
    (Ctau_le_four_mul R γ hu0) (hu.2.trans (le_max_left b 0))

/-- Local boundedness on the relevant interval suffices; no global
boundedness of the collision counts is assumed. -/
theorem weighted_integrable_on_of_local_bound {G : ℝ → ℝ} (hG : Measurable G)
    {a b C : ℝ} (ha : 1 ≤ a) (hC : 0 ≤ C)
    (hb : ∀ u ∈ Set.Icc a b, |G u| ≤ C) :
    IntegrableOn (fun u => G u / u) (Set.Icc a b) := by
  have hi : Integrable (fun _u : ℝ => C) (volume.restrict (Set.Icc a b)) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  refine hi.mono' (hG.div measurable_id).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hu1 : 1 ≤ u := ha.trans hu.1
  have hu0 : 0 < u := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hu0, div_le_iff₀ hu0]
  exact (hb u hu).trans (by nlinarith [mul_nonneg hC (sub_nonneg.mpr hu1)])

theorem absolute_minus_integrable {a b : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun u => absoluteMinus u / u) (Set.Icc a b) :=
  weighted_integrable_on_of_local_bound measurable_absolute_minus ha
    (by positivity : 0 ≤ 4 * max b 0 + 1 / 2) (fun _ => absolute_minus_local_bound ha)

theorem absolute_plus_integrable {a b : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun u => absolutePlus u / u) (Set.Icc a b) :=
  weighted_integrable_on_of_local_bound measurable_absolute_plus ha
    (by positivity : 0 ≤ 4 * max b 0 + 1 / 2) (fun _ => absolute_plus_local_bound ha)

theorem absolute_tau_integrable (π : LambertDigits.Digits.Laws.MarkDensity) (R : ℕ)
    {a b : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun u => absoluteTau π R u / u) (Set.Icc a b) :=
  weighted_integrable_on_of_local_bound (measurable_absolute_tau π R) ha
    (Finset.sum_nonneg (fun _ _ => by positivity)) (fun _ => absolute_tau_local_bound π R ha)

/-- The nonnegative logarithmic square-root-window mean. -/
def rootWindowMean (G : ℝ → ℝ) (X : ℝ) : ℝ≥0∞ :=
  (∫⁻ u in Set.Ioc (Real.sqrt X) X, ENNReal.ofReal (G u) ∂LambertDigits.Probability.logScalesMass) /
    ENNReal.ofReal (Real.log X)

/-- Conversion from the real paper integral to the nonnegative integral
is exact for errors that are actually locally integrable. -/
theorem root_window_mean_eq_of_real {G : ℝ → ℝ} (hG : Measurable G)
    (hG0 : ∀ u, 0 ≤ G u) {X : ℝ} (hX : 1 < X)
    (hi : IntegrableOn (fun u => G u / u) (Set.Icc (Real.sqrt X) X)) :
    rootWindowMean G X =
      ENNReal.ofReal ((∫ u in Set.Icc (Real.sqrt X) X, G u / u) / Real.log X) := by
  unfold rootWindowMean
  rw [LambertDigits.Probability.log_scales_mass_lintegral_volume hG hG0 measurableSet_Ioc,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hnn : ∀ᵐ u ∂volume.restrict (Set.Icc (Real.sqrt X) X), 0 ≤ G u / u := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact div_nonneg (hG0 u) ((Real.sqrt_nonneg X).trans hu.1)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn,
    ← ENNReal.ofReal_div_of_pos (Real.log_pos hX)]

/-- An actual real limit gives the extended limit, without a hidden
integrability requirement or any loss through `toReal`. -/
theorem root_window_mean_tendsto_of_real {G : ℝ → ℝ} (hG : Measurable G)
    (hG0 : ∀ u, 0 ≤ G u)
    (hi : ∀ a b : ℝ, 1 ≤ a → IntegrableOn (fun u => G u / u) (Set.Icc a b))
    (hlim : Tendsto (fun X : ℝ =>
      (∫ u in Set.Icc (Real.sqrt X) X, G u / u) / Real.log X) atTop (𝓝 0)) :
    Tendsto (rootWindowMean G) atTop (𝓝 0) := by
  have hh := ENNReal.tendsto_ofReal hlim
  simp only [ENNReal.ofReal_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  exact (root_window_mean_eq_of_real hG hG0 hX
    (hi _ _ (Real.one_le_sqrt.mpr hX.le))).symm

end LambertDigits.Collision
