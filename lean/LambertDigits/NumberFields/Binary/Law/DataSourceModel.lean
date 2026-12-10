import LambertDigits.NumberFields.Binary.Law.SourceBudget
import LambertDigits.NumberFields.Binary.Law.PrimeColors
import LambertDigits.NumberFields.Binary.Law.ColoredTwoShiftModel

/-! # The canonical weighted source for the actual local data

The union mass suffices for atom control: one of the finitely many
positive-weight colors has at least the average class mass.
-/
noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
open LambertDigits.Sieve.PrimeClasses
open LambertDigits.Additive.Model.TameModel
open scoped Classical BigOperators Topology
namespace LambertDigits.NumberFields.Binary.Law.DataSourceModel
variable {c t : ℕ} (d : PartiallyActiveData c t)
set_option backward.isDefEq.respectTransparency false

abbrev Coupling (C : ℕ) (Y : ℝ) (s : Fin (Q Y)) :=
  WeightedSourceModel.Coupling d.factors.P₀ d.factors.primeColor C Y s

abbrev budgetData {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling d C Y s) (mask : Fin (k C Y) → Prop) :=
  WeightedSourceModel.budgetData K Fin.val mask

def mean (Y : ℝ) : ℝ :=
  LambertDigits.NumberFields.Galois.ActiveSourceModel.mean d.factors.P₀ Y / (d.factors.maxMultiplier + 1)

def effectiveDensity : ℝ := d.factors.κ₀ / (d.factors.maxMultiplier + 1)

theorem effectiveDensity_pos : 0 < effectiveDensity d :=
  div_pos d.factors.κ₀_pos (by positivity)

theorem mean_eventually_lower : ∀ᶠ Y : ℝ in atTop,
    (effectiveDensity d / 2) * lambda Y ≤ mean d Y := by
  filter_upwards [LambertDigits.NumberFields.Galois.ActiveSourceModel.mean_eventually_lower
    d.factors.κ₀_pos d.factors.active_mertens] with Y hY
  have hh := div_le_div_of_nonneg_right hY
    (show (0 : ℝ) ≤ d.factors.maxMultiplier + 1 by positivity)
  convert hh using 1 <;> dsimp only [effectiveDensity, mean] <;> ring

abbrev reference (Y : ℝ) :=
  WeightedSourceModel.reference d.factors.P₀ d.factors.primeColor Fin.val Y

/-- A positive class with at least the average mass, chosen after the scale. -/
theorem exists_large_class {Y : ℝ} (hY : 2 ≤ mean d Y) :
    ∃ i : Fin (d.factors.maxMultiplier + 1), 0 < i.val ∧
      mean d Y ≤ coloredMeans (WeightedSourceModel.activePrimes d.factors.P₀ Y)
        d.factors.primeColor i := by
  let μ := coloredMeans (WeightedSourceModel.activePrimes d.factors.P₀ Y) d.factors.primeColor
  have hsum : (∑ _i : Fin (d.factors.maxMultiplier + 1), mean d Y) = ∑ i, μ i := by
    rw [sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    change (↑(d.factors.maxMultiplier + 1) : ℝ) * mean d Y = _
    dsimp only [μ]
    rw [colored_means_sum]
    unfold mean LambertDigits.NumberFields.Galois.ActiveSourceModel.mean
    push_cast
    field_simp
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le (univ_nonempty : (univ : Finset (Fin (d.factors.maxMultiplier + 1))).Nonempty) hsum.le
  refine ⟨i, ?_, hi⟩
  by_contra hn
  have hi0 : i.val = 0 := by omega
  have hzero : μ i = 0 := by
    unfold μ coloredMeans colorMean
    apply sum_eq_zero
    intro p _
    have hp : p.val ∈ d.factors.P₀ := (mem_filter.mp p.property).2
    have hpos := d.factors.primeColor_pos_iff p.val |>.mpr hp
    have hne : i ≠ d.factors.primeColor p.val := by
      intro heq
      have he := congrArg Fin.val heq
      omega
    simp only [hne, if_false]
  linarith

/-- The complete weighted source has vanishing maximal atom. -/
theorem reference_atom {Y : ℝ} (hY : 2 ≤ mean d Y) (n : ℕ) :
    (reference d Y).mass n ≤ 2 / sqrt (mean d Y) := by
  obtain ⟨i, hi, hmean⟩ := exists_large_class d hY
  have hb := WeightedCount.atom_le_two_div_sqrt Fin.val
    (coloredMeans (WeightedSourceModel.activePrimes d.factors.P₀ Y) d.factors.primeColor)
    (colored_means_nonneg _ _) i hi (hY.trans hmean) n
  exact hb.trans (div_le_div_of_nonneg_left (by norm_num)
    (sqrt_pos.mpr (by linarith)) (sqrt_le_sqrt hmean))

theorem mean_tendsto : Tendsto (mean d) atTop atTop := by
  exact (LambertDigits.NumberFields.Galois.ActiveSourceModel.mean_tendsto d.factors.κ₀_pos
    d.factors.active_mertens).atTop_div_const (by positivity)

theorem reference_atom_threshold {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ n : ℕ, (reference d Y).mass n ≤ ε := by
  have hlim : Tendsto (fun Y => 2 / sqrt (mean d Y)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (mean_tendsto d))
  filter_upwards [(mean_tendsto d).eventually_ge_atTop 2,
    hlim.eventually (ge_mem_nhds hε)] with Y hY hsmall
  intro n
  exact (reference_atom d hY n).trans hsmall

theorem budget_data_q_atom_le {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling d C Y s) (mask : Fin (k C Y) → Prop) (hY : 2 ≤ mean d Y)
    (i : Fin (k C Y)) (n : ℕ) :
    ((budgetData d K mask).q i).mass n ≤ 2 / sqrt (mean d Y) :=
  WeightedSourceModel.budget_data_q_atom_le K Fin.val mask (reference_atom d hY) i n

theorem budget_data_raw_ac {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling d C Y s) (mask : Fin (k C Y) → Prop) (x : Fin (k C Y) → ℕ)
    (hx : (budgetData d K mask).X.mass x ≠ 0) (i : Fin (k C Y)) :
    ((budgetData d K mask).q i).mass (x i) ≠ 0 :=
  WeightedSourceModel.budget_data_raw_ac K Fin.val mask x hx i

theorem budget_data_w_support {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling d C Y s) (mask : Fin (k C Y) → Prop) (i : Fin (k C Y)) (j : ℕ)
    (hj : WeightedSourceModel.cap (Fin.val : Fin (d.factors.maxMultiplier + 1) → ℕ) Y < j) :
    ((budgetData d K mask).W i).mass j = 0 :=
  WeightedSourceModel.budget_data_w_support K Fin.val mask i j hj

theorem budget_data_w_unread {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling d C Y s) (mask : Fin (k C Y) → Prop) (i : Fin (k C Y))
    (hi : ¬mask i) (j : ℕ) :
    ((budgetData d K mask).W i).mass j = if j = 0 then 1 else 0 :=
  WeightedSourceModel.budget_data_w_unread K Fin.val mask i hi j

#print axioms exists_large_class
#print axioms reference_atom_threshold
end LambertDigits.NumberFields.Binary.Law.DataSourceModel
