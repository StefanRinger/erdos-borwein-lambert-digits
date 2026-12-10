import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Finite adaptive pivots and uniform vanishing errors

The pivot may depend on the scale. No fixed-pivot lower bound is inferred.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology

namespace LambertDigits.MultiValue.Model

variable {ι α : Type*}

/-- A class of maximal mass in a nonempty finite set.
-/
def massPivot (classes : Finset ι) (hne : classes.Nonempty) (mass : ι → ℝ) : ι :=
  (classes.exists_mem_eq_sup' hne mass).choose

/-- The maximizing class is one of the eligible classes.
-/
theorem massPivot_mem (classes : Finset ι) (hne : classes.Nonempty) (mass : ι → ℝ) :
    massPivot classes hne mass ∈ classes :=
  (classes.exists_mem_eq_sup' hne mass).choose_spec.1

/-- The chosen class dominates every eligible class.
-/
theorem mass_le_massPivot (classes : Finset ι) (hne : classes.Nonempty) (mass : ι → ℝ)
    {i : ι} (hi : i ∈ classes) : mass i ≤ mass (massPivot classes hne mass) := by
  have hmax := (classes.exists_mem_eq_sup' hne mass).choose_spec.2
  exact (classes.le_sup' mass hi).trans_eq hmax

/-- The largest eligible mass is at least the average.
-/
theorem sum_mass_le_card_mul_pivot (classes : Finset ι) (hne : classes.Nonempty)
    (mass : ι → ℝ) :
    (∑ i ∈ classes, mass i) ≤ (classes.card : ℝ) * mass (massPivot classes hne mass) := by
  calc
    (∑ i ∈ classes, mass i) ≤ ∑ i ∈ classes, mass (massPivot classes hne mass) :=
      Finset.sum_le_sum (fun i hi => mass_le_massPivot classes hne mass hi)
    _ = (classes.card : ℝ) * mass (massPivot classes hne mass) := by simp

/-- A total eligible mass lower bound gives a maximizing pivot lower bound.
-/
theorem lower_div_card_le_pivot (classes : Finset ι) (hne : classes.Nonempty)
    (mass : ι → ℝ) {lower : ℝ} (hlower : lower ≤ ∑ i ∈ classes, mass i) :
    lower / (classes.card : ℝ) ≤ mass (massPivot classes hne mass) := by
  have hcard : (0 : ℝ) < classes.card := Nat.cast_pos.mpr hne.card_pos
  apply (div_le_iff₀ hcard).mpr
  simpa only [mul_comm] using hlower.trans (sum_mass_le_card_mul_pivot classes hne mass)

/-- The finite averaging estimate with the total number of classes in the
uniform denominator.
-/
theorem lower_div_total_le_pivot {r : ℕ} (classes : Finset (Fin r))
    (hne : classes.Nonempty) (mass : Fin r → ℝ)
    (hmass : ∀ i ∈ classes, 0 ≤ mass i) {lower : ℝ}
    (hlower : lower ≤ ∑ i ∈ classes, mass i) :
    lower / (r : ℝ) ≤ mass (massPivot classes hne mass) := by
  have hr : 0 < r := by
    obtain ⟨i, hi⟩ := hne
    exact lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hcardN : classes.card ≤ r := by simpa only [Fintype.card_fin] using classes.card_le_univ
  have hcard : (classes.card : ℝ) ≤ r := by exact_mod_cast hcardN
  have hpivot : 0 ≤ mass (massPivot classes hne mass) :=
    hmass _ (massPivot_mem classes hne mass)
  apply (div_le_iff₀ hrR).mpr
  calc
    lower ≤ (classes.card : ℝ) * mass (massPivot classes hne mass) :=
      hlower.trans (sum_mass_le_card_mul_pivot classes hne mass)
    _ ≤ (r : ℝ) * mass (massPivot classes hne mass) :=
      mul_le_mul_of_nonneg_right hcard hpivot
    _ = mass (massPivot classes hne mass) * r := by ring

/-- A single scale-dependent maximizing function has an eventual uniform mass
bound.
-/
theorem exists_eventually_large_mass_pivot {r : ℕ} (classes : Finset (Fin r))
    (hne : classes.Nonempty) (mass : α → Fin r → ℝ) (scale : α → ℝ)
    (c : ℝ) (l : Filter α)
    (hmass : ∀ᶠ Y in l, ∀ i ∈ classes, 0 ≤ mass Y i)
    (hlower : ∀ᶠ Y in l, c * scale Y ≤ ∑ i ∈ classes, mass Y i) :
    ∃ pivot : α → Fin r, (∀ Y, pivot Y ∈ classes) ∧
      (∀ᶠ Y in l, (c / r) * scale Y ≤ mass Y (pivot Y)) := by
  refine ⟨fun Y => massPivot classes hne (mass Y),
    fun Y => massPivot_mem classes hne (mass Y), ?_⟩
  filter_upwards [hmass, hlower] with Y hm hl
  convert lower_div_total_le_pivot classes hne (mass Y) hm hl using 1 <;> ring

/-- The largest absolute error among eligible classes at a fixed scale,
used to make the constants uniform.
-/
def finiteErrorMaximum (classes : Finset ι) (hne : classes.Nonempty)
    (error : ι → α → ℝ) (Y : α) : ℝ :=
  classes.sup' hne (fun i => |error i Y|)

/-- A finite family of vanishing errors has a vanishing maximum.
-/
theorem finiteErrorMaximum_tendsto_zero (classes : Finset ι) (hne : classes.Nonempty)
    (error : ι → α → ℝ) (l : Filter α)
    (herror : ∀ i ∈ classes, Tendsto (error i) l (𝓝 0)) :
    Tendsto (finiteErrorMaximum classes hne error) l (𝓝 0) := by
  have h := Filter.Tendsto.finset_sup'_nhds_apply hne
    (fun i hi => (herror i hi).abs)
  change Tendsto (fun Y => classes.sup' hne (fun i => |error i Y|)) l (𝓝 0)
  simpa only [abs_zero, Finset.sup'_const] using h

/-- The error of any scale-dependent eligible pivot tends to zero when every
eligible error does. The pivot need not become constant.
-/
theorem adaptive_error_tendsto_zero (classes : Finset ι) (hne : classes.Nonempty)
    (error : ι → α → ℝ) (pivot : α → ι) (l : Filter α)
    (hpivot : ∀ᶠ Y in l, pivot Y ∈ classes)
    (herror : ∀ i ∈ classes, Tendsto (error i) l (𝓝 0)) :
    Tendsto (fun Y => error (pivot Y) Y) l (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun Y => abs_nonneg (error (pivot Y) Y)))
    ?_ (finiteErrorMaximum_tendsto_zero classes hne error l herror)
  filter_upwards [hpivot] with Y hY
  exact classes.le_sup' (fun i => |error i Y|) hY

#print axioms massPivot_mem
#print axioms mass_le_massPivot
#print axioms sum_mass_le_card_mul_pivot
#print axioms lower_div_card_le_pivot
#print axioms lower_div_total_le_pivot
#print axioms exists_eventually_large_mass_pivot
#print axioms finiteErrorMaximum_tendsto_zero
#print axioms adaptive_error_tendsto_zero

end LambertDigits.MultiValue.Model
