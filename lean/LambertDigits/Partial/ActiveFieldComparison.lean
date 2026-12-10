
import LambertDigits.Partial.ActiveCollisionMeans
import LambertDigits.Partial.ActiveResiduePairClosure

/-! # From the common arithmetic pair upper bound to the window excess -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology
namespace LambertDigits.NumberFields.Galois

/-- Only the positive excess of C is controlled; no unproved boundedness
or two-sided convergence of the arithmetic collision mean is assumed. -/
theorem positive_excess_tendsto_of_pair_bound {l : Filter ℝ}
    (P Q A C e : ℝ → ℝ) (m : ℝ)
    (hA : Tendsto A l (𝓝 2)) (he : Tendsto e l (𝓝 0))
    (hC : Tendsto (fun Y => max 0 (C Y - m)) l (𝓝 0))
    (hQ : Tendsto Q l (𝓝 (2 * m)))
    (hbound : ∀ᶠ Y in l, P Y ≤ A Y * C Y + e Y) :
    Tendsto (fun Y => max 0 (P Y - Q Y)) l (𝓝 0) := by
  let R : ℝ → ℝ := fun Y => A Y * (m + max 0 (C Y - m)) + e Y - Q Y
  have hR : Tendsto R l (𝓝 0) := by
    simpa only [R, add_zero, sub_self] using
      ((hA.mul ((tendsto_const_nhds (x := m)).add hC)).add he).sub hQ
  have hmax : Tendsto (fun Y => max 0 (R Y)) l (𝓝 0) := by
    simpa only [max_self] using ((tendsto_const_nhds (x := (0 : ℝ))).max hR)
  apply squeeze_zero' (Eventually.of_forall (fun _ => le_max_left _ _)) _ hmax
  filter_upwards [hbound, hA.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 2))]
    with Y hb hA0
  apply max_le_max_left 0
  have hCm : C Y ≤ m + max 0 (C Y - m) := by
    have := le_max_right 0 (C Y - m)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hCm hA0.le
  dsimp only [R]
  linarith

namespace PartiallyActiveData
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open PartiallyActiveField PartiallyActiveMarkField
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- The common marked field is retained throughout the entire P2 comparison. -/
theorem active_residue_classes_ptwo_positive_excess
    (r C L : ℕ) (hr : 0 < r) (hL : 0 < L)
    (hC : d.activeOmegaData.C ≤ (C : ℝ))
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, ReadField (Fin (Q Y)) (cellCount r C Y (1 / 2) * L) (k C Y))
    (q : ∀ Y : ℝ, Fin (Q Y) → Fin (cellCount r C Y (1 / 2) * L) → ℝ)
    (hF : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y),
      ActiveSourceModel.Coupling d.factors.P₀ C Y s,
        F Y = field d.activeOmegaData r C Y (1 / 2) (goodClass C Y) K
          (residueClassesLabel r C L hL Y (1 / 2)))
    (hMean : Tendsto (fun Y => max 0
      (d.activeOmegaData.residueClassesCollisionMean r L (1 / 2) Y -
        (t : ℝ) / (2 * r * L))) l (𝓝 0))
    (hQ : Tendsto (fun Y => (F Y).qTarget (q Y) / LambertDigits.Additive.Model.TameParameters.J C Y (1 / 2))
      l (𝓝 ((t : ℝ) / (r * L)))) :
    Tendsto (fun Y => max 0
      (((F Y).Ptwo - (F Y).qTarget (q Y)) / LambertDigits.Additive.Model.TameParameters.J C Y (1 / 2)))
      l (𝓝 0) := by
  obtain ⟨hA, he, hb⟩ := actual_residue_classes_pair_transfer d.activeOmegaData r C L hL hr hC
    (1 / 2) (by norm_num) le_rfl
  have hmain : (t : ℝ) / (r * L) = 2 * ((t : ℝ) / (2 * r * L)) := by ring
  rw [hmain] at hQ
  simp only [sub_div]
  apply positive_excess_tendsto_of_pair_bound
    (fun Y => (F Y).Ptwo / LambertDigits.Additive.Model.TameParameters.J C Y (1 / 2))
    (fun Y => (F Y).qTarget (q Y) / LambertDigits.Additive.Model.TameParameters.J C Y (1 / 2))
    (PartiallyActiveClassField.pairFactor C (1 / 2))
    (d.activeOmegaData.residueClassesCollisionMean r L (1 / 2))
    (residueClassesPairError d.activeOmegaData C L (1 / 2))
    ((t : ℝ) / (2 * r * L)) (hA.mono_left hl) (he.mono_left hl) hMean hQ
  filter_upwards [hF, hb.filter_mono hl] with Y hFY hbY
  obtain ⟨K, hK⟩ := hFY
  rw [hK]
  exact hbY K

#print axioms active_residue_classes_ptwo_positive_excess
end PartiallyActiveData
#print axioms positive_excess_tendsto_of_pair_bound
end LambertDigits.NumberFields.Galois
