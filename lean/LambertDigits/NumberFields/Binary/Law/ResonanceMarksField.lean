import LambertDigits.NumberFields.Binary.Law.ResonanceTargets

/-!
# The quadratic target moment of the actual class field

The same physical cells and initial weights are used as in the source
construction. The source filter does not change the target sum of squares.
The boundary error is uniform over all initial classes.
-/

noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.NumberFields.Galois
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveClassField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open PartiallyActiveField

variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem sum_physicalCell (r C : ℕ) (Y η : ℝ) (f : ℕ × ℕ → ℝ) :
    (∑ v : Fin (cellCount r C Y η), f (physicalCell r C Y η v)) =
      ∑ a ∈ words Y η,
        ∑ z ∈ Finset.Ioc (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y), f (a, z) := by
  calc
    _ = ∑ z : cells (words Y η)
        (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y), f z.val :=
      Fintype.sum_equiv
        (cellsEncoding (words Y η) (r * LambertDigits.Additive.Model.TameParameters.x0 C Y)
          (r * ell Y)).symm _ _ (fun _ => rfl)
    _ = ∑ z ∈ cells (words Y η)
        (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y), f z := Finset.sum_coe_sort _ _
    _ = _ := by rw [cells, Finset.sum_product]

theorem q_target_eq_initial_sum (r C R γ P k : ℕ) (Y η : ℝ)
    (F : ReadField (Fin (Q Y)) (cellCount r C Y η) (LambertDigits.Additive.Model.TameModel.k C Y))
    (hπ : ∀ s, F.π s = initialWeight Y s) :
    F.qTarget (target d r C R γ P k Y η) =
      ∑ s : Fin (Q Y), initialWeight Y s * ∑ a ∈ words Y η,
        ∑ z ∈ Finset.Ioc (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y),
          (d.classTarget r R γ P k (coverIndex a s.val) z) ^ 2 := by
  unfold ReadField.qTarget
  apply Finset.sum_congr rfl
  intro s hs
  rw [hπ]
  congr 1
  exact sum_physicalCell r C Y η
    (fun az => (d.classTarget r R γ P k (coverIndex az.1 s.val) az.2) ^ 2)

/-- A concrete finite sum-of-squares error, independent of the coupling. -/
theorem q_target_error {r : ℕ} (hr : 0 < r) (C R γ P k : ℕ) (Y η : ℝ)
    (hmargin : LambertDigits.Additive.Model.TameParameters.x0 C Y ≤ ell Y)
    (F : ReadField (Fin (Q Y)) (cellCount r C Y η) (LambertDigits.Additive.Model.TameModel.k C Y))
    (hπ : ∀ s, F.π s = initialWeight Y s) :
    |F.qTarget (target d r C R γ P k Y η) -
      (LambertDigits.Additive.Model.TameParameters.J C Y η : ℝ) * d.classSquareMass r R γ P k| ≤
      (M Y η : ℝ) * ((2 * (t : ℝ)) *
        ∑ φ ∈ Finset.range t, (d.classRate r R γ φ P k) ^ 2) := by
  rw [q_target_eq_initial_sum d r C R γ P k Y η F hπ]
  simpa only [LambertDigits.Additive.Model.TameParameters.J, Nat.cast_mul, Nat.cast_sub hmargin,
    M] using d.classTarget_square_initial_error Y (words Y η) hr hmargin R γ P k

theorem field_q_target_error {r : ℕ} (hr : 0 < r) (C R γ P k : ℕ) (Y η : ℝ)
    (hmargin : LambertDigits.Additive.Model.TameParameters.x0 C Y ≤ ell Y)
    (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :
    |(field d r C R γ Y η good K).qTarget (target d r C R γ P k Y η) -
      (LambertDigits.Additive.Model.TameParameters.J C Y η : ℝ) * d.classSquareMass r R γ P k| ≤
      (M Y η : ℝ) * ((2 * (t : ℝ)) *
        ∑ φ ∈ Finset.range t, (d.classRate r R γ φ P k) ^ 2) :=
  q_target_error d hr C R γ P k Y η hmargin (field d r C R γ Y η good K) (fun _ => rfl)

/-- A fixed boundary error per dilation vanishes under the unchanged
normalization by J(C,Y,η). -/
theorem fixed_boundary_rate_tendsto (C : ℕ) (E : ℝ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) :
    Tendsto (fun Y => (M Y η : ℝ) * E / LambertDigits.Additive.Model.TameParameters.J C Y η) atTop (𝓝 0) := by
  have hell : Tendsto (fun Y => (ell Y : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ell_tendsto
  have hh := (tendsto_inv_atTop_zero.comp hell).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (LambertDigits.Additive.Model.TameParameters.x0_div_ell_tendsto C)) (by norm_num)
  norm_num only [sub_zero, zero_div] at hh
  have h := hh.const_mul E
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [LambertDigits.Additive.Model.TameParameters.eventually_x0_lt_ell C] with Y hmargin
  have he : (ell Y : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hmargin).ne'
  have hM : (M Y η : ℝ) ≠ 0 := by exact_mod_cast (M_pos Y hη0 hη1).ne'
  have hd : (ell Y : ℝ) - LambertDigits.Additive.Model.TameParameters.x0 C Y ≠ 0 := by
    have hx : (LambertDigits.Additive.Model.TameParameters.x0 C Y : ℝ) < ell Y := by exact_mod_cast hmargin
    linarith
  change E * ((ell Y : ℝ)⁻¹ / (1 - (LambertDigits.Additive.Model.TameParameters.x0 C Y : ℝ) / ell Y)) = _
  unfold LambertDigits.Additive.Model.TameParameters.J
  simp only [Nat.cast_mul, Nat.cast_sub hmargin.le]
  field_simp

/-- Quadratic target moment for every family with the original
initial weights; in particular, for every constructed class field. -/
theorem actual_square_moment {r : ℕ} (hr : 0 < r) (C R γ P k : ℕ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, ReadField (Fin (Q Y)) (cellCount r C Y η)
      (LambertDigits.Additive.Model.TameModel.k C Y))
    (hπ : ∀ᶠ Y in l, ∀ s, (F Y).π s = initialWeight Y s) :
    Tendsto (fun Y => (F Y).qTarget (target d r C R γ P k Y η) /
      LambertDigits.Additive.Model.TameParameters.J C Y η) l (𝓝 (d.classSquareMass r R γ P k)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    ((fixed_boundary_rate_tendsto C
      ((2 * (t : ℝ)) * ∑ φ ∈ Finset.range t, (d.classRate r R γ φ P k) ^ 2)
        hη0 hη1).mono_left hl)
  filter_upwards [hπ,
    (LambertDigits.Additive.Model.TameParameters.eventually_x0_lt_ell C).filter_mono hl]
    with Y hπY hmargin
  have hJ : (0 : ℝ) < LambertDigits.Additive.Model.TameParameters.J C Y η := by
    exact_mod_cast LambertDigits.Additive.Model.TameParameters.J_pos C Y hη0 hη1 hmargin
  have hh := div_le_div_of_nonneg_right
    (q_target_error d hr C R γ P k Y η hmargin.le (F Y) hπY) hJ.le
  rw [Real.norm_eq_abs]
  have he (A D : ℝ) : A / (LambertDigits.Additive.Model.TameParameters.J C Y η : ℝ) - D =
      (A - (LambertDigits.Additive.Model.TameParameters.J C Y η : ℝ) * D) /
        LambertDigits.Additive.Model.TameParameters.J C Y η := by field_simp
  rw [he, abs_div, abs_of_pos hJ]
  exact hh

#print axioms field_q_target_error
#print axioms actual_square_moment

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveClassField
