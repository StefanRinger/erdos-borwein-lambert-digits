import LambertDigits.NumberFields.Galois.ResonanceResidueClassesField
import LambertDigits.NumberFields.Galois.ResidueClassesMoments
import LambertDigits.NumberFields.Galois.ResonanceMarksField

/-! # The joint quadratic target moment of all residue classes -/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical
namespace LambertDigits.NumberFields.Galois.ResidueClassField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open PartiallyActiveField
variable {t : ℕ}

theorem sum_target_square (r C L : ℕ) (Y η : ℝ) (s : Fin (Q Y)) :
    (∑ b : Fin (cellCount r C Y η * L), (target (t := t) r C L Y η s b) ^ 2) =
      ∑ a ∈ words Y η,
        ∑ z ∈ Ioc (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y),
          ∑ g : Fin L, (ResidueClassTargets.target r t L (coverIndex a s.val) z g) ^ 2 := by
  calc
    _ = ∑ bg : Fin (cellCount r C Y η) × Fin L,
        (target (t := t) r C L Y η s (finProdFinEquiv bg)) ^ 2 :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun b => by
        change (target (t := t) r C L Y η s b) ^ 2 =
          (target (t := t) r C L Y η s (finProdFinEquiv (finProdFinEquiv.symm b))) ^ 2
        rw [Equiv.apply_symm_apply])
    _ = ∑ b : Fin (cellCount r C Y η),
        ∑ g : Fin L, (ResidueClassTargets.target r t L
          (coverIndex (PartiallyActiveClassField.physicalCell r C Y η b).1 s.val)
          (PartiallyActiveClassField.physicalCell r C Y η b).2 g) ^ 2 := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro g _
      simp only [target, Equiv.symm_apply_apply, PartiallyActiveClassField.physicalCell]
    _ = _ := PartiallyActiveClassField.sum_physicalCell r C Y η
      (fun az => ∑ g : Fin L, (ResidueClassTargets.target r t L (coverIndex az.1 s.val) az.2 g) ^ 2)

theorem target_square_error {r L : ℕ} (hr : 0 < r) (ht : 0 < t) (hL : 0 < L)
    (C : ℕ) (Y η : ℝ) (s : Fin (Q Y))
    (hm : LambertDigits.Additive.Model.TameParameters.x0 C Y ≤ ell Y) :
    |(∑ b : Fin (cellCount r C Y η * L), (target (t := t) r C L Y η s b) ^ 2) -
      (LambertDigits.Additive.Model.TameParameters.J C Y η : ℝ) * ((t : ℝ) / (r * L))| ≤
      (M Y η : ℝ) * ((L : ℝ) * (2 * (t : ℝ)) * ((t : ℝ) / (r * L)) ^ 2) := by
  rw [sum_target_square]
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have he (a : ℕ) := ResidueClassTargets.target_square_sum_error
    (Nat.mul_le_mul_left r hm) hr ht hL (coverIndex a s.val)
  have hmain : ((r * ell Y : ℕ) : ℝ) - (r * LambertDigits.Additive.Model.TameParameters.x0 C Y : ℕ) =
      (r : ℝ) * ((ell Y : ℝ) - LambertDigits.Additive.Model.TameParameters.x0 C Y) := by push_cast; ring
  have heach (a : ℕ) :
      |(∑ z ∈ Ioc (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y),
        ∑ g : Fin L, (ResidueClassTargets.target r t L (coverIndex a s.val) z g) ^ 2) -
          ((ell Y : ℝ) - LambertDigits.Additive.Model.TameParameters.x0 C Y) * ((t : ℝ) / (r * L))| ≤
      (L : ℝ) * (2 * (t : ℝ)) * ((t : ℝ) / (r * L)) ^ 2 := by
    have hh := he a
    rw [hmain] at hh
    have halg : (r : ℝ) * ((ell Y : ℝ) - LambertDigits.Additive.Model.TameParameters.x0 C Y) *
        ((t : ℝ) / ((r : ℝ)^2 * L)) =
      ((ell Y : ℝ) - LambertDigits.Additive.Model.TameParameters.x0 C Y) * ((t : ℝ) / (r * L)) := by
      field_simp
      <;> ring
    rwa [halg] at hh
  have hsum := (abs_sum_le_sum_abs
    (fun a => (∑ z ∈ Ioc (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y),
      ∑ g : Fin L, (ResidueClassTargets.target r t L (coverIndex a s.val) z g) ^ 2) -
      ((ell Y : ℝ) - LambertDigits.Additive.Model.TameParameters.x0 C Y) * ((t : ℝ) / (r * L)))
    (words Y η)).trans (sum_le_sum (fun a _ => heach a))
  simpa only [sum_sub_distrib, sum_const, nsmul_eq_mul,
    LambertDigits.Additive.Model.TameParameters.J, Nat.cast_mul, Nat.cast_sub hm, M, mul_assoc] using hsum

theorem q_target_error {r L : ℕ} (hr : 0 < r) (ht : 0 < t) (hL : 0 < L)
    (C : ℕ) (Y η : ℝ) (hm : LambertDigits.Additive.Model.TameParameters.x0 C Y ≤ ell Y)
    (F : ReadField (Fin (Q Y)) (cellCount r C Y η * L) (k C Y))
    (hπ : ∀ s, F.π s = initialWeight Y s) :
    |F.qTarget (target (t := t) r C L Y η) -
      (LambertDigits.Additive.Model.TameParameters.J C Y η : ℝ) * ((t : ℝ) / (r * L))| ≤
      (M Y η : ℝ) * ((L : ℝ) * (2 * (t : ℝ)) * ((t : ℝ) / (r * L)) ^ 2) := by
  have heq : F.qTarget (target (t := t) r C L Y η) -
      (LambertDigits.Additive.Model.TameParameters.J C Y η : ℝ) * ((t : ℝ) / (r * L)) =
      ∑ s : Fin (Q Y), initialWeight Y s *
        ((∑ b, (target (t := t) r C L Y η s b) ^ 2) -
          (LambertDigits.Additive.Model.TameParameters.J C Y η : ℝ) * ((t : ℝ) / (r * L))) := by
    simp only [ReadField.qTarget, hπ, mul_sub, sum_sub_distrib, ← sum_mul,
      initial_weight_sum, one_mul]
  rw [heq]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s *
        ((M Y η : ℝ) * ((L : ℝ) * (2 * (t : ℝ)) * ((t : ℝ) / (r * L)) ^ 2)) := by
      apply sum_le_sum
      intro s _
      rw [abs_mul, abs_of_nonneg (initial_weight_nonneg Y s)]
      exact mul_le_mul_of_nonneg_left (target_square_error hr ht hL C Y η s hm)
        (initial_weight_nonneg Y s)
    _ = _ := by rw [← sum_mul, initial_weight_sum, one_mul]

theorem square_moment {r L : ℕ} (hr : 0 < r) (ht : 0 < t) (hL : 0 < L)
    (C : ℕ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, ReadField (Fin (Q Y)) (cellCount r C Y η * L) (k C Y))
    (hπ : ∀ᶠ Y in l, ∀ s, (F Y).π s = initialWeight Y s) :
    Tendsto (fun Y => (F Y).qTarget (target (t := t) r C L Y η) /
      LambertDigits.Additive.Model.TameParameters.J C Y η) l (𝓝 ((t : ℝ) / (r * L))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    ((PartiallyActiveClassField.fixed_boundary_rate_tendsto C
      ((L : ℝ) * (2 * (t : ℝ)) * ((t : ℝ) / (r * L)) ^ 2) hη hη1).mono_left hl)
  filter_upwards [hπ,
    (LambertDigits.Additive.Model.TameParameters.eventually_x0_lt_ell C).filter_mono hl]
      with Y hπY hm
  have hJ : (0 : ℝ) < LambertDigits.Additive.Model.TameParameters.J C Y η := by
    exact_mod_cast LambertDigits.Additive.Model.TameParameters.J_pos C Y hη hη1 hm
  have hh := div_le_div_of_nonneg_right (q_target_error hr ht hL C Y η hm.le (F Y) hπY) hJ.le
  rw [Real.norm_eq_abs]
  have he : (F Y).qTarget (target (t := t) r C L Y η) /
      LambertDigits.Additive.Model.TameParameters.J C Y η - (t : ℝ) / (r * L) =
      ((F Y).qTarget (target (t := t) r C L Y η) -
      (LambertDigits.Additive.Model.TameParameters.J C Y η : ℝ) * ((t : ℝ) / (r * L))) /
        LambertDigits.Additive.Model.TameParameters.J C Y η := by field_simp
  rw [he, abs_div, abs_of_pos hJ]
  exact hh

#print axioms q_target_error
#print axioms square_moment
end LambertDigits.NumberFields.Galois.ResidueClassField
