import LambertDigits.MultiValue.Model.Exponential.PaperParameters
import LambertDigits.MultiValue.Model.Exponential.EntropyConnection

noncomputable section
open Finset Filter Real LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology
namespace LambertDigits.MultiValue.Model.Exponential.ModelData
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)

/-- The actual ambient offsets have bounded normalized capacity.
-/
theorem ambient_capacity_bound_eventually {B : ℕ}
    (h : C.PaperParameters B) (hB : 2 ≤ B) :
    ∀ᶠ Y in atTop, 0 < C.capacity B Y ∧
      (((C.D Y*(C.J Y+1)+1 : ℕ) : ℝ) / C.capacity B Y) ≤ 10 / log (B : ℝ) := by
  filter_upwards [d.wordLengthNat_tendsto.eventually_ge_atTop 1,
    d.majorantModel.eventually_truncationLengthNat_sq_bound hB]
    with Y hL hJ
  change (d.truncationLengthNat B Y : ℝ) + 1 ≤ 2 * d.activeScale (Y : ℝ) ^ 2 at hJ
  have hCYL : 0 < C.L Y := by rw [h.L_eq]; omega
  have hCYD : 1 ≤ C.D Y := by rw [h.D_eq]; exact d.dilationNat_pos Y
  have hcap := C.capacity_pos hB hCYL hCYD
  refine ⟨hcap, ?_⟩
  have hJ4 : ((C.J Y+1 : ℕ) : ℝ) ≤ 4*(C.L Y : ℝ) := by
    have hf := Nat.lt_floor_add_one (d.activeScale (Y : ℝ) ^ 2)
    change d.activeScale (Y : ℝ) ^ 2 < (d.wordLengthNat Y : ℝ)+1 at hf
    have hLr : (1 : ℝ) ≤ d.wordLengthNat Y := by exact_mod_cast hL
    rw [h.J_eq, h.L_eq]
    push_cast
    linarith
  have hDreal : (1 : ℝ) ≤ C.D Y := by exact_mod_cast hCYD
  have hLreal : (1 : ℝ) ≤ C.L Y := by exact_mod_cast hCYL
  have hc : C.D Y ≤ 2*(Ioc (C.D Y/2) (C.D Y)).card := by rw [Nat.card_Ioc]; omega
  have hcr : (C.D Y : ℝ) ≤ 2*((Ioc (C.D Y/2) (C.D Y)).card : ℝ) := by exact_mod_cast hc
  have hn : ((C.D Y*(C.J Y+1)+1 : ℕ) : ℝ) ≤
      10*((Ioc (C.D Y/2) (C.D Y)).card : ℝ)*(C.L Y : ℝ) := by
    have hjmul := mul_le_mul_of_nonneg_left hJ4 (Nat.cast_nonneg (C.D Y) : (0 : ℝ) ≤ C.D Y)
    have hcmul := mul_le_mul_of_nonneg_right hcr (show 0 ≤ (C.L Y : ℝ) by positivity)
    push_cast at hjmul ⊢
    nlinarith [mul_le_mul hDreal hLreal (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (0 : ℝ) ≤ C.D Y)]
  apply (div_le_iff₀ hcap).mpr
  have hl : log (B : ℝ) ≠ 0 := (log_pos (by exact_mod_cast (show 1 < B by omega))).ne'
  exact hn.trans_eq (by unfold capacity; field_simp [hl])

/-- All actual read offsets are within one sample length.
-/
theorem ambient_offset_bound_eventually {B : ℕ}
    (h : C.PaperParameters B) (hB : 2 ≤ B) :
    ∀ᶠ Y : ℕ in atTop, C.D Y * (C.J Y + 1) ≤ C.scale Y := by
  filter_upwards [(d.truncationLengthNat_div_scale_tendsto_zero hB).eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop (2 : ℕ)] with Y hJ hY
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hYr : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hBound := (div_le_iff₀ hYpos).mp hJ
  have hJnat : d.truncationLengthNat B Y + 1 ≤ Y := by
    have hr : (d.truncationLengthNat B Y : ℝ) + 1 ≤ (Y : ℝ) := by linarith
    exact_mod_cast hr
  rw [h.D_eq, h.J_eq, C.scale_eq_actual h]
  exact Nat.mul_le_mul_left (d.dilationNat Y) hJnat

#print axioms ambient_capacity_bound_eventually
#print axioms ambient_offset_bound_eventually
end LambertDigits.MultiValue.Model.Exponential.ModelData
