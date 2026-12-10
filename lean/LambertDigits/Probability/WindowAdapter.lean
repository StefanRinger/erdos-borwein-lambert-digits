import LambertDigits.Probability.Compensator
import LambertDigits.Probability.Window

/-!
# Window density and overlap

Windows are chosen uniformly conditional on the initial class.
The modulus or error is always taken before this averaging.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Probability
namespace ReadField
variable {S : Type*} [Fintype S] {J k : ℕ} (F : ReadField S J k)

/-- The conditionally uniform window average of a nonnegative cell quantity. -/
def windowCellMean {r : ℕ} {kappa bw : ℝ} (W : WindowScheme F r kappa bw)
    (g : S → Fin J → ℝ) : ℝ :=
  ∑ s, F.π s * ((∑ w ∈ W.window s, ∑ j, g s (w j)) / (W.window s).card)

/-- Exact double counting of cells in ordered windows. -/
theorem window_cell_sum {r : ℕ} {kappa bw : ℝ}
    (W : WindowScheme F r kappa bw) (g : S → Fin J → ℝ) (s : S) :
    (∑ w ∈ W.window s, ∑ j, g s (w j)) =
      ∑ a, (((W.window s).filter (fun w => ∃ j, w j = a)).card : ℝ) * g s a := by
  have he (w : Fin r → Fin J) (hw : w ∈ W.window s) :
      (∑ j, g s (w j)) = ∑ a, if ∃ j, w j = a then g s a else 0 := by
    rw [← Finset.sum_image (W.distinct s w hw).injOn]
    have hi : (univ.image w) = univ.filter (fun a => ∃ j, w j = a) := by
      ext a
      simp
    rw [hi, Finset.sum_filter]
  calc
    _ = ∑ w ∈ W.window s, ∑ a, if ∃ j, w j = a then g s a else 0 :=
      Finset.sum_congr rfl he
    _ = ∑ a, ∑ w ∈ W.window s, if ∃ j, w j = a then g s a else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_filter]
      simp

/-- The overlap bound controls every nonnegative cell quantity. -/
theorem window_cell_sum_le {r : ℕ} {kappa bw : ℝ}
    (W : WindowScheme F r kappa bw) (g : S → Fin J → ℝ)
    (hg : ∀ s a, 0 ≤ g s a) (s : S) :
    (∑ w ∈ W.window s, ∑ j, g s (w j)) ≤ bw * ∑ a, g s a := by
  rw [F.window_cell_sum W g s, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_right (W.overlap s a) (hg s a)

/-- Under positive density, every conditional window alphabet is nonempty. -/
theorem window_card_pos {r : ℕ} {kappa bw : ℝ}
    (W : WindowScheme F r kappa bw) (hJ : 0 < J) (hkappa : 0 < kappa) (s : S) :
    0 < ((W.window s).card : ℝ) :=
  (mul_pos hkappa (by exact_mod_cast hJ)).trans_le (W.density s)

/-- The normalized density and overlap adapter, with cell count exactly `J`. -/
theorem window_cell_mean_le {r : ℕ} {kappa bw : ℝ}
    (W : WindowScheme F r kappa bw) (hJ : 0 < J) (hkappa : 0 < kappa)
    (hbw : 0 ≤ bw) (g : S → Fin J → ℝ) (hg : ∀ s a, 0 ≤ g s a) :
    F.windowCellMean W g ≤ (bw / kappa) *
      ((∑ s, F.π s * ∑ a, g s a) / (J : ℝ)) := by
  have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hpt (s : S) :
      ((∑ w ∈ W.window s, ∑ j, g s (w j)) / (W.window s).card) ≤
        (bw / kappa) * ((∑ a, g s a) / (J : ℝ)) := by
    calc
      _ ≤ (bw * ∑ a, g s a) / (W.window s).card :=
        div_le_div_of_nonneg_right (F.window_cell_sum_le W g hg s)
          (F.window_card_pos W hJ hkappa s).le
      _ ≤ (bw * ∑ a, g s a) / (kappa * (J : ℝ)) :=
        div_le_div_of_nonneg_left
          (mul_nonneg hbw (Finset.sum_nonneg fun a _ => hg s a))
          (mul_pos hkappa hJr) (W.density s)
      _ = _ := by ring
  calc
    _ ≤ ∑ s, F.π s * ((bw / kappa) * ((∑ a, g s a) / (J : ℝ))) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpt s) (F.π_nonneg s)
    _ = _ := by
      simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro a _
      ring

/-- The window-averaged truncated compensator error. -/
def windowU {r : ℕ} {kappa bw : ℝ} (W : WindowScheme F r kappa bw)
    (lam : S → Fin J → ℝ) : ℝ :=
  F.windowCellMean W (fun s a =>
    expectation (F.P s) (fun x => min 1 |F.Lambda s x a - lam s a|))

/-- The window-averaged sum of conditional rate squares. -/
def windowV {r : ℕ} {kappa bw : ℝ} (W : WindowScheme F r kappa bw) : ℝ :=
  F.windowCellMean W (fun s a =>
    expectation (F.P s) (fun x => ∑ i, (F.p s i x a) ^ 2))

theorem window_u_le {r : ℕ} {kappa bw : ℝ}
    (W : WindowScheme F r kappa bw) (hJ : 0 < J) (hkappa : 0 < kappa)
    (hbw : 0 ≤ bw) (lam : S → Fin J → ℝ) :
    F.windowU W lam ≤ (bw / kappa) * F.compensatorError lam := by
  apply F.window_cell_mean_le W hJ hkappa hbw
  intro s a
  apply expectation_nonneg (F.P_nonneg s)
  intro x
  exact le_min zero_le_one (abs_nonneg _)

theorem window_v_le {r : ℕ} {kappa bw : ℝ}
    (W : WindowScheme F r kappa bw) (hJ : 0 < J) (hkappa : 0 < kappa)
    (hbw : 0 ≤ bw) :
    F.windowV W ≤ (bw / kappa) * (F.S2 / (J : ℝ)) := by
  apply F.window_cell_mean_le W hJ hkappa hbw
  intro s a
  exact expectation_nonneg (F.P_nonneg s) (fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- The explicit window error from F4 at `A = L + 2`. -/
theorem window_u_le_stop_error {r : ℕ} {kappa bw L R : ℝ}
    (W : WindowScheme F r kappa bw) (hJ : 0 < J) (hkappa : 0 < kappa)
    (hbw : 0 ≤ bw) (lam : S → Fin J → ℝ)
    (hR : F.stopError (L + 2) L lam ≤ R) :
    F.windowU W lam ≤ (bw / kappa) *
      (R / (J : ℝ) + Real.sqrt (R / (J : ℝ))) := by
  exact (F.window_u_le W hJ hkappa hbw lam).trans
    (mul_le_mul_of_nonneg_left (F.compensator_lower_stop_error_one lam hJ hR)
      (div_nonneg hbw hkappa.le))

end ReadField
end LambertDigits.Probability
