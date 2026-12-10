import LambertDigits.Additive.Model.TameModelEmptyTheorem
import LambertDigits.Additive.Model.TameRecoveryFinite
import LambertDigits.Additive.Model.TameExceptionRates
import LambertDigits.Additive.Model.Assumptions
import LambertDigits.Arithmetic.Model.ModelAssumptions

/-!
# The tame nonvalue theorem without an open mathematical assumption

The model, arithmetic restoration, and removal of dilation are connected
in that order. The fixed function, together with C and the nearby width,
is chosen first, and then the real-scale threshold. No uniformity in f
or C is claimed.
-/

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model
open scoped Topology BigOperators Classical

namespace LambertDigits.Additive.Model.TameModel

open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

theorem restoration_cost {f : ℕ → ℕ} (hf : Class f) (C : ℕ)
    (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (η : ℝ) (hη : 0 < η) (hη4 : η ≤ 1 / 4) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      ∀ K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s,
        (modelField f C Y η (goodClass C Y) K).empty ≤
          arithCellMean (emptyIndicator f) C Y η + ε := by
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨Ya, ha⟩ := outside_mean_threshold hf.additive C hC1 hC (ε / 4) hε4
  obtain ⟨Yk, _, hk⟩ := coupling_error_threshold (ε / 4) hε4
  obtain ⟨Yb, _, hb⟩ := exception_threshold C (ε / 4) hε4
  obtain ⟨Yd, _, hd⟩ := deletion_mass_threshold C η hη (by linarith) (ε / 4) hε4
  have hready : ∀ᶠ Y : ℝ in atTop,
      ∀ K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s,
        (modelField f C Y η (goodClass C Y) K).empty ≤
          arithCellMean (emptyIndicator f) C Y η + ε := by
    filter_upwards [eventually_ge_atTop Ya, eventually_ge_atTop Yk,
      eventually_ge_atTop Yb, eventually_ge_atTop Yd,
      lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1,
      eventually_p_le_window_upper] with Y hYa hYk hYb hYd hlam hnu hPU
    intro K
    have hdsq : D Y ≤ D Y ^ 2 := by nlinarith [D_pos Y]
    have hdQ : ∀ d ∈ words Y η, d ∣ Q Y := by
      intro d hword
      exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos hword)
        ((dilations_le hword).trans hdsq)
    have hdP : ∀ d ∈ words Y η, d ≤ P Y := by
      intro d hword
      exact (dilations_le hword).trans (hdsq.trans (D_sq_le_P hlam hnu))
    have hcover : ∀ d ∈ words Y η, ∀ p : ℕ,
        p.Prime → p ≤ P Y → p ∣ Q Y / d := by
      intro d hword p hp hpP
      exact prime_dvd_Q_div hlam hnu (dilations_pos hword)
        (dilations_le hword) (Nat.mem_primesLE.mpr ⟨hpP, hp⟩)
    have hfinite := recovery_finite hf C Y η K hdQ hdP hcover hPU
    have haY := ha Y hYa η hη hη4
    have hkY := hk Y hYk
    have hbY := hb Y hYb
    have hdY := hd Y hYd
    linarith
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp hready
  exact ⟨max 1 Y0, le_max_left _ _, fun Y hY => hY0 Y ((le_max_right _ _).trans hY)⟩

theorem local_mean_empty {f : ℕ → ℕ} (hf : Class f) (C : ℕ)
    (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (η : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      Real.exp (-1) - ε ≤ nearMean (emptyIndicator f) (D Y) η Y := by
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨YM, _, hModel⟩ := TameParameters.model_coupling_threshold C
  obtain ⟨YL, _, hLeer⟩ := model_empty_threshold hf.additive C hC1 hC η hη
    (by linarith) (ε / 3) hε3
  obtain ⟨YT, _, hTrue⟩ := restoration_cost hf C hC1 hC η hη hη4.le
    (ε / 3) hε3
  obtain ⟨YP, hPos⟩ := arith_cell_mean_threshold C (ε / 3) hε3
  have hready : ∀ᶠ Y : ℝ in atTop,
      Real.exp (-1) - ε ≤ nearMean (emptyIndicator f) (D Y) η Y := by
    filter_upwards [eventually_ge_atTop YM, eventually_ge_atTop YL,
      eventually_ge_atTop YT, eventually_ge_atTop YP]
      with Y hYM hYL hYT hYP
    let K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s :=
      fun s => Classical.choice (hModel Y hYM s)
    have hlo := hLeer Y hYL (goodClass C Y) K
    have hhi := hTrue Y hYT K
    have hpos := (abs_le.mp (hPos Y hYP η hη (by linarith)
      (emptyIndicator f) (empty_indicator_nonneg f) (empty_indicator_le_one f))).2
    linarith
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp hready
  exact ⟨max 1 Y0, le_max_left _ _, fun Y hY => hY0 Y ((le_max_right _ _).trans hY)⟩

theorem dyadic_mean_empty_indicator (f : ℕ → ℕ) (Y : ℝ) :
    dyadicMean (emptyIndicator f) Y = (Vdyadic f Y : ℝ) / Y := by
  simp [dyadicMean, intervalSum, emptyIndicator, Vdyadic, dyadicCount,
    Finset.sum_boole]
  congr 1
  norm_cast
  congr 1
  ext m
  simp

theorem tame_nonvalues_with_constant {f : ℕ → ℕ} (hf : Class f) (C : ℕ)
    (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v) :
    tameNonvalues f := by
  have ha : ∀ m, |emptyIndicator f m| ≤ 1 := by
    intro m
    rw [abs_of_nonneg (empty_indicator_nonneg f m)]
    exact empty_indicator_le_one f m
  have h := undilation_one_sided (emptyIndicator f) ha D
    (fun Y _ => D_pos Y) (Real.exp (-1)) (local_mean_empty hf C hC1 hC)
  intro ε hε
  obtain ⟨Y0, hY0, hlast⟩ := h ε hε
  refine ⟨Y0, hY0, ?_⟩
  intro Y hY
  have hYpos : 0 < Y := by linarith
  have hh := hlast Y hY
  rw [dyadic_mean_empty_indicator] at hh
  exact (le_div_iff₀ hYpos).mp hh

#print axioms restoration_cost
#print axioms local_mean_empty
#print axioms tame_nonvalues_with_constant

end LambertDigits.Additive.Model.TameModel

namespace LambertDigits.Additive.Model

theorem tame_nonvalues {f : ℕ → ℕ} (hf : Class f) (hz : tame f) :
    tameNonvalues f := by
  obtain ⟨C, hC1, hC⟩ := hz
  exact TameModel.tame_nonvalues_with_constant hf C hC1 hC

theorem all_tame_nonvalues : allTameNonvalues :=
  fun _ hf hz => tame_nonvalues hf hz

#print axioms tame_nonvalues
#print axioms all_tame_nonvalues

end LambertDigits.Additive.Model
