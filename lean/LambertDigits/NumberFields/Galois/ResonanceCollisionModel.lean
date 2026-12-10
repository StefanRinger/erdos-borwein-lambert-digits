import LambertDigits.NumberFields.Galois.ResonanceFTargetBound
import LambertDigits.NumberFields.Galois.ResonanceMarksField
import LambertDigits.NumberFields.Galois.ResonanceKernelBound
import LambertDigits.Probability.Coupling.FiniteContracts

/-! # The actual model pair lower bound without a correlation import -/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical
namespace LambertDigits.NumberFields.Galois.PartiallyActiveClassField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem physical_cellCount (r C : ℕ) (Y η : ℝ) :
    cellCount r C Y η = r * LambertDigits.Additive.Model.TameParameters.J C Y η := by
  unfold cellCount LambertDigits.Additive.Model.TameParameters.J
  rw [← Nat.mul_sub_left_distrib]
  simp only [M]
  ring

/-- This lower bound is for the original partial-active field. All its
inputs have already been proved without TT, SW, or Khale. -/
theorem model_pair_lower_eventually (r C R γ : ℕ) (hr : 0 < r)
    (hC : d.C ≤ (C : ℝ)) (htC : 2 * t ≤ C)
    (η : ℝ) (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
      2 * d.collisionConstant r R γ - ε ≤
        (field d r C R γ Y η (goodClass C Y) K).Ptwo /
          LambertDigits.Additive.Model.TameParameters.J C Y η := by
  let δ := ε / 12
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨P, hS, hmass, hcap⟩ := exists_good_target_cut d r R γ δ hδ
  let B := (t : ℝ) / r + 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hη1 : η ≤ 1 := by linarith
  have hQrate := (fixed_boundary_rate_tendsto C
    ((2 * (t : ℝ)) * ∑ φ ∈ range t, (d.classRate r R γ φ P (2 * P)) ^ 2)
    hη hη1).eventually (ge_mem_nhds hδ)
  have heta := (ActiveSourceModel.eta_tendsto d.factors.κ₀_pos
    d.factors.active_mertens).eventually
      (ge_mem_nhds (Real.exp_pos (-6)))
  filter_upwards [f_target_lower_eventually d r C R γ P (2 * P) hr hC htC hS η hη hηhalf δ hδ,
    kernel_errors_eventually d C η B hη hηhalf hB δ hδ, hQrate, heta,
    (ActiveSourceModel.mean_tendsto d.factors.κ₀_pos d.factors.active_mertens).eventually_ge_atTop 2,
    LambertDigits.Additive.Model.TameParameters.eventually_x0_lt_ell C, D_tendsto.eventually_ge_atTop P,
    lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1]
      with Y hF hErr hQ heta hμ hm hP hlam hnu
  intro K
  let F := field d r C R γ Y η (goodClass C Y) K
  let lam := target d r C R γ P (2 * P) Y η
  let N : ℝ := LambertDigits.Additive.Model.TameParameters.J C Y η
  have hN : 0 < N := by
    dsimp only [N]
    exact_mod_cast LambertDigits.Additive.Model.TameParameters.J_pos C Y hη hη1 hm
  have hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y := by
    intro a ha haD
    exact dvd_Q_of_le_D_sq hlam hnu ha
      (haD.trans (le_self_pow (Nat.succ_le_of_lt (D_pos Y)) (by decide : (2 : ℕ) ≠ 0)))
  have hgeom := field_geometry d r C R γ hr hC Y η hηhalf
    (fun p hp => (hS p hp).trans hP) hdQ (goodClass C Y) K
  have hcell : 0 < cellCount r C Y η := by
    rw [physical_cellCount]
    exact Nat.mul_pos hr (LambertDigits.Additive.Model.TameParameters.J_pos C Y hη hη1 hm)
  have hapos : 0 < ActiveSourceModel.eta d.factors.P₀ Y := by
    unfold ActiveSourceModel.eta
    apply div_pos (by norm_num)
    exact Real.sqrt_pos.mpr (by linarith)
  have hkernel := LambertDigits.Probability.Coupling.core_collision_contract F
    (LambertDigits.Additive.Model.TameParameters.I C Y η) (degree d C Y) (mStar Y)
    (arrayMultiplicity C Y η (goodClass C Y)) hgeom hcell
    (ActiveSourceModel.eta d.factors.P₀ Y) hapos heta
    (field_atom d r C R γ Y η (goodClass C Y) K hμ)
    ((t : ℝ) / r) lam (target_bounds d r C R γ P (2 * P) Y η)
    B (by dsimp [B]; linarith)
  have hbudget := field_budget_density d r C R γ Y η hηhalf hdQ (goodClass C Y) K
  have herr := hErr (Fin (Q Y)) _ _ F hbudget
  have hsecond := (abs_le.mp (field_q_target_error d hr C R γ P (2 * P) Y η hm.le
    (goodClass C Y) K)).2
  have hsecond' := (div_le_div_of_nonneg_right hsecond hN.le).trans hQ
  have heq : (F.qTarget lam - N * d.classSquareMass r R γ P (2 * P)) / N =
      F.qTarget lam / N - d.classSquareMass r R γ P (2 * P) := by field_simp
  change (F.qTarget lam - N * d.classSquareMass r R γ P (2 * P)) / N ≤ δ at hsecond'
  rw [heq] at hsecond'
  have hfirst := hF K
  have hk := div_le_div_of_nonneg_right hkernel hN.le
  have hscaled : 2 * (F.fTarget lam / N) - F.qTarget lam / N -
      (F.s2Star (LambertDigits.Additive.Model.TameParameters.I C Y η) (mStar Y)
        (ActiveSourceModel.eta d.factors.P₀ Y) +
        2 * ((degree d C Y : ℝ) * F.Kbar +
          2 * Real.sqrt ((degree d C Y : ℝ) * B * LambertDigits.Additive.Model.TameParameters.I C Y η * F.Kbar))) / N ≤
        F.Ptwo / N := by
    calc
      _ = (2 * F.fTarget lam - F.qTarget lam -
          F.s2Star (LambertDigits.Additive.Model.TameParameters.I C Y η) (mStar Y)
            (ActiveSourceModel.eta d.factors.P₀ Y) -
          2 * ((degree d C Y : ℝ) * F.Kbar +
            2 * Real.sqrt ((degree d C Y : ℝ) * B *
              LambertDigits.Additive.Model.TameParameters.I C Y η * F.Kbar))) / N := by ring
      _ ≤ _ := hk
  have hmLower := (abs_le.mp hmass).1
  change d.classSquareMass r R γ P (2 * P) - 2 * classCapError d r R γ P (2 * P) - δ ≤
    F.fTarget lam / N at hfirst
  change 2 * d.collisionConstant r R γ - ε ≤ F.Ptwo / N
  dsimp [δ] at hfirst hsecond' herr hmLower hcap
  linarith

#print axioms physical_cellCount
#print axioms model_pair_lower_eventually
end LambertDigits.NumberFields.Galois.PartiallyActiveClassField
