
import LambertDigits.Partial.ActiveResiduePairTotals

/-! # The pair upper bound at all scales for the shared Fin-L field -/

noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Galois.PartiallyActiveMarkField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem residue_classes_ptwo_transfer_normalized (r C L : ℕ) (hL : 0 < L)
    (hr : 0 < r) (hC : d.C ≤ (C : ℝ)) (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s)
    (hI : 0 < LambertDigits.Additive.Model.TameParameters.I C Y η) (hN : 4 * (Q Y : ℝ) ≤ N Y)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y)
    (hdQL : ∀ a ∈ words Y η, a * L ∣ Q Y)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) (hS : ∀ p ∈ d.factors.S₀, p ≤ P Y) :
    (field d r C Y η (goodClass C Y) K (residueClassesLabel r C L hL Y η)).Ptwo /
        LambertDigits.Additive.Model.TameParameters.I C Y η ≤
      2 * (1 + 4 * Q Y / N Y) *
        (d.residueClassesCollisionMean r L η Y + (L : ℝ) * d.physicalBoundaryMean C Y η) +
        pairCouplingError_f C Y := by
  have hIr : (0 : ℝ) < LambertDigits.Additive.Model.TameParameters.I C Y η := by exact_mod_cast hI
  have hM : M Y η ≠ 0 := by intro h; simp [LambertDigits.Additive.Model.TameParameters.I, h] at hI
  have hL' : LambertDigits.Additive.Model.TameParameters.LPrime C Y ≠ 0 := by
    intro h
    have hz : LambertDigits.Additive.Model.TameParameters.I C Y η = 0 := by
      change M Y η * LambertDigits.Additive.Model.TameParameters.LPrime C Y = 0
      rw [h, Nat.mul_zero]
    omega
  have hMr : (M Y η : ℝ) ≠ 0 := by exact_mod_cast hM
  have hLr : (LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) ≠ 0 := by exact_mod_cast hL'
  apply (div_le_iff₀ hIr).mpr
  refine (residue_classes_ptwo_transfer_finite d r C L hL hr hC Y η K hN hdQ hdQL hPU hS).trans_eq ?_
  unfold PartiallyActiveData.residueClassesCollisionMean PartiallyActiveData.physicalBoundaryMean
    pairCouplingError_f LambertDigits.Additive.Model.TameParameters.I
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum]
  push_cast
  field_simp
  <;> ring

def residueClassesPairError (C L : ℕ) (η Y : ℝ) : ℝ :=
  ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) / LambertDigits.Additive.Model.TameParameters.J C Y η) *
    (2 * (1 + 4 * Q Y / N Y) * ((L : ℝ) * d.physicalBoundaryMean C Y η) + pairCouplingError_f C Y)

theorem residue_classes_pair_error_tendsto (C L : ℕ) (hC : 0 < C) {η : ℝ}
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    Tendsto (residueClassesPairError d C L η) atTop (𝓝 0) := by
  unfold residueClassesPairError
  have hQ : Tendsto (fun Y => 1 + 4 * (Q Y : ℝ) / N Y) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero, mul_div_assoc] using (Q_div_N_tendsto.const_mul 4).const_add 1
  have hh := (LambertDigits.Additive.Model.TameParameters.I_div_J_tendsto C hη (by linarith : η ≤ 1)).mul
    (((hQ.const_mul 2).mul ((d.physicalBoundaryMean_tendsto C hC hη hηhalf).const_mul (L : ℝ))).add
      (pairCouplingError_f_tendsto C))
  simpa only [mul_zero, zero_add] using hh

theorem residue_classes_ptwo_transfer_j (r C L : ℕ) (hL : 0 < L)
    (hr : 0 < r) (hC : d.C ≤ (C : ℝ)) (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s)
    (hI : 0 < LambertDigits.Additive.Model.TameParameters.I C Y η) (hN : 4 * (Q Y : ℝ) ≤ N Y)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y)
    (hdQL : ∀ a ∈ words Y η, a * L ∣ Q Y)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) (hS : ∀ p ∈ d.factors.S₀, p ≤ P Y) :
    (field d r C Y η (goodClass C Y) K (residueClassesLabel r C L hL Y η)).Ptwo /
        LambertDigits.Additive.Model.TameParameters.J C Y η ≤
      PartiallyActiveClassField.pairFactor C η Y * d.residueClassesCollisionMean r L η Y +
        residueClassesPairError d C L η Y := by
  have hIr : (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) ≠ 0 := by exact_mod_cast hI.ne'
  have hh := mul_le_mul_of_nonneg_right
    (residue_classes_ptwo_transfer_normalized d r C L hL hr hC Y η K hI hN hdQ hdQL hPU hS)
    (show (0 : ℝ) ≤ (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) /
      LambertDigits.Additive.Model.TameParameters.J C Y η by positivity)
  calc
    _ = ((field d r C Y η (goodClass C Y) K (residueClassesLabel r C L hL Y η)).Ptwo /
        LambertDigits.Additive.Model.TameParameters.I C Y η) *
        ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) / LambertDigits.Additive.Model.TameParameters.J C Y η) := by
      rw [← mul_div_assoc, div_mul_cancel₀ _ hIr]
    _ ≤ _ := hh
    _ = _ := by unfold PartiallyActiveClassField.pairFactor residueClassesPairError; ring

theorem residue_classes_ptwo_transfer_eventually (r C L : ℕ) (hL : 0 < L)
    (hr : 0 < r) (hC : d.C ≤ (C : ℝ)) (η : ℝ) (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
      (field d r C Y η (goodClass C Y) K (residueClassesLabel r C L hL Y η)).Ptwo /
          LambertDigits.Additive.Model.TameParameters.J C Y η ≤
        PartiallyActiveClassField.pairFactor C η Y * d.residueClassesCollisionMean r L η Y +
          residueClassesPairError d C L η Y := by
  filter_upwards [LambertDigits.Additive.Model.TameParameters.eventually_x0_lt_ell C,
    eventually_four_Q_le_N, lambda_tendsto.eventually_ge_atTop 1,
    nu_tendsto.eventually_ge_atTop 1, eventually_p_le_window_upper,
    P_tendsto.eventually_ge_atTop (d.factors.S₀.sup id),
    fixedPeriod_dvd_quotient_eventually L hL]
      with Y hm hN hlam hnu hPU hP hperiod
  intro K
  have hI : 0 < LambertDigits.Additive.Model.TameParameters.I C Y η := by
    apply Nat.mul_pos (M_pos Y hη (by linarith : η ≤ 1))
    unfold LambertDigits.Additive.Model.TameParameters.LPrime
    omega
  have hdQ : ∀ a ∈ words Y η, a ∣ Q Y := by
    intro a ha
    exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos ha)
      ((dilations_le ha).trans (by nlinarith [D_pos Y]))
  exact residue_classes_ptwo_transfer_j d r C L hL hr hC Y η K hI hN hdQ
    (fun a ha => mul_period_dvd_of_quotient (hdQ a ha)
      (hperiod a (dilations_pos ha) (dilations_le ha))) hPU
    (fun p hp => (Finset.le_sup (f := id) hp).trans hP)

theorem actual_residue_classes_pair_transfer (r C L : ℕ) (hL : 0 < L)
    (hr : 0 < r) (hC : d.C ≤ (C : ℝ)) (η : ℝ) (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    Tendsto (PartiallyActiveClassField.pairFactor C η) atTop (𝓝 2) ∧
    Tendsto (residueClassesPairError d C L η) atTop (𝓝 0) ∧
    (∀ᶠ Y : ℝ in atTop,
      ∀ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
      (field d r C Y η (goodClass C Y) K (residueClassesLabel r C L hL Y η)).Ptwo /
          LambertDigits.Additive.Model.TameParameters.J C Y η ≤
        PartiallyActiveClassField.pairFactor C η Y * d.residueClassesCollisionMean r L η Y +
          residueClassesPairError d C L η Y) := by
  have hCpos : 0 < C := by
    have hh : (1 : ℝ) ≤ C := d.one_le_C.trans hC
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hh)
  exact ⟨PartiallyActiveClassField.pairFactor_tendsto C hη hηhalf,
    residue_classes_pair_error_tendsto d C L hCpos hη hηhalf,
    residue_classes_ptwo_transfer_eventually d r C L hL hr hC η hη hηhalf⟩

end LambertDigits.NumberFields.Galois.PartiallyActiveMarkField

#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveMarkField.actual_residue_classes_pair_transfer
