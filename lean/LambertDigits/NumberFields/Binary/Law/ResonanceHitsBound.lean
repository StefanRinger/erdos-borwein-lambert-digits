import LambertDigits.NumberFields.Binary.Law.ResonanceCentral
import LambertDigits.NumberFields.Binary.Law.ResonanceCentralRates
import LambertDigits.Additive.Model.TameExceptionRates

/-! # Uniform first-moment loss of the actual active field -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.NumberFields.Galois
open scoped Topology BigOperators Classical
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem centralSources_card (C : ℕ) (Y η : ℝ) :
    (centralSources C Y η).card = M Y η * (ell Y - 2 * LambertDigits.Additive.Model.TameParameters.x0 C Y) := by
  simp only [centralSources, card_product, Nat.card_Ioc, M]

theorem central_div_I_tendsto (C : ℕ) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    Tendsto (fun Y : ℝ => ((centralSources C Y η).card : ℝ) /
      LambertDigits.Additive.Model.TameParameters.I C Y η) atTop (𝓝 1) := by
  apply (centralLength_ratio_tendsto C).congr
  intro Y
  have hM : (M Y η : ℝ) ≠ 0 := by exact_mod_cast (M_pos Y hη hη1).ne'
  rw [centralSources_card]
  simp only [LambertDigits.Additive.Model.TameParameters.I, Nat.cast_mul]
  exact (mul_div_mul_left _ _ hM).symm

theorem central_div_J_tendsto (C : ℕ) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    Tendsto (fun Y : ℝ => ((centralSources C Y η).card : ℝ) /
      LambertDigits.Additive.Model.TameParameters.J C Y η) atTop (𝓝 1) := by
  have hh := (central_div_I_tendsto C η hη hη1).mul
    (LambertDigits.Additive.Model.TameParameters.I_div_J_tendsto C hη hη1)
  simp only [mul_one] at hh
  apply hh.congr'
  filter_upwards [LambertDigits.Additive.Model.TameParameters.eventually_x0_lt_ell C] with Y hm
  have hI : (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) ≠ 0 := by
    have hL : 0 < LambertDigits.Additive.Model.TameParameters.LPrime C Y := by
      unfold LambertDigits.Additive.Model.TameParameters.LPrime
      omega
    exact_mod_cast (Nat.mul_pos (M_pos Y hη hη1) hL).ne'
  exact div_mul_div_cancel₀ hI

def hitDeficitRate (C : ℕ) (Y η : ℝ) : ℝ :=
  (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) / LambertDigits.Additive.Model.TameParameters.J C Y η -
    ((centralSources C Y η).card : ℝ) / LambertDigits.Additive.Model.TameParameters.J C Y η +
  ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) / LambertDigits.Additive.Model.TameParameters.J C Y η) *
    badClassMass C Y + deletionMass C Y η +
  (((centralSources C Y η).card : ℝ) / LambertDigits.Additive.Model.TameParameters.J C Y η) *
    (Real.exp (ActiveSourceModel.mean d.factors.P₀ Y) / (2 : ℝ) ^ poissonTailCut Y)

theorem hitDeficitRate_tendsto (C : ℕ) (η : ℝ) (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    Tendsto (fun Y => hitDeficitRate d C Y η) atTop (𝓝 0) := by
  have hη1 : η ≤ 1 := by linarith
  have hI := LambertDigits.Additive.Model.TameParameters.I_div_J_tendsto C hη hη1
  have hZ := central_div_J_tendsto C η hη hη1
  simpa only [sub_self, mul_zero, add_zero, hitDeficitRate] using
    (((hI.sub hZ).add (hI.mul (badClassMass_tendsto C))).add
      (deletionMass_tendsto C η hη hηhalf)).add (hZ.mul d.activeTail_tendsto)

/-- Uniform in every admissible source coupling: choosing a coupling does
not alter the deterministic error rate or the independent Poisson tail. -/
theorem hitMean_deficit_le_rate (r C : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    (Y η : ℝ) (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y)
    (hsmall : t * (DataSourceModel.bound d * poissonTailCut Y) + (t * DataSourceModel.bound d + C) * w Y + d.initialExponent ≤
      r * LambertDigits.Additive.Model.TameParameters.x0 C Y) :
    0 ≤ ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) - hitMean d r C Y η K) /
      LambertDigits.Additive.Model.TameParameters.J C Y η ∧
    ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) - hitMean d r C Y η K) /
      LambertDigits.Additive.Model.TameParameters.J C Y η ≤ hitDeficitRate d C Y η := by
  have hh := hitMean_deficit_le d r C (poissonTailCut Y) hr hC Y η K hdQ hsmall
  refine ⟨div_nonneg hh.1 (Nat.cast_nonneg _), ?_⟩
  have hbound := div_le_div_of_nonneg_right hh.2
    (Nat.cast_nonneg (LambertDigits.Additive.Model.TameParameters.J C Y η) : (0 : ℝ) ≤ _)
  exact hbound.trans_eq (by
    unfold hitDeficitRate LambertDigits.Additive.Model.TameModel.deletionMass
    ring)

theorem hitMean_deficit_eventually (r C : ℕ) (hr : 0 < r)
    (hC : d.C ≤ (C : ℝ)) (htC : 2 * (t * DataSourceModel.bound d) ≤ C)
    (η : ℝ) (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s,
      0 ≤ ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) - hitMean d r C Y η K) /
        LambertDigits.Additive.Model.TameParameters.J C Y η ∧
      ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) - hitMean d r C Y η K) /
        LambertDigits.Additive.Model.TameParameters.J C Y η ≤ ε := by
  filter_upwards [d.eventually_central_margin hr htC,
    (hitDeficitRate_tendsto d C η hη hηhalf).eventually (ge_mem_nhds hε),
    lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1]
      with Y hsmall hrate hlam hnu
  intro K
  rw [Nat.mul_assoc] at hsmall
  have hdQ : ∀ a ∈ words Y η, a ∣ Q Y := by
    intro a ha
    exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos ha)
      ((dilations_le ha).trans (le_self_pow (Nat.succ_le_of_lt (D_pos Y))
        (by decide : (2 : ℕ) ≠ 0)))
  have hh := hitMean_deficit_le_rate d r C hr hC Y η K hdQ hsmall
  exact ⟨hh.1, hh.2.trans hrate⟩

#print axioms central_div_J_tendsto
#print axioms hitDeficitRate_tendsto
#print axioms hitMean_deficit_eventually
end LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
