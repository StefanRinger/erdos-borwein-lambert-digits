import LambertDigits.NumberFields.Galois.ResonanceEmptyIntensityBound
import LambertDigits.NumberFields.Galois.ResonanceEmptyRates
import LambertDigits.NumberFields.Galois.ResonanceEmptyBound
import LambertDigits.NumberFields.Galois.ResonanceKernelNormalization
import LambertDigits.Probability.Coupling.FiniteContracts

/-!
# Model empty cells with main term exp(−δ)

This applies the existing finite void theorem to the actual support-filtered
field. No circle-law or correlation assumption is needed. The arithmetic
restoration is outside this model conclusion.
-/

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model
open scoped Topology BigOperators Classical

namespace LambertDigits.NumberFields.Galois.PartiallyActiveEmptyField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
variable {c t : ℕ} (d : PartiallyActiveData c t)

def degree (r C : ℕ) (Y : ℝ) : ℕ :=
  2 * (d.initialExponent + C * smallBudget Y + r) + 1

def degreeFactor (r C : ℕ) : ℕ := 2 * (d.initialExponent + r) + C + 1

theorem degree_le_paper (r C : ℕ) (Y : ℝ) :
    (degree d r C Y : ℝ) ≤ (degreeFactor d r C : ℝ) * (2 * B1 Y + 1) := by
  simpa only [degree, degreeFactor, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    KernelNormalization.degree_bound (d.initialExponent + r) C Y

theorem field_normBudget (r C : ℕ) {A Y η : ℝ} (hA : 0 ≤ A)
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y)
    (hm : LambertDigits.Additive.Model.TameParameters.x0 C Y < ell Y)
    (hratio : (LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) /
      (ell Y - LambertDigits.Additive.Model.TameParameters.x0 C Y : ℕ) ≤ 2)
    (hdichte : divisorDensity (D Y) ≤ A * rhoMajorant Y)
    (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s) :
    (field d r C Y η good K).Kbar / LambertDigits.Additive.Model.TameParameters.J C Y η ≤
      normBudget A η Y := by
  have hη1 : η ≤ 1 := by linarith
  apply KernelNormalization.budget_denominator (field d r C Y η good K) hA hη
    (by exact_mod_cast LambertDigits.Additive.Model.TameParameters.J_pos C Y hη hη1 hm)
    (LambertDigits.Additive.Model.TameModel.candidates_div_j_le C Y η hη hη1 hm hratio) hdichte
  exact field_budget_density d r C Y η hηhalf hdQ good K

theorem field_normDegreeBudget (r C : ℕ) {A Y η : ℝ} (hA : 0 ≤ A)
    (hη : 0 < η) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s)
    (hK : (field d r C Y η good K).Kbar / LambertDigits.Additive.Model.TameParameters.J C Y η ≤
      normBudget A η Y) :
    (degree d r C Y : ℝ) * (field d r C Y η good K).Kbar /
      LambertDigits.Additive.Model.TameParameters.J C Y η ≤ normCodegreeBudget ((degreeFactor d r C : ℝ) * A) η Y := by
  have hkn : 0 ≤ (field d r C Y η good K).Kbar / LambertDigits.Additive.Model.TameParameters.J C Y η :=
    div_nonneg (field d r C Y η good K).Kbar_nonneg (Nat.cast_nonneg _)
  have hh := mul_le_mul (degree_le_paper d r C Y) hK hkn
    (by unfold B1; positivity : 0 ≤ (degreeFactor d r C : ℝ) * (2 * B1 Y + 1))
  calc
    _ = (degree d r C Y : ℝ) * ((field d r C Y η good K).Kbar /
        LambertDigits.Additive.Model.TameParameters.J C Y η) := by ring
    _ ≤ ((degreeFactor d r C : ℝ) * (2 * B1 Y + 1)) * normBudget A η Y := hh
    _ = _ := by unfold normCodegreeBudget normBudget; ring

/-- The original finite kernel, with all its arithmetic and atom bounds
discharged for the actual whole-height field. Uniform in good and K. -/
theorem model_void_eventually (r C : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ good : Fin (Q Y) → Prop,
      ∀ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
        Real.exp (-d.supportDensity) - ε ≤ (field d r C Y η good K).empty := by
  obtain ⟨A, hA, hTeiler⟩ := LambertDigits.Arithmetic.Model.divisor_density_lemma_a5
  obtain ⟨B, hB, e, he, hlast⟩ := empty_lower_bound_at_support_intensity
    LambertDigits.Probability.Coupling.core_empty_contract (LambertDigits.Resonance.ZeroBlocks.supportDensity_nonneg d.factors.coeff)
    (LambertDigits.Resonance.ZeroBlocks.supportDensity_le_one d.factors.coeff) ε hε
  have hη1 : η ≤ 1 := by linarith
  have hB0 : 0 < B := by linarith
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hratio := (LambertDigits.Additive.Model.TameParameters.normalization_tendsto C).eventually
    (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hS : ∀ᶠ Y : ℝ in atTop, ∀ p ∈ d.factors.S₀, p ≤ D Y :=
    (Finset.eventually_all _).mpr (fun p _ => D_tendsto.eventually_ge_atTop p)
  have hdel := (normDelta_tendsto ((degreeFactor d r C : ℝ) * A) η B).eventually
    (ge_mem_nhds he)
  have hs2 := (ActiveSourceModel.scaled_S2_majorant_tendsto d.factors.κ₀_pos
    d.factors.active_mertens hrR A η).eventually
      (ge_mem_nhds (by positivity : 0 < e / (4 * B)))
  have hatom := (ActiveSourceModel.scaled_eta_tendsto d.factors.κ₀_pos
    d.factors.active_mertens (r : ℝ)).eventually (ge_mem_nhds (Real.exp_pos (-6)))
  filter_upwards [hS, D_tendsto.eventually_ge_atTop 3,
    lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 16,
    LambertDigits.Additive.Model.TameParameters.eventually_x0_lt_ell C, hratio, hdel, hs2, hatom,
    ActiveSourceModel.eventually_log_scaled_half d.factors.κ₀_pos
      d.factors.active_mertens hrR,
    (ActiveSourceModel.mean_tendsto d.factors.κ₀_pos
      d.factors.active_mertens).eventually_ge_atTop 2,
    field_b_eventually_le_density d r C hη hη1 e he]
      with Y hSY hD hlam hν hm hratioY hdelY hs2Y hatomY hlog hμ hb
  intro good K
  have hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y := by
    intro a ha haD
    exact dvd_Q_of_le_D_sq hlam (by linarith) ha
      (haD.trans (le_self_pow (Nat.succ_le_of_lt (D_pos Y)) (by decide : (2 : ℕ) ≠ 0)))
  have hJ := LambertDigits.Additive.Model.TameParameters.J_pos C Y hη hη1 hm
  have hI : (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) /
      LambertDigits.Additive.Model.TameParameters.J C Y η ≤ 2 := by
    rw [LambertDigits.Additive.Model.TameParameters.normalization_eq C Y η hη hη1 hm]
    exact hratioY
  have hK := field_normBudget d r C hA.le hη hηhalf hdQ hm hratioY (hTeiler _ hD) good K
  have hcK := field_normDegreeBudget d r C hA.le hη good K hK
  have hηa : 0 < (r : ℝ) * ActiveSourceModel.eta d.factors.P₀ Y := mul_pos hrR hlog.1
  have hden : 0 < Real.log (1 / ((r : ℝ) * ActiveSourceModel.eta d.factors.P₀ Y)) := by
    linarith [hlog.2.1, hlog.2.2]
  have hm1 : 0 ≤ m1 Y := Real.rpow_nonneg (by linarith) _
  have hS2 := S2_norm_le (field d r C Y η good K) (LambertDigits.Additive.Model.TameParameters.I C Y η)
    (mStar Y) (normBudget_nonneg hA.le hη Y) hK (Nat.floor_le hm1) hm1 hI hden
  have hDelta := delta_norm_le (field d r C Y η good K)
    (LambertDigits.Additive.Model.TameParameters.I C Y η) (degree d r C Y) hJ hB0.le
    (norm_codegree_budget_nonneg (mul_nonneg (Nat.cast_nonneg _) hA.le) hη Y) hI hcK
  have hscaled : 4 * B * (field d r C Y η good K).s2Star
      (LambertDigits.Additive.Model.TameParameters.I C Y η) (mStar Y)
      ((r : ℝ) * ActiveSourceModel.eta d.factors.P₀ Y) /
        LambertDigits.Additive.Model.TameParameters.J C Y η ≤ e := by
    have hh := mul_le_mul_of_nonneg_left (hS2.trans hs2Y) (by positivity : 0 ≤ 4 * B)
    calc
      _ = (4 * B) * ((field d r C Y η good K).s2Star
          (LambertDigits.Additive.Model.TameParameters.I C Y η) (mStar Y)
          ((r : ℝ) * ActiveSourceModel.eta d.factors.P₀ Y) /
            LambertDigits.Additive.Model.TameParameters.J C Y η) := by ring
      _ ≤ (4 * B) * (e / (4 * B)) := hh
      _ = e := by field_simp
  exact hlast (field d r C Y η good K) (LambertDigits.Additive.Model.TameParameters.I C Y η)
    (degree d r C Y) (mStar Y) (arrayMultiplicity C Y η good)
    (field_geometry d r C hr hC Y η hηhalf hSY hdQ good K) hJ
    ((r : ℝ) * ActiveSourceModel.eta d.factors.P₀ Y) hηa hatomY
    (field_atom d r C hr Y η good K hμ) (field d r C Y η good K).Kbar_nonneg
    (hb good K) (hDelta.trans hdelY) hscaled

#print axioms model_void_eventually
end LambertDigits.NumberFields.Galois.PartiallyActiveEmptyField
