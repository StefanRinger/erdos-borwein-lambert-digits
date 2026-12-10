import LambertDigits.NumberFields.Galois.ResonanceResidueClassesField
import LambertDigits.NumberFields.Galois.ResonanceHitsBound
import LambertDigits.NumberFields.Galois.ResonanceCouplingMean

/-! # The actual first moment of the joint residue-class marking -/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical
namespace LambertDigits.NumberFields.Galois.ResidueClassField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem original_expectation (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s)
    (s : Fin (Q Y))
    (f : (Fin (k C Y) → Finset (Fin (cellCount r C Y η))) → ℝ) :
    (PartiallyActiveField.field d r C Y η good K).expectation s f =
      (K s).law.mean (fun nz => f (modelPath d r C Y η good s nz)) :=
  ActiveSourceModel.read_mean (K s) (fun i => read C Y η good s i.val)
    (fun y i => sourceList d r C Y η good s i (y i)) f

theorem f_target_eq_hit_mean (r C L : ℕ) (hL : 0 < L) (htL : t ∣ L)
    (hdiv : ∀ n : ℕ, t ∣ d.exponent n) (Y η : ℝ)
    (hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s) :
    (PartiallyActiveMarkField.field d r C Y η (goodClass C Y) K
      (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η)).fTarget
        (target (t := t) r C L Y η) = ((t : ℝ) / (r * L)) * hitMean d r C Y η K := by
  rw [f_target_eq_hits d r C L hL htL hdiv Y η hdQ]
  simp only [original_expectation, hitMean]
  rfl

theorem first_moment {r L : ℕ} (hr : 0 < r) (hL : 0 < L) (htL : t ∣ L)
    (hdiv : ∀ n : ℕ, t ∣ d.exponent n) (C : ℕ) (hC : d.C ≤ (C : ℝ))
    (htC : 2 * t ≤ C) {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, ReadField (Fin (Q Y)) (cellCount r C Y η * L) (k C Y))
    (hmodel : ∀ᶠ Y in l,
      ∃ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
        F Y = PartiallyActiveMarkField.field d r C Y η (goodClass C Y) K
          (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η)) :
    Tendsto (fun Y => (F Y).fTarget (target (t := t) r C L Y η) /
      LambertDigits.Additive.Model.TameParameters.J C Y η) l (𝓝 ((t : ℝ) / (r * L))) := by
  let ρ := (t : ℝ) / (r * L)
  have hρ : 0 < ρ := div_pos (by exact_mod_cast d.one_le_t)
    (mul_pos (by exact_mod_cast hr) (by exact_mod_cast hL))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (4 * ρ)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hI := ((LambertDigits.Additive.Model.TameParameters.I_div_J_tendsto C hη (by linarith)).eventually
    (Metric.ball_mem_nhds 1 hδ)).filter_mono hl
  filter_upwards [hmodel, hI,
    (hitMean_deficit_eventually d r C hr hC htC η hη hηhalf δ hδ).filter_mono hl,
    (lambda_tendsto.eventually_ge_atTop 1).filter_mono hl,
    (nu_tendsto.eventually_ge_atTop 1).filter_mono hl]
      with Y hmodel hI hdef hlam hnu
  obtain ⟨K, hF⟩ := hmodel
  rw [hF]
  have hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y := by
    intro a ha haD
    exact dvd_Q_of_le_D_sq hlam hnu ha
      (haD.trans (le_self_pow (Nat.succ_le_of_lt (D_pos Y)) (by decide : (2 : ℕ) ≠ 0)))
  rw [f_target_eq_hit_mean d r C L hL htL hdiv Y η hdQ K, Real.dist_eq]
  have hI' : |(LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) /
      LambertDigits.Additive.Model.TameParameters.J C Y η - 1| < δ := by
    simpa only [Metric.mem_ball, Real.dist_eq] using hI
  have hloss := hdef K
  have hid : ρ * hitMean d r C Y η K / LambertDigits.Additive.Model.TameParameters.J C Y η - ρ =
      ρ * (((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) /
        LambertDigits.Additive.Model.TameParameters.J C Y η - 1) -
        ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) - hitMean d r C Y η K) /
          LambertDigits.Additive.Model.TameParameters.J C Y η) := by ring
  change |ρ * hitMean d r C Y η K / LambertDigits.Additive.Model.TameParameters.J C Y η - ρ| < ε
  rw [hid, abs_mul, abs_of_pos hρ]
  have hh := abs_sub_le ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) /
      LambertDigits.Additive.Model.TameParameters.J C Y η - 1) 0
    (((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) - hitMean d r C Y η K) /
      LambertDigits.Additive.Model.TameParameters.J C Y η)
  simp only [sub_zero, zero_sub, abs_neg, abs_of_nonneg hloss.1] at hh
  have hb : |((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) /
      LambertDigits.Additive.Model.TameParameters.J C Y η - 1) -
      ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) - hitMean d r C Y η K) /
        LambertDigits.Additive.Model.TameParameters.J C Y η| ≤ 2 * δ := by linarith
  have hprod := mul_le_mul_of_nonneg_left hb hρ.le
  have he : ρ * (2 * δ) = ε / 2 := by dsimp only [δ]; field_simp; ring
  rw [he] at hprod
  exact hprod.trans_lt (by linarith)

#print axioms f_target_eq_hit_mean
#print axioms first_moment
end LambertDigits.NumberFields.Galois.ResidueClassField
