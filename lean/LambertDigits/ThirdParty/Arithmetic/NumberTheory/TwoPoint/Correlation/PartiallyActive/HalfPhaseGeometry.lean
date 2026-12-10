/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PrimeBlockGeometry
import LambertDigits.PrimeInputs.PrimePhases

/-! Sharp finite two-phase geometry at and away from the half frequency. -/
noncomputable section
open scoped BigOperators Classical
namespace LambertDigits.Correlation.Construction

/-- Paper: lem:half-distance (Lemma E.15), the exact unit-phase separation factor. -/
theorem twoPhase_realPart_le_separation (z a b : ℂ) (hz : ‖z‖ = 1)
    (m₀ m₁ : ℝ) (ha : ‖a‖ ≤ m₀) (hb : ‖b‖ ≤ m₁) :
    (z * a + b).re ≤ ‖a + b‖ + ‖z - 1‖ * min m₀ m₁ := by
  rcases le_total m₀ m₁ with hm | hm
  · rw [min_eq_left hm]
    calc
      (z * a + b).re ≤ ‖z * a + b‖ := Complex.re_le_norm _
      _ = ‖(a + b) + (z - 1) * a‖ := by congr 1; ring
      _ ≤ ‖a + b‖ + ‖(z - 1) * a‖ := norm_add_le _ _
      _ ≤ ‖a + b‖ + ‖z - 1‖ * m₀ := by
        rw [norm_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (norm_nonneg (z - 1)))
  · rw [min_eq_right hm]
    calc
      (z * a + b).re ≤ ‖z * a + b‖ := Complex.re_le_norm _
      _ = ‖z * (a + b) + (1 - z) * b‖ := by congr 1; ring
      _ ≤ ‖z * (a + b)‖ + ‖(1 - z) * b‖ := norm_add_le _ _
      _ ≤ ‖a + b‖ + ‖z - 1‖ * m₁ := by
        rw [norm_mul, norm_mul, hz, one_mul, norm_sub_rev (1 : ℂ) z]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (norm_nonneg (z - 1)))

/-- Paper: lem:half-distance (Lemma E.15), exact trigonometric expression for phase separation. -/
theorem norm_ePhase_sub_one (θ : ℝ) :
    ‖LambertDigits.Correlation.Interface.ePhase θ - 1‖ = 2 * |Real.sin (Real.pi * θ)| := by
  calc
    ‖LambertDigits.Correlation.Interface.ePhase θ - 1‖ =
        ‖Complex.exp (Complex.I * ((2 * Real.pi * θ : ℝ) : ℂ)) - 1‖ := by
      simp only [LambertDigits.Correlation.Interface.ePhase, mul_comm]
    _ = ‖2 * Real.sin ((2 * Real.pi * θ) / 2)‖ :=
      Complex.norm_exp_I_mul_ofReal_sub_one _
    _ = _ := by
      rw [show (2 * Real.pi * θ) / 2 = Real.pi * θ by ring,
        Real.norm_eq_abs, abs_mul]
      norm_num

/-- Paper: lem:half-distance (Lemma E.15), the half-frequency deficit is quadratic
    in the distance from every half integer. -/
theorem halfPhase_sine_deficit {δ θ : ℝ} (hδ : 0 ≤ δ)
    (hgap : LambertDigits.Correlation.Interface.DistanceAtLeast δ (θ - 1 / 2)) :
    2 * δ ^ (2 : ℕ) ≤ 1 - |Real.sin (Real.pi * θ)| := by
  have hcos := LambertDigits.PrimeInputs.phase_cos_lower hδ hgap
  rw [show 2 * Real.pi * (θ - 1 / 2) = 2 * (Real.pi * θ) - Real.pi by ring,
    Real.cos_sub_pi, Real.cos_two_mul_eq_one_sub] at hcos
  have hs := sq_abs (Real.sin (Real.pi * θ))
  nlinarith [sq_nonneg (1 - |Real.sin (Real.pi * θ)|)]

/-- Paper: lem:half-distance (Lemma E.15), the corresponding sharp unit-phase norm bound. -/
theorem halfPhase_norm_separation {δ θ : ℝ} (hδ : 0 ≤ δ)
    (hgap : LambertDigits.Correlation.Interface.DistanceAtLeast δ (θ - 1 / 2)) :
    ‖LambertDigits.Correlation.Interface.ePhase θ - 1‖ ≤ 2 - 4 * δ ^ (2 : ℕ) := by
  rw [norm_ePhase_sub_one]
  linarith [halfPhase_sine_deficit hδ hgap]

/-- Paper: lem:half-distance (Lemma E.15), the sharp finite two-phase block inequality. -/
theorem twoPhase_primeDistance_lower_sharp {g : ℕ → ℂ} {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t θ : ℝ) (P : Finset ℕ) (P₀ : Set ℕ)
    (hg : ∀ p ∈ P, g p = if p ∈ P₀ then LambertDigits.Correlation.Interface.ePhase θ else 1) :
    (∑ p ∈ P, (p : ℝ)⁻¹) - ‖finitePrimeTwistSum χ t P‖ -
        ‖LambertDigits.Correlation.Interface.ePhase θ - 1‖ * min (∑ p ∈ P.filter (fun p => p ∈ P₀), (p : ℝ)⁻¹)
          ((∑ p ∈ P, (p : ℝ)⁻¹) -
            ∑ p ∈ P.filter (fun p => p ∈ P₀), (p : ℝ)⁻¹) ≤
      ∑ p ∈ P, LambertDigits.PrimeInputs.distanceSummand g χ t p := by
  have hmass := Finset.sum_filter_add_sum_filter_not P
    (fun p => p ∈ P₀) (fun p => (p : ℝ)⁻¹)
  have hinactiveMass : (∑ p ∈ P.filter (fun p => p ∉ P₀), (p : ℝ)⁻¹) =
      (∑ p ∈ P, (p : ℝ)⁻¹) -
        ∑ p ∈ P.filter (fun p => p ∈ P₀), (p : ℝ)⁻¹ := by linarith
  have hsplit : finitePrimeTwistSum χ t (P.filter (fun p => p ∈ P₀)) +
      finitePrimeTwistSum χ t (P.filter (fun p => p ∉ P₀)) =
        finitePrimeTwistSum χ t P :=
    Finset.sum_filter_add_sum_filter_not P (fun p => p ∈ P₀) _
  have hphase : ‖LambertDigits.Correlation.Interface.ePhase θ‖ = 1 := LambertDigits.PrimeInputs.norm_ePhase θ
  have hactive : ‖star (finitePrimeTwistSum χ t (P.filter (fun p => p ∈ P₀)))‖ ≤
      ∑ p ∈ P.filter (fun p => p ∈ P₀), (p : ℝ)⁻¹ := by
    rw [norm_star]
    exact norm_finitePrimeTwistSum_le χ t _
  have hinactive : ‖star (finitePrimeTwistSum χ t (P.filter (fun p => p ∉ P₀)))‖ ≤
      ∑ p ∈ P.filter (fun p => p ∉ P₀), (p : ℝ)⁻¹ := by
    rw [norm_star]
    exact norm_finitePrimeTwistSum_le χ t _
  have hgeom := twoPhase_realPart_le_separation (LambertDigits.Correlation.Interface.ePhase θ)
    (star (finitePrimeTwistSum χ t (P.filter (fun p => p ∈ P₀))))
    (star (finitePrimeTwistSum χ t (P.filter (fun p => p ∉ P₀))))
    hphase _ _ hactive hinactive
  rw [← star_add, hsplit, norm_star, hinactiveMass] at hgeom
  rw [sum_primeDistance_eq_twoPhase χ t θ P P₀ hg]
  linarith

/-- Paper: lem:half-distance (Lemma E.15), a finite block away from the half frequency.
No active density or cancellation assumption is needed for this geometric step. -/
theorem halfAway_primeDistance_lower {g : ℕ → ℂ} {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t θ : ℝ) (P : Finset ℕ) (P₀ : Set ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : LambertDigits.Correlation.Interface.DistanceAtLeast δ (θ - 1 / 2))
    (hg : ∀ p ∈ P, g p = if p ∈ P₀ then LambertDigits.Correlation.Interface.ePhase θ else 1) :
    2 * δ ^ (2 : ℕ) * (∑ p ∈ P, (p : ℝ)⁻¹) - ‖finitePrimeTwistSum χ t P‖ ≤
      ∑ p ∈ P, LambertDigits.PrimeInputs.distanceSummand g χ t p := by
  have hsharp := twoPhase_primeDistance_lower_sharp χ t θ P P₀ hg
  rw [norm_ePhase_sub_one] at hsharp
  have hmass : 0 ≤ ∑ p ∈ P, (p : ℝ)⁻¹ := by
    exact Finset.sum_nonneg fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p)
  have hmin : 2 * min (∑ p ∈ P.filter (fun p => p ∈ P₀), (p : ℝ)⁻¹)
      ((∑ p ∈ P, (p : ℝ)⁻¹) -
        ∑ p ∈ P.filter (fun p => p ∈ P₀), (p : ℝ)⁻¹) ≤
      ∑ p ∈ P, (p : ℝ)⁻¹ := by
    have hl := min_le_left (∑ p ∈ P.filter (fun p => p ∈ P₀), (p : ℝ)⁻¹)
      ((∑ p ∈ P, (p : ℝ)⁻¹) -
        ∑ p ∈ P.filter (fun p => p ∈ P₀), (p : ℝ)⁻¹)
    have hr := min_le_right (∑ p ∈ P.filter (fun p => p ∈ P₀), (p : ℝ)⁻¹)
      ((∑ p ∈ P, (p : ℝ)⁻¹) -
        ∑ p ∈ P.filter (fun p => p ∈ P₀), (p : ℝ)⁻¹)
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hmin (abs_nonneg (Real.sin (Real.pi * θ)))
  have hdeficit := mul_le_mul_of_nonneg_right (halfPhase_sine_deficit hδ hgap) hmass
  nlinarith

#check @twoPhase_primeDistance_lower_sharp
#print axioms twoPhase_primeDistance_lower_sharp
#check @halfAway_primeDistance_lower
#print axioms halfAway_primeDistance_lower

#check @twoPhase_realPart_le_separation
#print axioms twoPhase_realPart_le_separation
#check @norm_ePhase_sub_one
#print axioms norm_ePhase_sub_one
#check @halfPhase_sine_deficit
#print axioms halfPhase_sine_deficit
#check @halfPhase_norm_separation
#print axioms halfPhase_norm_separation
end LambertDigits.Correlation.Construction
