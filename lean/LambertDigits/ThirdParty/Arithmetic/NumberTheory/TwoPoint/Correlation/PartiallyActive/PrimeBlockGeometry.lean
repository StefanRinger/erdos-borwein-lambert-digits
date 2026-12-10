/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.Normalization
import LambertDigits.PrimeInputs.PrimeBlockDistance
import LambertDigits.Correlation.Natural.Definitions

/-!
# Finite two-phase geometry for partially active prime blocks

Paper: `as:half-cutoff` (Lemma E.13).

The active and inactive prime sums may have arbitrary individual phases.
Only their norms and their combined twist sum enter this finite argument.
No analytic cancellation or distance estimate is assumed here.

-/

noncomputable section

open scoped BigOperators Classical

namespace LambertDigits.Correlation.Construction

/-- Paper: as:half-cutoff (Lemma E.13), finite two-phase geometry. -/
theorem twoPhase_realPart_le (z a b : ℂ) (hz : ‖z‖ = 1)
    (m₀ m₁ : ℝ) (ha : ‖a‖ ≤ m₀) (hb : ‖b‖ ≤ m₁) :
    (z * a + b).re ≤ ‖a + b‖ + 2 * min m₀ m₁ := by
  have hz₀ : ‖z - 1‖ ≤ 2 := by
    calc
      ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hz, norm_one]; norm_num
  have hz₁ : ‖(1 : ℂ) - z‖ ≤ 2 := by
    simpa only [norm_sub_rev] using hz₀
  rcases le_total m₀ m₁ with hm | hm
  · rw [min_eq_left hm]
    calc
      (z * a + b).re ≤ ‖z * a + b‖ := Complex.re_le_norm _
      _ = ‖(a + b) + (z - 1) * a‖ := by congr 1; ring
      _ ≤ ‖a + b‖ + ‖(z - 1) * a‖ := norm_add_le _ _
      _ ≤ ‖a + b‖ + 2 * m₀ := by
        rw [norm_mul]
        exact add_le_add le_rfl
          (mul_le_mul hz₀ ha (norm_nonneg _) (by norm_num))
  · rw [min_eq_right hm]
    calc
      (z * a + b).re ≤ ‖z * a + b‖ := Complex.re_le_norm _
      _ = ‖z * (a + b) + (1 - z) * b‖ := by congr 1; ring
      _ ≤ ‖z * (a + b)‖ + ‖(1 - z) * b‖ := norm_add_le _ _
      _ ≤ ‖a + b‖ + 2 * m₁ := by
        rw [norm_mul, norm_mul, hz, one_mul]
        exact add_le_add le_rfl
          (mul_le_mul hz₁ hb (norm_nonneg _) (by norm_num))

/-- Paper: as:half-cutoff (Lemma E.13), the minimum is the mass imbalance. -/
theorem mass_sub_twice_min (m m₀ : ℝ) :
    m - 2 * min m₀ (m - m₀) = |m - 2 * m₀| := by
  rcases le_total m₀ (m - m₀) with h | h
  · rw [min_eq_left h, abs_of_nonneg (by linarith : 0 ≤ m - 2 * m₀)]
  · rw [min_eq_right h, abs_of_nonpos (by linarith : m - 2 * m₀ ≤ 0)]
    ring

/-- Paper: as:twists (Lemma E.14), the twist sum on an arbitrary finite set. -/
def finitePrimeTwistSum {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    (P : Finset ℕ) : ℂ :=
  ∑ p ∈ P, (χ (p : ZMod q) * LambertDigits.PrimeInputs.archPhase t p) / (p : ℂ)

/-- Paper: as:half-cutoff (Lemma E.13), the trivial norm bound on either phase. -/
theorem norm_finitePrimeTwistSum_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (P : Finset ℕ) :
    ‖finitePrimeTwistSum χ t P‖ ≤ ∑ p ∈ P, (p : ℝ)⁻¹ := by
  unfold finitePrimeTwistSum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  simp only [norm_div, norm_mul, LambertDigits.PrimeInputs.norm_archPhase, mul_one,
    Complex.norm_natCast]
  simpa only [one_div] using
    div_le_div_of_nonneg_right (χ.norm_le_one (p : ZMod q)) (Nat.cast_nonneg p : (0 : ℝ) ≤ p)

/-- Paper: as:half-cutoff (Lemma E.13), exact distance decomposition into the
active and inactive prime sums. -/
theorem sum_primeDistance_eq_twoPhase {g : ℕ → ℂ} {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t θ : ℝ) (P : Finset ℕ) (P₀ : Set ℕ)
    (hg : ∀ p ∈ P, g p = if p ∈ P₀ then LambertDigits.Correlation.Interface.ePhase θ else 1) :
    (∑ p ∈ P, LambertDigits.PrimeInputs.distanceSummand g χ t p) =
      (∑ p ∈ P, (p : ℝ)⁻¹) -
        (LambertDigits.Correlation.Interface.ePhase θ *
            star (finitePrimeTwistSum χ t (P.filter (fun p => p ∈ P₀))) +
          star (finitePrimeTwistSum χ t (P.filter (fun p => p ∉ P₀)))).re := by
  have hzero : LambertDigits.Collision.ePhase 0 = 1 := by simp [LambertDigits.Collision.ePhase]
  have hactive : ∀ p ∈ P.filter (fun p => p ∈ P₀),
      g p = LambertDigits.Collision.ePhase θ := by
    intro p hp
    obtain ⟨hp, hp₀⟩ := Finset.mem_filter.mp hp
    simpa only [hp₀, ↓reduceIte, LambertDigits.Correlation.Natural.ePhase_eq_ePhase] using hg p hp
  have hinactive : ∀ p ∈ P.filter (fun p => p ∉ P₀),
      g p = LambertDigits.Collision.ePhase 0 := by
    intro p hp
    obtain ⟨hp, hp₀⟩ := Finset.mem_filter.mp hp
    simpa only [hp₀, ↓reduceIte, hzero] using hg p hp
  have hmass := Finset.sum_filter_add_sum_filter_not P
    (fun p => p ∈ P₀) (fun p => (p : ℝ)⁻¹)
  calc
    (∑ p ∈ P, LambertDigits.PrimeInputs.distanceSummand g χ t p) =
        (∑ p ∈ P.filter (fun p => p ∈ P₀), LambertDigits.PrimeInputs.distanceSummand g χ t p) +
          ∑ p ∈ P.filter (fun p => p ∉ P₀), LambertDigits.PrimeInputs.distanceSummand g χ t p :=
      (Finset.sum_filter_add_sum_filter_not P (fun p => p ∈ P₀)
        (fun p => LambertDigits.PrimeInputs.distanceSummand g χ t p)).symm
    _ = _ := by
      rw [LambertDigits.PrimeInputs.sum_distance_summand_eq_mass_sub_re χ t θ _ hactive,
        LambertDigits.PrimeInputs.sum_distance_summand_eq_mass_sub_re χ t 0 _ hinactive]
      rw [← hmass]
      simp only [finitePrimeTwistSum, LambertDigits.Correlation.Natural.ePhase_eq_ePhase, hzero, one_mul,
        Complex.add_re]
      ring

/-- Paper: as:half-cutoff (Lemma E.13), the finite two-phase block inequality. -/
theorem twoPhase_primeDistance_lower {g : ℕ → ℂ} {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t θ : ℝ) (P : Finset ℕ) (P₀ : Set ℕ)
    (hg : ∀ p ∈ P, g p = if p ∈ P₀ then LambertDigits.Correlation.Interface.ePhase θ else 1) :
    (∑ p ∈ P, (p : ℝ)⁻¹) - ‖finitePrimeTwistSum χ t P‖ -
        2 * min (∑ p ∈ P.filter (fun p => p ∈ P₀), (p : ℝ)⁻¹)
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
  have hgeom := twoPhase_realPart_le (LambertDigits.Correlation.Interface.ePhase θ)
    (star (finitePrimeTwistSum χ t (P.filter (fun p => p ∈ P₀))))
    (star (finitePrimeTwistSum χ t (P.filter (fun p => p ∉ P₀))))
    hphase _ _ hactive hinactive
  rw [← star_add, hsplit, norm_star, hinactiveMass] at hgeom
  rw [sum_primeDistance_eq_twoPhase χ t θ P P₀ hg]
  linarith

#print axioms twoPhase_realPart_le
#print axioms mass_sub_twice_min
#print axioms norm_finitePrimeTwistSum_le
#print axioms sum_primeDistance_eq_twoPhase
#print axioms twoPhase_primeDistance_lower

end LambertDigits.Correlation.Construction
