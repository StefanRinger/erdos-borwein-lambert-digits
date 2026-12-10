import LambertDigits.Correlation.Natural.FrequencyTwist
import LambertDigits.Correlation.Natural.FrequencyThreshold

/-! # Correlation at the half-threshold and finite frequency extrapolation

The technically local half-correlation contract is an established
specialization of Correlation to modulus one and a positive shift.
The subsequent extrapolation uses only the established finite phase
algebra; its moment input remains visible as a concrete finite inequality.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Correlation.Natural

/-- A local specialization of Correlation at a fixed outer scale.
-/
def halfCorrelation (A X a C : ℝ) : Prop :=
  ∀ (g₁ g₂ : ℕ → ℂ) (ϑ : ℝ),
    LambertDigits.Correlation.Interface.UnitBoundedMultiplicative g₁ →
    LambertDigits.Correlation.Interface.UnitBoundedMultiplicative g₂ →
    LambertDigits.Correlation.Interface.FullyActive A X g₁ ϑ →
    LambertDigits.Correlation.Interface.DistanceAtLeast ((1 / 2 : ℝ) * LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ))) ϑ →
    ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ Real.exp (a * Real.sqrt (LambertDigits.Correlation.Interface.lam X)) →
      ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
        ‖LambertDigits.Collision.normalizedCorrelation g₁ g₂ 1 0 (h : ℤ) 0 u‖ ≤
          C * Real.exp (-(a * Real.sqrt (LambertDigits.Correlation.Interface.lam X)))

/-- Modulus one, residue zero, a positive shift and the dyadic interval
are an exact specialization of the general correlation theorem. -/
theorem half_correlation_from_theorem_as (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ A : ℝ, 1 ≤ A → ∃ X₀ : ℝ,
        ∀ X : ℝ, X₀ ≤ X → halfCorrelation A X a C := by
  obtain ⟨a, C, ha, hC, hAS⟩ := hAS
  refine ⟨a, C, ha, hC, ?_⟩
  intro A hA
  obtain ⟨X₀, hAS⟩ := hAS A hA
  refine ⟨X₀, ?_⟩
  intro X hX g₁ g₂ ϑ hg₁ hg₂ hp hgap h hh hh_exp u hu huX
  have hexp : (1 : ℝ) ≤ Real.exp (a * Real.sqrt (LambertDigits.Correlation.Interface.lam X)) :=
    Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg _))
  have hh_int : |((h : ℤ) : ℝ)| ≤ Real.exp (a * Real.sqrt (LambertDigits.Correlation.Interface.lam X)) := by
    simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg h : (0 : ℝ) ≤ (h : ℝ))] using hh_exp
  have hzero : |((0 : ℤ) : ℝ)| ≤ Real.exp (a * Real.sqrt (LambertDigits.Correlation.Interface.lam X)) := by
    simp only [Int.cast_zero, abs_zero]
    exact (by norm_num : (0 : ℝ) ≤ 1).trans hexp
  have hne : (h : ℤ) ≠ 0 := by omega
  have hb := (hAS X hX g₁ g₂ ϑ hg₁ hg₂ hp hgap
    0 (h : ℤ) 0 1 le_rfl (by simpa using hexp) hne hh_int hzero u hu huX).2
  rw [norm_normalized_correlation_eq_prog_sum _ _ _ _ _ _ ((Real.sqrt_nonneg X).trans hu)]
  exact hb

/-- A small frequency buffer suffices: 32 admissible Correlation phases and an
ordinary 32nd moment control the original correlation. The assumption is
a finite moment bound, not a further correlation contract or asymptotic target.
-/
theorem correlation_narrower_boundary
    {A X a C δ₀ s D u : ℝ} {g₁ g₂ : ℕ → ℂ} {ϑ : ℝ} {h : ℕ}
    (hAS : halfCorrelation A X a C) (hC : 0 ≤ C)
    (hg₁ : LambertDigits.Correlation.Interface.UnitBoundedMultiplicative g₁)
    (hg₂ : LambertDigits.Correlation.Interface.UnitBoundedMultiplicative g₂)
    (hp : LambertDigits.Correlation.Interface.FullyActive A X g₁ ϑ)
    (hgap : LambertDigits.Correlation.Interface.DistanceAtLeast δ₀ ϑ)
    (hs : 0 ≤ s)
    (hbuffer : (1 / 2 : ℝ) * LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ)) ≤ δ₀ + s)
    (hsmall : 2 * ((1 / 2 : ℝ) * LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ))) + 32 * s ≤ 1)
    (hh : 1 ≤ h) (hh_exp : (h : ℝ) ≤ Real.exp (a * Real.sqrt (LambertDigits.Correlation.Interface.lam X)))
    (hu : 0 < u) (hu_lower : Real.sqrt X ≤ u) (hu_upper : u ≤ X)
    (hD : 0 ≤ D)
    (hMoment : (∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊2 * u⌋₊,
      (LambertDigits.Arithmetic.Model.omega (n + h) : ℝ) ^ (32 : ℕ)) ≤ D * u) :
    ‖LambertDigits.Collision.normalizedCorrelation g₁ g₂ 1 0 (h : ℤ) 0 u‖ ≤
      (2 : ℝ) ^ (32 : ℕ) * C * Real.exp (-(a * Real.sqrt (LambertDigits.Correlation.Interface.lam X))) +
        (2 * Real.pi * s) ^ (32 : ℕ) * D := by
  let δ := (1 / 2 : ℝ) * LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ))
  obtain ⟨t, hts, ht⟩ : ∃ t : ℝ, |t| ≤ s ∧ ∀ j : ℕ, j < 32 →
      LambertDigits.Correlation.Interface.DistanceAtLeast δ (ϑ + ((j + 1 : ℕ) : ℝ) * t) := by
    by_cases hhalf : LambertDigits.Correlation.Interface.DistanceAtLeast δ ϑ
    · refine ⟨0, by simpa using hs, ?_⟩
      intro j _
      simpa only [mul_zero, add_zero] using hhalf
    · obtain ⟨t, hteq, ht⟩ := distance_outward 32 hs hbuffer hsmall hgap hhalf
      exact ⟨t, hteq.le, ht⟩
  let B := C * Real.exp (-(a * Real.sqrt (LambertDigits.Correlation.Interface.lam X)))
  let S := Finset.Ioc ⌊u⌋₊ ⌊2 * u⌋₊
  let coeff : ℕ → ℂ := fun n => g₁ (n + h) * g₂ n
  let E : ℕ → ℕ := fun n => LambertDigits.Arithmetic.Model.omega (n + h)
  have hB : 0 ≤ B := mul_nonneg hC (Real.exp_pos _).le
  have hcoeff : ∀ n ∈ S, ‖coeff n‖ ≤ 1 := by
    intro n _
    dsimp [coeff]
    rw [norm_mul]
    exact (mul_le_mul (hg₁.1 (n + h)) (hg₂.1 n) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hTw : ∀ j : ℕ, j < 32 →
      ‖∑ n ∈ S, coeff n * LambertDigits.Collision.ePhase
        (((j + 1 : ℕ) : ℝ) * (t * (E n : ℝ)))‖ ≤ u * B := by
    intro j hj
    have hb := hAS (omegaTwist g₁ (((j + 1 : ℕ) : ℝ) * t)) g₂
      (ϑ + ((j + 1 : ℕ) : ℝ) * t)
      (omegaTwist_oneBoundedMultiplicative hg₁ _) hg₂
      (full_active_omega_twist hp _) (ht j hj) h hh hh_exp u hu_lower hu_upper
    rw [norm_normalized_correlation_eq_prog_sum _ _ _ _ _ _ hu.le,
      prog_sum_omega_twist_eq] at hb
    have hb' : (1 / u) * ‖∑ n ∈ S, coeff n * LambertDigits.Collision.ePhase
        (((j + 1 : ℕ) : ℝ) * (t * (E n : ℝ)))‖ ≤ B := by
      simpa only [Nat.cast_one, S, coeff, E, B] using hb
    have hm := mul_le_mul_of_nonneg_left hb' hu.le
    simpa only [← mul_assoc, mul_one_div_cancel hu.ne', one_mul] using hm
  have hmain := norm_sum_le_of_phase_interpolation S coeff E t 32 (u * B)
    (mul_nonneg hu.le hB) hcoeff hTw
  have hrest : (2 * Real.pi * |t|) ^ (32 : ℕ) * ∑ n ∈ S, (E n : ℝ) ^ (32 : ℕ) ≤
      (2 * Real.pi * s) ^ (32 : ℕ) * (D * u) := by
    apply mul_le_mul
    · exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hts (by positivity)) 32
    · exact hMoment
    · exact Finset.sum_nonneg (fun _ _ => by positivity)
    · positivity
  have hbound := hmain.trans (add_le_add le_rfl hrest)
  rw [norm_normalized_correlation_eq_prog_sum _ _ _ _ _ _ hu.le, prog_sum_w1_dyadic_eq]
  simp only [Nat.cast_one]
  have hm := mul_le_mul_of_nonneg_left hbound (show 0 ≤ 1 / u by positivity)
  change (1 / u) * ‖∑ n ∈ S, coeff n‖ ≤ _
  apply hm.trans_eq
  dsimp only [B]
  field_simp

#print axioms half_correlation_from_theorem_as
#print axioms correlation_narrower_boundary

end LambertDigits.Correlation.Natural
