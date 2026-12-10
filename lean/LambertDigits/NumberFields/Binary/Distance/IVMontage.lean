import LambertDigits.NumberFields.Binary.Distance.HalfArcGeometry
import LambertDigits.NumberFields.Binary.Distance.HalfLargeTwists
import LambertDigits.NumberFields.Binary.Distance.PrincipalTiny
import LambertDigits.NumberFields.Binary.Distance.PrimeDistance

/-! # Exhaustive montage of the four twist ranges in case IV

This arithmetic-free adapter combines the
proved off-half estimate, the doubled-height estimate, principal phase
loss and the actual nonprincipal real-character estimate.
-/
noncomputable section
open Filter
open scoped Classical Topology
namespace LambertDigits.NumberFields.Binary.Distance

/-- The uniform real tiny-height estimate completes the original integer-gap distance. -/
theorem distance_eventually_of_real_tiny {m : ℕ} (d : ExponentPrimeData m)
    (b : PhaseBounds d 2) (cF : ℝ) (hcF : 0 < cF)
    (hF : ∀ δ θ : ℝ, 0 ≤ δ → LambertDigits.Collision.distanceOfIntegers δ θ →
      cF * δ ^ 2 ≤ d.phaseLoss θ)
    (cR : ℝ) (hcR : 0 < cR)
    (hR : ∀ A : ℝ, ∀ᶠ X : ℝ in atTop, ∀ (g : ℕ → ℂ) (θ : ℝ),
      (∀ n : ℕ, ‖g n‖ ≤ 1) → d.PrimeValues A X g θ →
      LambertDigits.Correlation.Interface.PhaseDistanceAtMost (LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ)) (θ - 1 / 2) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ LambertDigits.PrimeInputs.modulusBound X →
      ∀ χ : DirichletCharacter ℂ q, χ.IsQuadratic → χ ≠ 1 →
      ∀ t : ℝ, |2 * t| < Real.log X ^ (-1 / 2 : ℝ) →
        cR * LambertDigits.Collision.lambda X ≤ LambertDigits.PrimeInputs.distanceSquare g χ t (X ^ (2 : ℕ))) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ,
      ∀ᶠ X : ℝ in atTop, ∀ (g : ℕ → ℂ) (θ : ℝ),
        (∀ n : ℕ, ‖g n‖ ≤ 1) → d.PrimeValues A X g θ →
        LambertDigits.Collision.distanceOfIntegers (LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ)) θ →
        LambertDigits.Correlation.Interface.DistanceLowerBound g (X ^ (2 : ℕ)) (LambertDigits.PrimeInputs.modulusBound X)
          (c * Real.sqrt (LambertDigits.Collision.lambda X)) := by
  let c := min b.distanceConstant (min (cF / 32) (min (1 / 40) cR))
  have hc : 0 < c := lt_min b.distanceConstant_pos
    (lt_min (by positivity) (lt_min (by norm_num) hcR))
  have hcB : c ≤ b.distanceConstant := min_le_left _ _
  have hcF' : c ≤ cF / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have hcLarge : c ≤ 1 / 40 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hcReal : c ≤ cR :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨c, hc, fun A => ?_⟩
  have hprincipal := principal_tiny_distance_eventually d cF hcF
    (k := 1) (fun δ θ hδ hgap => hF δ θ hδ (by simpa only [Nat.cast_one, one_mul] using hgap)) A
  filter_upwards [b.distance_eventually A, half_near_large_twists d A,
    hprincipal, hR A, LambertDigits.Collision.lambda_tendsto.eventually_ge_atTop 1]
    with X hhalf hlarge hprincipal hreal hl
  intro g θ hg hprime hgap
  have hδ : 0 ≤ LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ) :=
    Real.rpow_nonneg (zero_le_one.trans hl) _
  have hsqrt : Real.sqrt (LambertDigits.Collision.lambda X) ≤ LambertDigits.Collision.lambda X :=
    Real.sqrt_le_self_iff.mpr (Or.inr hl)
  by_cases hdouble : LambertDigits.Collision.distanceOfIntegers
      (LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ)) (2 * θ)
  · intro q hq hqX χ t ht
    exact (mul_le_mul_of_nonneg_right hcB (Real.sqrt_nonneg _)).trans
      (hhalf g θ hg hprime (by simpa only [Nat.cast_ofNat] using hdouble)
        q hq hqX χ t ht)
  · have hnear := half_near_of_not_double_gap hδ hgap hdouble
    intro q hq hqX χ t ht
    rw [LambertDigits.Correlation.Natural.dist_q_eq_distance_square]
    by_cases hbig : χ ^ (2 : ℕ) ≠ 1 ∨ Real.log X ^ (-1 / 2 : ℝ) ≤ |2 * t|
    · have hh := hlarge g θ hg hprime
        (by simpa only [LambertDigits.Correlation.Natural.lam_eq_lambda, neg_div] using hnear) q hq hqX χ t ht hbig
      have hlo : c * Real.sqrt (LambertDigits.Collision.lambda X) ≤ LambertDigits.Collision.lambda X / 40 := by
        calc
          _ ≤ (1 / 40 : ℝ) * Real.sqrt (LambertDigits.Collision.lambda X) :=
            mul_le_mul_of_nonneg_right hcLarge (Real.sqrt_nonneg _)
          _ ≤ (1 / 40 : ℝ) * LambertDigits.Collision.lambda X :=
            mul_le_mul_of_nonneg_left hsqrt (by norm_num)
          _ = _ := by ring
      exact hlo.trans (by simpa only [LambertDigits.Correlation.Natural.lam_eq_lambda] using hh)
    · have hsq : χ ^ (2 : ℕ) = 1 := by
        by_contra hn
        exact hbig (Or.inl hn)
      have htiny : |2 * t| < Real.log X ^ (-1 / 2 : ℝ) :=
        lt_of_not_ge (fun hh => hbig (Or.inr hh))
      by_cases hχ : χ = 1
      · subst χ
        have ht' : |t| ≤ Real.log X ^ (-1 / 2 : ℝ) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htiny
          linarith [abs_nonneg t]
        exact (mul_le_mul_of_nonneg_right hcF' (Real.sqrt_nonneg _)).trans
          (hprincipal g θ hg hprime (by simpa only [Nat.cast_one, one_mul] using hgap)
            q hq hqX t ht')
      · have hh := hreal g θ hg hprime hnear q hq hqX χ
          (MulChar.isQuadratic_iff_sq_eq_one.mpr hsq) hχ t htiny
        exact ((mul_le_mul_of_nonneg_right hcReal (Real.sqrt_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hsqrt hcR.le)).trans hh

#print axioms distance_eventually_of_real_tiny
end LambertDigits.NumberFields.Binary.Distance
