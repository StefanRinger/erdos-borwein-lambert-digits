import LambertDigits.Partial.PeriodicCorrelationAlgebra

/-! # Pointwise fixed-period active correlations on every inner scale -/

noncomputable section
open Finset Filter LambertDigits.Collision
open scoped BigOperators Classical Topology

namespace LambertDigits.Partial

/-- Paper: thm:res-partial (Theorem 3.19(ii)), exact finite progression
decomposition preserves a common pointwise error. The periodic factors
are never asserted to be multiplicative.
-/
theorem periodicCorrelationNormLe {Q : ℕ} (hQ : 0 < Q)
    (f g₁ g₂ : ℕ → ℂ) (hper : Function.Periodic f Q)
    (hf : ∀ n, ‖f n‖ ≤ 1) (b : ℕ) (u B : ℝ) (hB : 0 ≤ B)
    (hCorr : ∀ s : Fin Q,
      ‖normalizedCorrelation g₁ g₂ Q (s : ℤ) 0 (b : ℤ) u‖ ≤ B) :
    ‖normalizedCorrelation (fun n => f n * g₁ n) (fun n => f n * g₂ n)
      1 0 0 (b : ℤ) u‖ ≤ B := by
  rw [LambertDigits.NumberFields.Galois.correlation_periodic_decomposition hQ f g₁ g₂ hper b u,
    norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hb (s : Fin Q) :
      ‖(f s * f (s + b)) * normalizedCorrelation g₁ g₂ Q (s : ℤ) 0 (b : ℤ) u‖ ≤ B := by
    rw [norm_mul, norm_mul]
    have hprod : ‖f s‖ * ‖f (s + b)‖ ≤ 1 :=
      (mul_le_mul (hf s) (hf (s + b)) (norm_nonneg _) zero_le_one).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)).trans
      (by simpa only [one_mul] using hCorr s)
  have hsum : ‖∑ s : Fin Q,
      (f s * f (s + b)) * normalizedCorrelation g₁ g₂ Q (s : ℤ) 0 (b : ℤ) u‖ ≤
      (Q : ℝ) * B := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _s : Fin Q, B := sum_le_sum (fun s _ => hb s)
      _ = (Q : ℝ) * B := by simp
  calc
    _ ≤ (1 / (Q : ℝ)) * ((Q : ℝ) * B) :=
      mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr (Nat.cast_nonneg Q))
    _ = B := by
      have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
      field_simp

variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), periodic active source
classes have one ordinary exponential error on all inner scales.
-/
theorem activePeriodicCorrelation
    (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (hhalf : d.factors.κ₀ ≠ (1 / 2 : ℝ)) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ Q : ℕ, 0 < Q → ∀ f : ℕ → ℂ, Function.Periodic f Q →
      (∀ n, ‖f n‖ ≤ 1) → ∀ᶠ X : ℝ in atTop,
        ∀ θ : ℝ, distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) θ →
        ∀ b : ℕ, 1 ≤ b → b ≤ H X →
        ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
          ‖normalizedCorrelation (fun n => f n * d.activeOmegaTest (-θ) n)
            (fun n => f n * d.activeOmegaTest θ n) 1 0 0 (b : ℤ) u‖ ≤
            C * Real.exp (-a * Real.sqrt (lambda X)) := by
  obtain ⟨a, C, ha, hC, hsource⟩ := activeProgressionCorrelation d hAS hhalf
  refine ⟨a, C, ha, hC, ?_⟩
  intro Q hQ f hper hf
  filter_upwards [hsource Q hQ] with X hX
  intro θ hθ b hb hbH u hu huX
  have hθneg : distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) (-θ) := by
    intro k
    have he : -θ - (k : ℝ) = -(θ - ((-k : ℤ) : ℝ)) := by push_cast; ring
    rw [he, abs_neg]
    exact hθ (-k)
  apply periodicCorrelationNormLe hQ f (d.activeOmegaTest (-θ))
    (d.activeOmegaTest θ) hper hf b u
    (C * Real.exp (-a * Real.sqrt (lambda X)))
    (mul_nonneg hC.le (Real.exp_pos _).le)
  intro s
  exact hX (-θ) (d.activeOmegaTest θ)
    (positiveBoundedOfOneBounded (d.active_omega_test_one_bounded_multiplicative θ))
    hθneg (b : ℤ) (by exact_mod_cast (by omega : b ≠ 0))
    (by simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b)] using
      (Nat.cast_le.mpr hbH : (b : ℝ) ≤ H X)) s u hu huX

end LambertDigits.Partial
