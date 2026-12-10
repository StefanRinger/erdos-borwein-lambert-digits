import LambertDigits.Binary.EncodingMultiplicative
import LambertDigits.Foundations.Canonical.Collision.ImportApplication

/-!
# The actual correlation import for arbitrary finite artificial unit codes

The import constants are unchanged. The lower scale can depend on the
finite set of coding sites, because its primes must lie below the prime
band of the import. Once that scale is fixed, the estimate is uniform in
all artificial tags, resolutions, characters, frequencies and admissible
progressions. The exclusion is the distance of `t*θ` to the integers;
it does not discard any of the additional major arcs for `t > 1`.
-/

noncomputable section
open Finset Filter
open scoped Topology Classical

namespace LambertDigits.Binary.FiniteEncoding
open LambertDigits.Collision

def artificialCodeCorrelation {sites S₀ : Finset ℕ} {k c R : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (χ ψ : DirichletCharacter ℂ (c ^ R)) (t : ℕ) (θ : ℝ)
    (W : ℕ) (b h₁ h₂ : ℤ) (u : ℝ) : ℂ :=
  normalizedCorrelation (artificialCodeTest tags χ t (-θ))
    (artificialCodeTest tags ψ t θ) W b h₁ h₂ u

theorem correlation_import_artificial_code (hImport : correlationImport) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ sites : Finset ℕ, ∀ᶠ X : ℝ in atTop,
        ∀ (S₀ : Finset ℕ) (k c R : ℕ)
          (tags : PrimeTags (ValuationActiveTag sites S₀ k) c), 0 < c →
          ∀ (χ ψ : DirichletCharacter ℂ (c ^ R)) (t : ℕ) (θ : ℝ),
            distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) (t * θ) →
            ∀ (W : ℕ) (b h₁ h₂ : ℤ), 1 ≤ W →
              (W : ℝ) ≤ Real.exp (a * Real.sqrt (lambda X)) →
              |(b : ℝ)| ≤ Real.exp (a * Real.sqrt (lambda X)) →
              |(h₁ : ℝ)| ≤ Real.exp (a * Real.sqrt (lambda X)) →
              |(h₂ : ℝ)| ≤ Real.exp (a * Real.sqrt (lambda X)) →
              h₁ ≠ h₂ →
              logarithmicMean
                (fun u => ‖artificialCodeCorrelation tags χ ψ t θ W b h₁ h₂ u‖) X ≤
                  C * Real.exp (-a * Real.sqrt (lambda X)) := by
  obtain ⟨a, C, ha, hC, hA⟩ := hImport
  obtain ⟨X₀, _, hX₀⟩ := hA 1 le_rfl
  refine ⟨a, C, ha, hC, ?_⟩
  intro sites
  filter_upwards [eventually_ge_atTop X₀,
    lambda_tendsto.eventually_ge_atTop ((sites.sup id : ℕ) : ℝ)] with X hX hsites
  intro S₀ k c R tags hc χ ψ t θ hθ W b h₁ h₂ hW hWr hbr h₁r h₂r hne
  have hprime : ∀ p : ℕ, p.Prime → (lambda X) ^ (1 : ℝ) < (p : ℝ) →
      (p : ℝ) ≤ X ^ (2 : ℕ) →
      artificialCodeTest tags χ t (-θ) p = ePhase (t * (-θ)) := by
    intro p hp hl _
    apply artificialCodeTest_prime_outside tags hc χ t (-θ) hp
    intro hps
    have hle : (p : ℝ) ≤ (sites.sup id : ℕ) := by
      exact_mod_cast (Finset.le_sup (f := id) hps)
    rw [Real.rpow_one] at hl
    linarith
  have hdist : distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) (t * (-θ)) := by
    simpa only [mul_neg] using hθ.neg
  exact hX₀ X hX (artificialCodeTest tags χ t (-θ))
    (artificialCodeTest tags ψ t θ) (t * (-θ))
    (artificialCodeTest_oneBoundedMultiplicative tags hc χ t (-θ))
    (artificialCodeTest_oneBoundedMultiplicative tags hc ψ t θ)
    hprime hdist W b h₁ h₂ hW hWr hbr h₁r h₂r hne

theorem correlation_import_artificial_code_short_range (hImport : correlationImport) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ sites : Finset ℕ, ∀ᶠ X : ℝ in atTop,
        ∀ (S₀ : Finset ℕ) (k c R : ℕ)
          (tags : PrimeTags (ValuationActiveTag sites S₀ k) c), 0 < c →
          ∀ (χ ψ : DirichletCharacter ℂ (c ^ R)) (t : ℕ) (θ : ℝ),
            distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) (t * θ) →
            ∀ b : ℤ, b ≠ 0 → |(b : ℝ)| ≤ H X →
              logarithmicMean
                (fun u => ‖artificialCodeCorrelation tags χ ψ t θ 1 0 0 b u‖) X ≤
                  C * Real.exp (-a * Real.sqrt (lambda X)) := by
  obtain ⟨a, C, ha, hC, hcode⟩ := correlation_import_artificial_code hImport
  refine ⟨a, C, ha, hC, ?_⟩
  intro sites
  filter_upwards [hcode sites, eventually_H_le_importRange ha] with X hX hH
  intro S₀ k c R tags hc χ ψ t θ hθ b hb hbH
  have hone : (1 : ℝ) ≤ Real.exp (a * Real.sqrt (lambda X)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg ha.le (Real.sqrt_nonneg _))
  have hzero : |((0 : ℤ) : ℝ)| ≤ Real.exp (a * Real.sqrt (lambda X)) := by
    simpa using (Real.exp_pos (a * Real.sqrt (lambda X))).le
  exact hX S₀ k c R tags hc χ ψ t θ hθ 1 0 0 b le_rfl
    (by simpa using hone) hzero hzero (hbH.trans hH) (Ne.symm hb)

#print axioms correlation_import_artificial_code
#print axioms correlation_import_artificial_code_short_range

end LambertDigits.Binary.FiniteEncoding
