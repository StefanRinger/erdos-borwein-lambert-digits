import LambertDigits.Binary.EncodingCharacter
import LambertDigits.Foundations.Canonical.Binary.EncodingImport
import LambertDigits.Binary.ProgressionIntegrability
import LambertDigits.Foundations.Canonical.Collision.MarkedImport

/-!
# Correlation import for the genuine finite configuration classes

The source progression is retained explicitly. Thus this covers the source
residue component of a finite label as well as its decoded valuation data.
The two configurations may differ. The absolute character coefficient sum is
exactly one; the estimate does not lose the number of artificial characters.
-/

noncomputable section
open Finset MeasureTheory Filter
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Binary.FiniteEncoding
open LambertDigits.Collision ProgressionIntegrability

variable {sites S₀ : Finset ℕ} {k c R : ℕ} [NeZero c]

theorem code_mark_correlation_log_le
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (a b : (ZMod (c ^ R))ˣ) (θ : ℝ) (W : ℕ) (ξ h₁ h₂ : ℤ)
    {X B : ℝ} (hX : 1 < X)
    (hChar : ∀ χ ψ : DirichletCharacter ℂ (c ^ R),
      logarithmicMean (fun u =>
        ‖normalizedCorrelation (artificialCodeTest tags χ 1 (-θ))
          (artificialCodeTest tags ψ 1 θ) W ξ h₁ h₂ u‖) X ≤ B) :
    logarithmicMean (fun u =>
      ‖normalizedCorrelation (codeMarkTest tags a (-θ)) (codeMarkTest tags b θ)
        W ξ h₁ h₂ u‖) X ≤ B := by
  let coeff := fun p : DirichletCharacter ℂ (c ^ R) × DirichletCharacter ℂ (c ^ R) =>
    normalizedCharacterCoefficient tags a p.1 * normalizedCharacterCoefficient tags b p.2
  let f := fun p : DirichletCharacter ℂ (c ^ R) × DirichletCharacter ℂ (c ^ R) =>
    fun u : ℝ => normalizedCorrelation (artificialCodeTest tags p.1 1 (-θ))
      (artificialCodeTest tags p.2 1 θ) W ξ h₁ h₂ u / (u : ℂ)
  have hc : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
  have hf p : Integrable (f p) (scalesMass X) :=
    integrable_normalized_correlation_fixed_div _ _
      (artificialCodeTest_oneBoundedMultiplicative tags hc p.1 1 (-θ)).1
      (artificialCodeTest_oneBoundedMultiplicative tags hc p.2 1 θ).1 W ξ h₁ h₂ hX.le
  have heq u : normalizedCorrelation (codeMarkTest tags a (-θ)) (codeMarkTest tags b θ)
      W ξ h₁ h₂ u / (u : ℂ) = ∑ p, coeff p * f p u := by
    rw [code_mark_correlation_expansion]
    simp only [Fintype.sum_prod_type, coeff, f, Finset.sum_div, mul_div_assoc]
  have hsum : ∑ p, ‖coeff p‖ = 1 := by
    simpa only [Fintype.sum_prod_type, coeff] using
      normalizedCharacterCoefficient_pair_norm_sum tags a b
  have hlog : 0 < Real.log X := Real.log_pos hX
  have hib := integral_norm_finset_linear_le (scalesMass X) univ coeff f (fun p _ => hf p)
  have hbound : (∫ u, ‖normalizedCorrelation (codeMarkTest tags a (-θ))
      (codeMarkTest tags b θ) W ξ h₁ h₂ u / (u : ℂ)‖ ∂scalesMass X) ≤
        B * Real.log X := by
    calc
      _ = ∫ u, ‖∑ p, coeff p * f p u‖ ∂scalesMass X := by simp_rw [heq]
      _ ≤ ∑ p, ‖coeff p‖ * ∫ u, ‖f p u‖ ∂scalesMass X := hib
      _ ≤ ∑ p, ‖coeff p‖ * (B * Real.log X) := by
        apply sum_le_sum
        intro p hp
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [show (∫ u, ‖f p u‖ ∂scalesMass X) =
          logarithmicMean (fun u => ‖normalizedCorrelation
            (artificialCodeTest tags p.1 1 (-θ)) (artificialCodeTest tags p.2 1 θ)
              W ξ h₁ h₂ u‖) X * Real.log X from
                correlation_fixed_norm_integral_eq _ _ W ξ h₁ h₂ hX]
        exact mul_le_mul_of_nonneg_right (hChar p.1 p.2) hlog.le
      _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]
  rw [correlation_fixed_norm_integral_eq _ _ W ξ h₁ h₂ hX] at hbound
  exact (mul_le_mul_iff_left₀ hlog).mp hbound

theorem correlation_import_finite_classes (hImport : correlationImport) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ sites : Finset ℕ, ∀ (W : ℕ) (ξ : ℤ), 0 < W →
        ∀ᶠ X : ℝ in atTop,
          ∀ (S₀ : Finset ℕ) (k c R : ℕ) (_hc : NeZero c)
            (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
            (a₁ a₂ : (ZMod (c ^ R))ˣ) (θ : ℝ),
            distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) θ →
            ∀ b : ℕ, 1 ≤ b → b ≤ H X →
              logarithmicMean (fun u =>
                ‖normalizedCorrelation (codeMarkTest tags a₁ (-θ)) (codeMarkTest tags a₂ θ)
                  W ξ 0 (b : ℤ) u‖) X ≤ C * Real.exp (-a * Real.sqrt (lambda X)) := by
  obtain ⟨a, C, ha, hC, hcode⟩ := correlation_import_artificial_code hImport
  refine ⟨a, C, ha, hC, ?_⟩
  intro sites W ξ hW
  have hrange : Tendsto (fun X => Real.exp (a * Real.sqrt (lambda X))) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_const_mul_atTop_of_pos ha).mpr (Real.tendsto_sqrt_atTop.comp lambda_tendsto))
  filter_upwards [hcode sites, eventually_H_le_importRange ha,
    hrange.eventually_ge_atTop (W : ℝ), hrange.eventually_ge_atTop |(ξ : ℝ)|,
    eventually_ge_atTop (2 : ℝ)] with X hX hH hWr hξr hX2
  intro S₀ k c R hc tags a₁ a₂ θ hθ b hb hbH
  letI := hc
  apply code_mark_correlation_log_le tags a₁ a₂ θ W ξ 0 (b : ℤ) (by linarith)
  intro χ ψ
  have hzero : |((0 : ℤ) : ℝ)| ≤ Real.exp (a * Real.sqrt (lambda X)) := by
    simpa using (Real.exp_pos (a * Real.sqrt (lambda X))).le
  have hbnd : |((b : ℤ) : ℝ)| ≤ Real.exp (a * Real.sqrt (lambda X)) := by
    simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b)] using
      (Nat.cast_le.mpr hbH : (b : ℝ) ≤ (H X : ℝ)).trans hH
  have hne : (0 : ℤ) ≠ (b : ℤ) := by exact_mod_cast (by omega : (0 : ℕ) ≠ b)
  exact hX S₀ k c R tags (Nat.pos_of_ne_zero (NeZero.ne c)) χ ψ 1 θ
    (by simpa using hθ) W ξ 0 (b : ℤ) hW hWr hξr hzero hbnd hne

#print axioms code_mark_correlation_log_le
#print axioms correlation_import_finite_classes

end LambertDigits.Binary.FiniteEncoding
