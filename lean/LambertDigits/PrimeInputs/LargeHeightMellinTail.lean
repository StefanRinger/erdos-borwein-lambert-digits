import LambertDigits.PrimeInputs.LargeHeightMellinBlock
import LambertDigits.PrimeInputs.LargeHeightGammaTailIntegral
import LambertDigits.PrimeInputs.PrimeMertens

/-!
# Truncating the right Mellin line

The full line is decomposed exactly into [-T,T] and its two tails.
The product estimate uses absolute integrability; the Gamma tail comes
from the separate established Gamma component.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.PrimeInputs

/-- The block integrand parametrized on the right vertical line. -/
def mellinBlockIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t σ Y₀ Y₁ v : ℝ) : ℂ :=
  ((Y₁ : ℂ) ^ ((σ : ℂ) + (v : ℂ) * Complex.I) -
    (Y₀ : ℂ) ^ ((σ : ℂ) + (v : ℂ) * Complex.I)) *
    Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I) *
    eulerLog χ (1 + ((σ : ℂ) + (v : ℂ) * Complex.I) - (t : ℂ) * Complex.I)

/-- The norm of the error from truncating the full right line. -/
def mellinBlockTailError {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t σ Y₀ Y₁ T : ℝ) : ℝ :=
  ‖(∫ v : ℝ, mellinBlockIntegrand χ t σ Y₀ Y₁ v) -
    (∫ v : ℝ in -T..T, mellinBlockIntegrand χ t σ Y₀ Y₁ v)‖

/-- Interval endpoints are null sets; the remainder is exactly |v|>T. -/
theorem integral_sub_interval_eq_abs_tail {f : ℝ → ℂ}
    (hf : Integrable f) {T : ℝ} (hT : 0 ≤ T) :
    (∫ v : ℝ, f v) - (∫ v : ℝ in -T..T, f v) =
      ∫ v : ℝ in {v : ℝ | T < |v|}, f v := by
  have hcomp : (Icc (-T) T)ᶜ = {v : ℝ | T < |v|} := by
    ext v
    simp only [mem_compl_iff, mem_Icc, mem_ofPred_eq]
    rw [← abs_le, not_le]
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T),
    ← integral_Icc_eq_integral_Ioc, ← setIntegral_compl measurableSet_Icc hf, hcomp]

/-- On the right line the Euler logarithm costs only 1+1/σ;
both powers have modulus independent of v. -/
theorem norm_mellinBlockIntegrand_le {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) {σ Y₀ Y₁ : ℝ}
    (hσ : 0 < σ) (hY₀ : 0 < Y₀) (hY₁ : 0 < Y₁) (v : ℝ) :
    ‖mellinBlockIntegrand χ t σ Y₀ Y₁ v‖ ≤
      ((Y₀ ^ σ + Y₁ ^ σ) * (1 + 1 / σ)) *
        ‖Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I)‖ := by
  have hpow : ‖(Y₁ : ℂ) ^ ((σ : ℂ) + (v : ℂ) * Complex.I) -
      (Y₀ : ℂ) ^ ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ≤ Y₀ ^ σ + Y₁ ^ σ := by
    apply (norm_sub_le _ _).trans_eq
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY₁,
      Complex.norm_cpow_eq_rpow_re_of_pos hY₀]
    simp [add_comm]
  have hs : 1 < (1 + ((σ : ℂ) + (v : ℂ) * Complex.I) - (t : ℂ) * Complex.I).re :=
    by simpa using hσ
  have hlog := norm_eulerLog_le χ hs
  have hlog' : ‖eulerLog χ
      (1 + ((σ : ℂ) + (v : ℂ) * Complex.I) - (t : ℂ) * Complex.I)‖ ≤ 1 + 1 / σ := by
    simpa using hlog
  unfold mellinBlockIntegrand
  rw [norm_mul, norm_mul]
  calc
    _ ≤ (Y₀ ^ σ + Y₁ ^ σ) *
        ‖Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I)‖ * (1 + 1 / σ) := by
      gcongr
    _ = _ := by ring

/-- The product estimate of the truncated integral against the bare Gamma tail. -/
theorem mellin_block_tail_error_le_gamma_tail {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) {σ Y₀ Y₁ T : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hY₀ : 0 < Y₀) (hY₁ : 0 < Y₁) (hT : 0 ≤ T) :
    mellinBlockTailError χ t σ Y₀ Y₁ T ≤
      ((Y₀ ^ σ + Y₁ ^ σ) * (1 + 1 / σ)) *
        (∫ v : ℝ in {v : ℝ | T < |v|},
          ‖Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I)‖) := by
  have hf : Integrable (mellinBlockIntegrand χ t σ Y₀ Y₁) :=
    integrable_eulerLog_mellin_block χ t hσ hσ1 hY₀ hY₁
  have hΓ := Gamma_verticalIntegrable_of_pos_le_one hσ hσ1
  rw [mellinBlockTailError, integral_sub_interval_eq_abs_tail hf hT]
  calc
    _ ≤ ∫ v : ℝ in {v : ℝ | T < |v|}, ‖mellinBlockIntegrand χ t σ Y₀ Y₁ v‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ v : ℝ in {v : ℝ | T < |v|},
        ((Y₀ ^ σ + Y₁ ^ σ) * (1 + 1 / σ)) *
          ‖Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I)‖ := by
      apply integral_mono hf.integrableOn.norm (hΓ.norm.integrableOn.const_mul _)
      exact norm_mellinBlockIntegrand_le χ t hσ hY₀ hY₁
    _ = _ := integral_const_mul _ _

/-- An absolute tail constant, uniform in modulus, character, twist and endpoints. -/
theorem exists_mellinBlock_tail_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t σ Y₀ Y₁ T : ℝ),
      0 < σ → σ ≤ 1 → 0 < Y₀ → 0 < Y₁ → 1 ≤ T →
      mellinBlockTailError χ t σ Y₀ Y₁ T ≤
        2 * C * (Y₀ ^ σ + Y₁ ^ σ) * (1 + 1 / σ) * Real.exp (-T) := by
  obtain ⟨C, hC, hbound⟩ := exists_Gamma_tail_integral_bound
  refine ⟨C, hC, ?_⟩
  intro q χ t σ Y₀ Y₁ T hσ hσ1 hY₀ hY₁ hT
  calc
    _ ≤ ((Y₀ ^ σ + Y₁ ^ σ) * (1 + 1 / σ)) *
        (∫ v : ℝ in {v : ℝ | T < |v|},
          ‖Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I)‖) :=
      mellin_block_tail_error_le_gamma_tail χ t hσ hσ1 hY₀ hY₁ (by linarith)
    _ ≤ ((Y₀ ^ σ + Y₁ ^ σ) * (1 + 1 / σ)) * (2 * C * Real.exp (-T)) := by
      apply mul_le_mul_of_nonneg_left (hbound σ T (by linarith) hσ1 hT)
      positivity
    _ = _ := by ring

/-- For 0<Y≤X, the modulus Y^(1/logX) is at most e. -/
theorem rpow_inv_log_le_exp_one {X Y : ℝ} (hX : 1 < X)
    (hY : 0 < Y) (hYX : Y ≤ X) : Y ^ (1 / Real.log X) ≤ Real.exp 1 := by
  have hl : 0 < Real.log X := Real.log_pos hX
  calc
    _ ≤ X ^ (1 / Real.log X) := Real.rpow_le_rpow hY.le hYX (by positivity)
    _ = _ := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < X)]
      congr 1
      field_simp

/-- At the paper parameters, the entire right-tail mass is majorized
by an absolute constant times (1+logX) exp(-4λ). -/
theorem exists_mellinBlock_log_tail_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ), 1 < X → 1 ≤ Real.log X →
      1 ≤ 4 * LambertDigits.Collision.lambda X →
      ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t Y₀ Y₁ : ℝ),
        0 < Y₀ → Y₀ ≤ Y₁ → Y₁ ≤ X →
        mellinBlockTailError χ t (1 / Real.log X) Y₀ Y₁ (4 * LambertDigits.Collision.lambda X) ≤
          C * (1 + Real.log X) * Real.exp (-4 * LambertDigits.Collision.lambda X) := by
  obtain ⟨C, hC, hbound⟩ := exists_mellinBlock_tail_bound
  refine ⟨4 * C * Real.exp 1, by positivity, ?_⟩
  intro X hX hlog hT q χ t Y₀ Y₁ hY₀ hY hYX
  have hl : 0 < Real.log X := Real.log_pos hX
  have hσ : 0 < 1 / Real.log X := by positivity
  have hσ1 : 1 / Real.log X ≤ 1 := (div_le_one hl).mpr hlog
  have hY₁ : 0 < Y₁ := hY₀.trans_le hY
  have hpow₀ := rpow_inv_log_le_exp_one hX hY₀ (hY.trans hYX)
  have hpow₁ := rpow_inv_log_le_exp_one hX hY₁ hYX
  have hsum : Y₀ ^ (1 / Real.log X) + Y₁ ^ (1 / Real.log X) ≤ 2 * Real.exp 1 := by
    linarith
  calc
    _ ≤ 2 * C * (Y₀ ^ (1 / Real.log X) + Y₁ ^ (1 / Real.log X)) *
        (1 + 1 / (1 / Real.log X)) * Real.exp (-(4 * LambertDigits.Collision.lambda X)) :=
      hbound q χ t (1 / Real.log X) Y₀ Y₁ (4 * LambertDigits.Collision.lambda X) hσ hσ1 hY₀ hY₁ hT
    _ ≤ 2 * C * (2 * Real.exp 1) * (1 + Real.log X) *
        Real.exp (-4 * LambertDigits.Collision.lambda X) := by
      rw [one_div_one_div, neg_mul]
      gcongr
    _ = _ := by ring

#print axioms integral_sub_interval_eq_abs_tail
#print axioms exists_mellinBlock_tail_bound
#print axioms exists_mellinBlock_log_tail_bound

end LambertDigits.PrimeInputs
