import LambertDigits.Foundations.Canonical.PrimeInputs.Assumptions
import LambertDigits.PrimeInputs.LargeHeightMellinTransfer
import LambertDigits.Foundations.Canonical.PrimeInputs.LargeHeightMellinTailClosure
import LambertDigits.Foundations.Canonical.PrimeInputs.LargeHeightContour

/-!
# Completing the large prime-block height from the finite contour bound

The auxiliary lemma exposes the finite contour step as an ordinary,
fully quantified hypothesis. The final theorem discharges it using the
established contour bound obtained from Khale's zero-free region.
No additional literature contract or axiom is introduced.
All thresholds precede the modulus, character and imaginary part.
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.PrimeInputs

/-- If the finite right-hand contour part is uniformly absolutely bounded,
(3.59) follows at large height. Mellin inversion, the right tail, unsmoothing
and higher prime powers are all discharged within the proof. -/
theorem prime_block_large_height_of_finite_mellin_bound
    (hFinite : ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ X : ℝ in atTop,
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ modulusBound X →
          ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
            10 * LambertDigits.Collision.lambda X ≤ |t| → |t| ≤ X ^ (2 : ℕ) →
            ‖∫ v : ℝ in -(4 * LambertDigits.Collision.lambda X)..4 * LambertDigits.Collision.lambda X,
              mellinBlockIntegrand χ t (1 / Real.log X) (blockLowerBound X) X v‖ ≤ B) :
    primeBlockLargeHeight := by
  obtain ⟨B, hB, hfinite⟩ := hFinite
  let C : ℝ := (1 / (2 * Real.pi)) * (B + 1) + 6 + primePowerConstant
  have hC : 0 < C := by
    have hpot := prime_power_constant_nonneg
    dsimp [C]
    positivity
  have hev : ∀ᶠ X : ℝ in atTop,
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ modulusBound X →
        ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
          10 * LambertDigits.Collision.lambda X ≤ |t| → |t| ≤ X ^ (2 : ℕ) →
          ‖primeBlockSum χ t (blockLowerBound X) X‖ ≤ C := by
    filter_upwards [hfinite, eventually_mellin_block_tail_error_le_one,
      eventually_large_height_basis] with X hfin htail hbase
    rcases hbase with ⟨hX, _hLam, _hQ, hlog⟩
    have hX1 : 1 < X := by linarith
    have hX0 : 0 < X := by linarith
    have hl : 0 < Real.log X := Real.log_pos hX1
    have hσ : 0 < 1 / Real.log X := by positivity
    have hσ1 : 1 / Real.log X ≤ 1 := (div_le_one hl).mpr hlog
    have hY₀ : 1 ≤ blockLowerBound X := by
      rw [blockLowerBound, Real.one_le_exp_iff]
      exact Real.rpow_nonneg hl.le _
    have hY : blockLowerBound X ≤ X :=
      exp_log_rpow_le_self hX0 hlog (by norm_num : (3 / 4 : ℝ) ≤ 1)
    intro q hq hqQ χ t htlo hthi
    exact norm_prime_block_sum_le_of_mellin_bounds χ t (4 * LambertDigits.Collision.lambda X)
      hσ hσ1 hY₀ hY (hfin q hq hqQ χ t htlo hthi)
      (htail q χ t (blockLowerBound X) X
        (zero_lt_one.trans_le hY₀) hY le_rfl)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 hev
  refine ⟨C, max X₀ (Real.exp (Real.exp 1)), hC, le_max_right _ _, ?_⟩
  intro X hX
  exact hX₀ X ((le_max_left _ _).trans hX)

/-- Our derivation of the large-height case of (3.59) is complete.
The only literature input remaining here is the explicitly named zero-free
region of Khale; every intermediate analytic step is supplied by the imported proofs. -/
theorem prime_block_large_height_of_khale (hKhale : khaleZeroFree) :
    primeBlockLargeHeight :=
  prime_block_large_height_of_finite_mellin_bound
    ⟨2, by norm_num, eventually_finite_mellin_bound hKhale⟩

#print axioms prime_block_large_height_of_finite_mellin_bound
#print axioms prime_block_large_height_of_khale

end LambertDigits.PrimeInputs
