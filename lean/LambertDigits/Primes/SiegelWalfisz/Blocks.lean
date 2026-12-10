import LambertDigits.Primes.SiegelWalfisz.Assumptions
import LambertDigits.Primes.SiegelWalfisz.Rates
import LambertDigits.Primes.SiegelWalfisz.Parameter
import LambertDigits.PrimeInputs.PrimeFoundations
import LambertDigits.PrimeInputs.MeanParameter

/-! # Unchanged prime-block contracts from precise analytic components

The analytic hypotheses visible
here are supplied in the endpoint module by the likewise built contract
theorems. The target contracts remain unchanged.
-/

noncomputable section
open Finset Filter MeasureTheory Set
open scoped BigOperators Topology Classical

namespace LambertDigits.Primes.SiegelWalfisz

theorem horizontalLogIntegral_norm_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) {a b M : ℝ}
    (ha : 2 ≤ a) (hab : a ≤ b) (hM : 0 ≤ M)
    (hbound : ∀ σ ∈ Icc (sigmaBoundary b) (sigmaBoundary a),
      ‖lQuotient χ σ (-t)‖ ≤ M) :
    ‖horizontalLogIntegral χ t a b‖ ≤ M / Real.log a := by
  have hord := sigma_boundary_antitone ha hab
  have hpre : ‖horizontalLogIntegral χ t a b‖ ≤ M * |sigmaBoundary a - sigmaBoundary b| := by
    unfold horizontalLogIntegral
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro σ hσ
    rw [uIoc_of_le hord] at hσ
    simpa only [norm_neg] using hbound σ ⟨hσ.1.le, hσ.2⟩
  have hlen : sigmaBoundary a - sigmaBoundary b ≤ 1 / Real.log a := by
    have hlogb : 0 ≤ 1 / Real.log b :=
      (one_div_pos.mpr (log_pos_of_two_le (ha.trans hab))).le
    unfold sigmaBoundary
    linarith
  calc
    _ ≤ M * |sigmaBoundary a - sigmaBoundary b| := hpre
    _ = M * (sigmaBoundary a - sigmaBoundary b) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hord)]
    _ ≤ M * (1 / Real.log a) := mul_le_mul_of_nonneg_left hlen hM
    _ = M / Real.log a := by ring

/-- Removing the modulus is an exact finite-sum identity. -/
theorem principal_prime_block_sum_eq_mod_one {q : ℕ} (hq : 1 ≤ q)
    {a b : ℝ} (hqa : (q : ℝ) ≤ a) (t : ℝ) :
    LambertDigits.PrimeInputs.primeBlockSum (1 : DirichletCharacter ℂ q) t a b =
      LambertDigits.PrimeInputs.primeBlockSum (1 : DirichletCharacter ℂ 1) t a b := by
  unfold LambertDigits.PrimeInputs.primeBlockSum
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hpp, hpa⟩ := Finset.mem_filter.mp hp
  have hprime : p.Prime := (Nat.mem_primesLE.mp hpp).2
  have hqp : q < p := by exact_mod_cast hqa.trans_lt hpa
  rw [LambertDigits.PrimeInputs.principal_prime_eq_one hq hprime hqp,
    LambertDigits.PrimeInputs.principal_prime_eq_one (by norm_num : 1 ≤ (1 : ℕ)) hprime hprime.one_lt]

/-- The literal small target contract under two actual analytic components. -/
theorem prime_block_small_height_from_quotient
    (hTransfer : powersBlockTransfer) (hKlein : smallLQuotientBound) :
    LambertDigits.PrimeInputs.primeBlockSmallHeight := by
  obtain ⟨C, hC, hT⟩ := hTransfer
  obtain ⟨D, hD, hQ⟩ := hKlein
  have hevent : ∀ᶠ X : ℝ in atTop,
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ LambertDigits.PrimeInputs.modulusBound X →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ,
        |t| < 10 * LambertDigits.Collision.lambda X →
        ‖LambertDigits.PrimeInputs.primeBlockSum χ t (LambertDigits.PrimeInputs.blockLowerBound X) X‖ ≤ C + 1 := by
    filter_upwards [eventually_small_rate_le_one D,
      LambertDigits.PrimeInputs.block_lower_bound_tendsto.eventually_ge_atTop 2,
      Real.tendsto_log_atTop.eventually_ge_atTop 1,
      LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop 1,
      eventually_gt_atTop (1 : ℝ)] with X hRate ha hlog hl hX
    intro q hq hqX χ hχ t ht
    letI : NeZero q := ⟨by omega⟩
    have hXpos : 0 < X := zero_lt_one.trans hX
    have hab : LambertDigits.PrimeInputs.blockLowerBound X ≤ X :=
      LambertDigits.PrimeInputs.exp_log_rpow_le_self hXpos hlog (by norm_num)
    have hloga : 1 ≤ Real.log (LambertDigits.PrimeInputs.blockLowerBound X) := by
      rw [LambertDigits.PrimeInputs.blockLowerBound, Real.log_exp]
      exact Real.one_le_rpow hlog (by norm_num)
    let M : ℝ := D *
      (LambertDigits.PrimeInputs.modulusBound X * (10 * LambertDigits.Collision.lambda X + 2)) ^ (7 : ℕ)
    have hM : 0 ≤ M := by
      dsimp [M, LambertDigits.PrimeInputs.modulusBound]
      positivity
    have hpoint : ∀ σ ∈ Icc (sigmaBoundary X) (sigmaBoundary (LambertDigits.PrimeInputs.blockLowerBound X)),
        ‖lQuotient χ σ (-t)‖ ≤ M := by
      intro σ hσ
      have hσlo : 1 < σ := (one_lt_sigma_boundary (ha.trans hab)).trans_le hσ.1
      have hσhi : σ ≤ 2 := hσ.2.trans (sigma_boundary_le_two hloga)
      have hh := hQ q χ hχ σ (-t) hσlo hσhi
      simp only [abs_neg] at hh
      have hprod : (q : ℝ) * (|t| + 2) ≤
          LambertDigits.PrimeInputs.modulusBound X * (10 * LambertDigits.Collision.lambda X + 2) := by
        apply mul_le_mul hqX (by linarith)
        · positivity
        · exact Real.rpow_nonneg (by linarith) _
      exact hh.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hprod 7) hD.le)
    have hInt := horizontalLogIntegral_norm_le χ t ha hab hM hpoint
    have hIntOne : ‖horizontalLogIntegral χ t (LambertDigits.PrimeInputs.blockLowerBound X) X‖ ≤ 1 :=
      hInt.trans hRate
    exact (norm_le_norm_sub_add
      (LambertDigits.PrimeInputs.primeBlockSum χ t (LambertDigits.PrimeInputs.blockLowerBound X) X)
      (horizontalLogIntegral χ t (LambertDigits.PrimeInputs.blockLowerBound X) X)).trans
      (add_le_add (hT q χ t _ _ ha hab) hIntOne)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hevent
  refine ⟨C + 1, max (Real.exp (Real.exp 1)) X₀, by linarith,
    le_max_left _ _, ?_⟩
  intro X hX
  exact hX₀ X ((le_max_right _ _).trans hX)

private theorem norm_poleTerm_le {σ τ : ℝ} (hτ : 0 < |τ|) :
    ‖(1 : ℂ) / (complexPoint σ τ - 1)‖ ≤ 1 / |τ| := by
  have hi : |τ| ≤ ‖complexPoint σ τ - 1‖ := by
    simpa [complexPoint] using Complex.abs_im_le_norm (complexPoint σ τ - 1)
  rw [norm_div, norm_one]
  exact div_le_div_of_nonneg_left zero_le_one hτ hi

/-- The literal middle target contract; q is removed before the zeta analysis. -/
theorem prime_block_mean_height_from_zeta
    (hTransfer : powersBlockTransfer)
    (hZetaFern : zetaFarQuotientBound)
    (hZetaPol : zetaPoleRemainderBound) : LambertDigits.PrimeInputs.primeBlockMeanHeight := by
  obtain ⟨C, hC, hT⟩ := hTransfer
  obtain ⟨D, hD, hFern⟩ := hZetaFern
  obtain ⟨E, hE, hPol⟩ := hZetaPol
  have hevent : ∀ᶠ X : ℝ in atTop,
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ LambertDigits.PrimeInputs.modulusBound X →
      ∀ t : ℝ, (Real.log X) ^ (-1 / 2 : ℝ) ≤ |t| →
        |t| < 10 * LambertDigits.Collision.lambda X →
        ‖LambertDigits.PrimeInputs.primeBlockSum (1 : DirichletCharacter ℂ q) t
          (LambertDigits.PrimeInputs.meanLowerBound X) (X ^ (2 : ℕ))‖ ≤ C + E + 1 := by
    filter_upwards [eventually_mean_rate_le_one D,
      LambertDigits.PrimeInputs.mean_lower_bound_tendsto.eventually_ge_atTop 2,
      Real.tendsto_log_atTop.eventually_ge_atTop 1,
      LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop 1,
      eventually_gt_atTop (1 : ℝ)] with X hRate ha hlog hl hX
    intro q hq hqX t htlo hthi
    have hXpos : 0 < X := zero_lt_one.trans hX
    have hab : LambertDigits.PrimeInputs.meanLowerBound X ≤ X ^ (2 : ℕ) :=
      (LambertDigits.PrimeInputs.exp_log_rpow_le_self hXpos hlog (by norm_num)).trans (by nlinarith)
    have hloga : 1 ≤ Real.log (LambertDigits.PrimeInputs.meanLowerBound X) := by
      rw [LambertDigits.PrimeInputs.log_mean_lower_bound]
      exact Real.one_le_rpow hlog (by norm_num)
    have hlogapos : 0 < Real.log (LambertDigits.PrimeInputs.meanLowerBound X) :=
      zero_lt_one.trans_le hloga
    have hqa : (q : ℝ) ≤ LambertDigits.PrimeInputs.meanLowerBound X :=
      (hqX.trans (LambertDigits.PrimeInputs.modulus_bound_le_log_mean hlog)).trans
        (Real.log_le_self (by linarith : 0 ≤ LambertDigits.PrimeInputs.meanLowerBound X))
    rw [principal_prime_block_sum_eq_mod_one hq hqa t]
    have hτ : 0 < |t| := abs_pos.mpr (LambertDigits.PrimeInputs.mean_height_ne_zero hX htlo)
    have hInt : ‖horizontalLogIntegral (1 : DirichletCharacter ℂ 1) t
        (LambertDigits.PrimeInputs.meanLowerBound X) (X ^ (2 : ℕ))‖ ≤ E + 1 := by
      by_cases ht : |t| ≤ 1
      · have hinv : 1 / |t| ≤ Real.log (LambertDigits.PrimeInputs.meanLowerBound X) := by
          apply (div_le_iff₀ hτ).mpr
          simpa only [mul_comm] using LambertDigits.PrimeInputs.mean_denominator_lower hX htlo
        have hpoint : ∀ σ ∈ Icc (sigmaBoundary (X ^ (2 : ℕ)))
            (sigmaBoundary (LambertDigits.PrimeInputs.meanLowerBound X)),
            ‖lQuotient (1 : DirichletCharacter ℂ 1) σ (-t)‖ ≤
              E + Real.log (LambertDigits.PrimeInputs.meanLowerBound X) := by
          intro σ hσ
          have hslo : 1 < σ := (one_lt_sigma_boundary (ha.trans hab)).trans_le hσ.1
          have hshi : σ ≤ 2 := hσ.2.trans (sigma_boundary_le_two hloga)
          have hh := hPol σ (-t) hslo hshi (by simpa only [abs_neg] using ht)
          have hPole : ‖(1 : ℂ) / (complexPoint σ (-t) - 1)‖ ≤
              Real.log (LambertDigits.PrimeInputs.meanLowerBound X) :=
            (norm_poleTerm_le (by simpa only [abs_neg] using hτ)).trans
              (by simpa only [abs_neg] using hinv)
          have hTri := norm_le_norm_sub_add
            (lQuotient (1 : DirichletCharacter ℂ 1) σ (-t))
            (-((1 : ℂ) / (complexPoint σ (-t) - 1)))
          simp only [sub_neg_eq_add, norm_neg] at hTri
          exact hTri.trans (add_le_add hh hPole)
        have hh := horizontalLogIntegral_norm_le
          (1 : DirichletCharacter ℂ 1) t ha hab (by positivity) hpoint
        apply hh.trans
        apply (div_le_iff₀ hlogapos).mpr
        nlinarith [mul_le_mul_of_nonneg_left hloga hE.le]
      · have hthi' : 1 ≤ |t| := (lt_of_not_ge ht).le
        let M : ℝ := D * (10 * LambertDigits.Collision.lambda X + 2) ^ (5 : ℕ)
        have hpoint : ∀ σ ∈ Icc (sigmaBoundary (X ^ (2 : ℕ)))
            (sigmaBoundary (LambertDigits.PrimeInputs.meanLowerBound X)),
            ‖lQuotient (1 : DirichletCharacter ℂ 1) σ (-t)‖ ≤ M := by
          intro σ hσ
          have hslo : 1 < σ := (one_lt_sigma_boundary (ha.trans hab)).trans_le hσ.1
          have hshi : σ ≤ 2 := hσ.2.trans (sigma_boundary_le_two hloga)
          have hh := hFern σ (-t) hslo hshi (by simpa only [abs_neg] using hthi')
          simp only [abs_neg] at hh
          exact hh.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith : |t| + 2 ≤
              10 * LambertDigits.Collision.lambda X + 2) 5) hD.le)
        have hh := horizontalLogIntegral_norm_le
          (1 : DirichletCharacter ℂ 1) t ha hab (by dsimp [M]; positivity) hpoint
        have hhOne : ‖horizontalLogIntegral (1 : DirichletCharacter ℂ 1) t
            (LambertDigits.PrimeInputs.meanLowerBound X) (X ^ (2 : ℕ))‖ ≤ 1 := hh.trans hRate
        exact hhOne.trans (by linarith)
    have hh := (norm_le_norm_sub_add
      (LambertDigits.PrimeInputs.primeBlockSum (1 : DirichletCharacter ℂ 1) t
        (LambertDigits.PrimeInputs.meanLowerBound X) (X ^ (2 : ℕ)))
      (horizontalLogIntegral (1 : DirichletCharacter ℂ 1) t
        (LambertDigits.PrimeInputs.meanLowerBound X) (X ^ (2 : ℕ)))).trans
      (add_le_add (hT 1 (1 : DirichletCharacter ℂ 1) t _ _ ha hab) hInt)
    simpa only [add_assoc] using hh
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hevent
  refine ⟨C + E + 1, max (Real.exp (Real.exp 1)) X₀, by linarith,
    le_max_left _ _, ?_⟩
  intro X hX
  exact hX₀ X ((le_max_right _ _).trans hX)

#print axioms horizontalLogIntegral_norm_le
#print axioms principal_prime_block_sum_eq_mod_one
#print axioms prime_block_small_height_from_quotient
#print axioms prime_block_mean_height_from_zeta

end LambertDigits.Primes.SiegelWalfisz
