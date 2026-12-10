import LambertDigits.Primes.SiegelWalfisz.Blocks

/-! # The uniform reciprocal character block used for quadratic Galois data

The existing named right-half-plane quotient bound is polynomial in the
actual modulus. Its transfer to prime reciprocals is uniform in both
endpoints. Consequently the window in Corollary is admitted directly;
no additional Siegel--Walfisz assertion is assumed. The two existing analytic
providers are discharged in the separate assembly layer.
-/
noncomputable section
open Filter Real LambertDigits.Collision LambertDigits.Primes.SiegelWalfisz
open scoped Classical Topology BigOperators
namespace LambertDigits.Partial

/-- Paper: cor:galois-ternary (Corollary G.6), the finite reciprocal
nonprincipal character block with its actual modulus and lower endpoint.
-/
theorem reciprocalCharacterBlockBound (hTransferSource : powersBlockTransfer)
    (hQuotientSource : smallLQuotientBound) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      ∀ q : ℕ, 0 < q → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ a b : ℝ, 2 ≤ a → a ≤ b → 1 ≤ log a →
        ‖LambertDigits.PrimeInputs.primeBlockSum χ 0 a b‖ ≤ C + K * (2 * (q : ℝ)) ^ (7 : ℕ) / log a := by
  obtain ⟨C, hC, hTransfer⟩ := hTransferSource
  obtain ⟨K, hK, hQuotient⟩ := hQuotientSource
  refine ⟨C, K, hC, hK, ?_⟩
  intro q hq χ hχ a b ha hab hloga
  letI : NeZero q := ⟨hq.ne'⟩
  have hPoint : ∀ σ ∈ Set.Icc (sigmaBoundary b) (sigmaBoundary a),
      ‖lQuotient χ σ (-(0 : ℝ))‖ ≤ K * (2 * (q : ℝ)) ^ (7 : ℕ) := by
    intro σ hσ
    have hlo : 1 < σ := (one_lt_sigma_boundary (ha.trans hab)).trans_le hσ.1
    have hhi : σ ≤ 2 := hσ.2.trans (sigma_boundary_le_two hloga)
    simpa only [neg_zero, abs_zero, zero_add, mul_comm (q : ℝ) 2] using
      hQuotient q χ hχ σ 0 hlo hhi
  have hIntegral := horizontalLogIntegral_norm_le χ 0 ha hab
    (show 0 ≤ K * (2 * (q : ℝ)) ^ (7 : ℕ) by positivity) hPoint
  exact (norm_le_norm_sub_add (LambertDigits.PrimeInputs.primeBlockSum χ 0 a b)
    (horizontalLogIntegral χ 0 a b)).trans
      (add_le_add (hTransfer q χ 0 a b ha hab) hIntegral)

/-- Paper: cor:galois-ternary (Corollary G.6), the actual saving
1/4-7/125=97/500 absorbs the product-modulus factor from the fixed field.
-/
theorem quadraticPrimeBlockRateTendsto (K D : ℝ) :
    Tendsto (fun X : ℝ => K * (2 * D * log X ^ (1 / 125 : ℝ)) ^ (7 : ℕ) /
      log (exp (log X ^ (1 / 4 : ℝ)))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun X : ℝ => K * (2 * D) ^ (7 : ℕ) *
      exp (-(97 / 500 : ℝ) * lambda X)) atTop (𝓝 0) := by
    simpa using (poly_exp_lambda_tendsto_zero 0
      (by norm_num : (0 : ℝ) < 97 / 500)).const_mul (K * (2 * D) ^ (7 : ℕ))
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  have hratio : exp ((1 / 125 : ℝ) * lambda X) ^ (7 : ℕ) /
      exp ((1 / 4 : ℝ) * lambda X) = exp (-(97 / 500 : ℝ) * lambda X) := by
    rw [← Real.exp_nat_mul, ← Real.exp_sub]
    congr 1
    ring
  rw [Real.log_exp, LambertDigits.PrimeInputs.log_rpow_eq_exp_lambda hX,
    LambertDigits.PrimeInputs.log_rpow_eq_exp_lambda hX]
  symm
  calc
    _ = K * (2 * D) ^ (7 : ℕ) *
        (exp ((1 / 125 : ℝ) * lambda X) ^ (7 : ℕ) /
          exp ((1 / 4 : ℝ) * lambda X)) := by ring
    _ = _ := by rw [hratio]

/-- Paper: cor:galois-ternary (Corollary G.6), uniform O(1) bound
on precisely J=(exp((log X)^(1/4)),exp((log X)^(2/5))], including
all nonprincipal product characters modulo at most D*Q_X. The constant
precedes the field factor; only the eventual threshold depends on D.
-/
theorem quadraticWindowPrimeBlockBound (hTransferSource : powersBlockTransfer)
    (hQuotientSource : smallLQuotientBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 0 < D →
      ∀ᶠ X : ℝ in atTop,
        ∀ q : ℕ, 0 < q → (q : ℝ) ≤ D * log X ^ (1 / 125 : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          ‖LambertDigits.PrimeInputs.primeBlockSum χ 0
            (exp (log X ^ (1 / 4 : ℝ)))
            (exp (log X ^ (2 / 5 : ℝ)))‖ ≤ C := by
  obtain ⟨C, K, hC, hK, hBlock⟩ := reciprocalCharacterBlockBound hTransferSource hQuotientSource
  refine ⟨C + 1, by linarith, ?_⟩
  intro D hD
  have hLower : Tendsto (fun X : ℝ => exp (log X ^ (1 / 4 : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop
      (by norm_num : (0 : ℝ) < 1 / 4)).comp Real.tendsto_log_atTop)
  filter_upwards [(quadraticPrimeBlockRateTendsto K D).eventually
      (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    hLower.eventually_ge_atTop 2, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with X hRate hLowerX hlog
  intro q hq hqX χ hχ
  have hab : exp (log X ^ (1 / 4 : ℝ)) ≤ exp (log X ^ (2 / 5 : ℝ)) :=
    Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hlog (by norm_num))
  have hloga : 1 ≤ log (exp (log X ^ (1 / 4 : ℝ))) := by
    rw [Real.log_exp]
    exact Real.one_le_rpow hlog (by norm_num)
  have hh := hBlock q hq χ hχ _ _ hLowerX hab hloga
  apply hh.trans
  apply add_le_add (le_refl C)
  calc
    _ ≤ K * (2 * D * log X ^ (1 / 125 : ℝ)) ^ (7 : ℕ) /
        log (exp (log X ^ (1 / 4 : ℝ))) := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      apply mul_le_mul_of_nonneg_left _ hK.le
      apply pow_le_pow_left₀ (by positivity)
      linarith
    _ ≤ 1 := hRate

end LambertDigits.Partial
