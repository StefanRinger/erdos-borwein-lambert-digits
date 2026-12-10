import LambertDigits.Partial.NegativeCharacterWindow

/-! # The uniform negative-character mismatch rate

The only analytic providers in this file are the already available
right-half-plane quotient bound and its prime-block transfer. Their
uniform block estimate, the exact induced-product identity, and Mertens
prove the manuscript's actual halfMismatch lower bound.
-/

noncomputable section
open Filter Finset LambertDigits.Correlation.Interface LambertDigits.Primes.SiegelWalfisz
open scoped Classical BigOperators Topology
namespace LambertDigits.Partial

/-- Paper: cor:galois-ternary (Corollary G.6), the literal mismatch
satisfies Delta_A(X) >= 3*lambda/40-C when the active primes agree, outside
a fixed threshold, with the plus primes of a real character. The absolute
constant precedes all data; only the eventual threshold depends on them.
-/
theorem negativeCharacterMismatchRate
    (hTransferSource : powersBlockTransfer)
    (hQuotientSource : smallLQuotientBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Set ℕ) (m : ℕ), 0 < m →
      ∀ χ : DirichletCharacter ℂ m, χ.IsQuadratic →
      ∀ B : ℝ, (∀ p : ℕ, p.Prime → B < (p : ℝ) →
        (p ∈ P ↔ χ (p : ZMod m) = 1)) →
      ∀ A : ℝ, ∀ᶠ X : ℝ in atTop,
        (3 / 40 : ℝ) * lam X - C ≤ halfMismatch P A X := by
  obtain ⟨C, hC, hBlock⟩ :=
    quadraticWindowPrimeBlockBound hTransferSource hQuotientSource
  refine ⟨(C + 1) / 2, by positivity, ?_⟩
  intro P m hm χ hχ B hactive A
  filter_upwards [hBlock (m : ℝ) (by exact_mod_cast hm),
    negativeCharacterBlockEventuallyInside A B,
    negativeCharacterBlockEventuallyCoprime hm,
    negativeCharacterBlockMassLower] with X hblock hwindow hcop hmass
  have hfinite := halfMismatchLowerOfNegativeCharacter P χ hχ A X
    (negativeCharacterBlockPrimes X)
    (fun p hp => (hwindow p hp).1)
    (fun p hp => (hwindow p hp).2.1)
    (fun p hp => (hwindow p hp).2.2.1)
    (fun p hp => hactive p (hwindow p hp).1 (hwindow p hp).2.2.2)
    hcop.1 hcop.2 hC.le (by
      intro q hq hqX ψ _hψ hnonprincipal
      have hmq : 0 < m * q := Nat.mul_pos hm (by omega)
      have hmqX : ((m * q : ℕ) : ℝ) ≤
          (m : ℝ) * Real.log X ^ (1 / 125 : ℝ) := by
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left hqX (Nat.cast_nonneg m)
      have hb := hblock (m * q) hmq hmqX (inducedRealProduct χ ψ) hnonprincipal
      simpa [LambertDigits.PrimeInputs.primeBlockSum, LambertDigits.PrimeInputs.archPhase,
        negativeCharacterBlockPrimes, halfMismatchUpper,
        LambertDigits.PrimeInputs.smallUpperBound] using hb)
  linarith

/-- Paper: cor:galois-ternary (Corollary G.6) and prop:half-import
(Proposition E.16), the proved linear mismatch lower bound implies every
fixed logarithmic threshold required by the half-density theorem.
-/
theorem negativeCharacterMismatchDominatesLog
    (hTransferSource : powersBlockTransfer)
    (hQuotientSource : smallLQuotientBound)
    (P : Set ℕ) {m : ℕ} (hm : 0 < m)
    (χ : DirichletCharacter ℂ m) (hχ : χ.IsQuadratic)
    (B : ℝ) (hactive : ∀ p : ℕ, p.Prime → B < (p : ℝ) →
      (p ∈ P ↔ χ (p : ZMod m) = 1)) (A K : ℝ) :
    ∀ᶠ X : ℝ in atTop, K * Real.log (lam X) ≤ halfMismatch P A X := by
  obtain ⟨C, _, hRate⟩ :=
    negativeCharacterMismatchRate hTransferSource hQuotientSource
  have hlog : Tendsto (fun X : ℝ => Real.log (lam X) / lam X) atTop (𝓝 0) := by
    simpa only [LambertDigits.Arithmetic.Model.PaperParameter.nu, LambertDigits.Arithmetic.Model.PaperParameter.lambda,
      LambertDigits.Correlation.Interface.lam] using LambertDigits.Arithmetic.Model.PaperParameter.nu_div_lambda_tendsto
  have hconst : Tendsto (fun X : ℝ => C / lam X) atTop (𝓝 0) :=
    LambertDigits.PrimeInputs.lambda_tendsto.const_div_atTop C
  have hsmall : Tendsto (fun X : ℝ =>
      (K * Real.log (lam X) + C) / lam X) atTop (𝓝 0) := by
    simpa only [add_div, mul_div_assoc, mul_zero, zero_add] using
      (hlog.const_mul K).add hconst
  filter_upwards [hRate P m hm χ hχ B hactive A,
    hsmall.eventually_le_const (by norm_num : (0 : ℝ) < 3 / 40),
    LambertDigits.PrimeInputs.lambda_tendsto.eventually_gt_atTop 0] with X hrate hsmallX hlam
  change 0 < lam X at hlam
  have hlin := (div_le_iff₀ hlam).mp hsmallX
  linarith

end LambertDigits.Partial
