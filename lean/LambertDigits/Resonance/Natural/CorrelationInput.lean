import LambertDigits.Resonance.Natural.Assumptions
import LambertDigits.Correlation.Natural.NatCorrelation
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.Normalization

/-! # The fully active natural correlation input

The public target is `correlationInputNat_of_theoremAS`:
`LambertDigits.Correlation.Interface.FullyActiveCorrelationBound → ∀ A, CorrelationInputNat {p | p.Prime} A`.
The literal target proposition is specified first in `Assumptions`.

The existing LambertDigits.Correlation.Natural theorem supplies the analytic estimate. The small
adapters below remove its normalization at zero and handle its excluded
zero-function case. Every term of the prefix has positive arguments, so
these adapters preserve the correlation exactly.
-/

noncomputable section

open scoped BigOperators Classical

namespace LambertDigits.Resonance.Natural

/-- Paper: hyp:log-correlation (Hypothesis H_nat, Section),
the exact ordinary normalization from the paper.
-/
theorem norm_naturalCorrelation_eq (g₁ g₂ : ℕ → ℂ) (h : ℕ)
    {Z : ℝ} (hZ : 0 ≤ Z) :
    ‖LambertDigits.Correlation.Natural.natCorrelation g₁ g₂ h Z‖ =
      (1 / Z) * ‖∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, g₁ (n + h) * g₂ n‖ := by
  simp only [LambertDigits.Correlation.Natural.natCorrelation, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hZ]
  ring

/-- Paper: hyp:log-correlation (Hypothesis H_nat, Section),
changing either factor only at zero leaves the prefix unchanged.
-/
theorem naturalCorrelation_zeroNormalize (g₁ g₂ : ℕ → ℂ)
    (h : ℕ) (Z : ℝ) :
    LambertDigits.Correlation.Natural.natCorrelation (LambertDigits.Correlation.Construction.zeroNormalize g₁)
        (LambertDigits.Correlation.Construction.zeroNormalize g₂) h Z =
      LambertDigits.Correlation.Natural.natCorrelation g₁ g₂ h Z := by
  unfold LambertDigits.Correlation.Natural.natCorrelation
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have hnpos : 0 < n := by
    have := (Finset.mem_Icc.mp hn).1
    omega
  rw [LambertDigits.Correlation.Construction.zeroNormalize_positive g₁ (by omega : 0 < n + h),
    LambertDigits.Correlation.Construction.zeroNormalize_positive g₂ hnpos]

/-- Paper: hyp:log-correlation (Hypothesis H_nat, Section),
the vanishing first factor on positive arguments.
-/
theorem naturalCorrelation_zero_left {g₁ : ℕ → ℂ}
    (g₂ : ℕ → ℂ) (h : ℕ) (Z : ℝ)
    (hg₁ : ∀ n : ℕ, 0 < n → g₁ n = 0) :
    LambertDigits.Correlation.Natural.natCorrelation g₁ g₂ h Z = 0 := by
  unfold LambertDigits.Correlation.Natural.natCorrelation
  have hs : (∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, g₁ (n + h) * g₂ n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have hnpos : 0 < n := by
      have := (Finset.mem_Icc.mp hn).1
      omega
    rw [hg₁ (n + h) (by omega), zero_mul]
  rw [hs, zero_div]

/-- Paper: hyp:log-correlation (Hypothesis H_nat, Section),
the vanishing second factor on positive arguments.
-/
theorem naturalCorrelation_zero_right (g₁ : ℕ → ℂ)
    {g₂ : ℕ → ℂ} (h : ℕ) (Z : ℝ)
    (hg₂ : ∀ n : ℕ, 0 < n → g₂ n = 0) :
    LambertDigits.Correlation.Natural.natCorrelation g₁ g₂ h Z = 0 := by
  unfold LambertDigits.Correlation.Natural.natCorrelation
  have hs : (∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, g₁ (n + h) * g₂ n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have hnpos : 0 < n := by
      have := (Finset.mem_Icc.mp hn).1
      omega
    rw [hg₂ n hnpos, mul_zero]
  rw [hs, zero_div]

/-- Paper: hyp:log-correlation (Hypothesis H_nat, Section),
the normalized fully active input for the existing natural theorem.
-/
theorem primePairOnPrefix_allPrimes_zeroNormalize
    {A Z ϑ : ℝ} {g₁ g₂ : ℕ → ℂ}
    (hg : PrimePairOnPrefix {p : ℕ | p.Prime} A Z g₁ g₂ ϑ)
    (h₁ : g₁ 1 = 1) (h₂ : g₂ 1 = 1) :
    LambertDigits.Correlation.Logarithmic.purePrimeValuePair A Z
      (LambertDigits.Correlation.Construction.zeroNormalize g₁) (LambertDigits.Correlation.Construction.zeroNormalize g₂) ϑ := by
  refine ⟨(LambertDigits.Correlation.Natural.one_bounded_multiplicative_iff _).mp
      (LambertDigits.Correlation.Construction.zeroNormalize_multiplicative hg.1 h₁),
    (LambertDigits.Correlation.Natural.one_bounded_multiplicative_iff _).mp
      (LambertDigits.Correlation.Construction.zeroNormalize_multiplicative hg.2.1 h₂), ?_⟩
  intro p hp hlo hhi
  rw [LambertDigits.Correlation.Construction.zeroNormalize_positive g₁ hp.pos,
    LambertDigits.Correlation.Construction.zeroNormalize_positive g₂ hp.pos]
  simpa only [Set.mem_setOf_eq, hp, ↓reduceIte,
    LambertDigits.Correlation.Natural.ePhase_eq_ePhase] using hg.2.2 p hp hlo hhi

/-- Paper: hyp:log-correlation (Hypothesis H_nat, Section),
the existing normalized contract implies the positive-domain contract.
-/
theorem correlationInputNat_of_hNat (hNat : LambertDigits.Correlation.Natural.HNat) :
    ∀ A : ℝ, CorrelationInputNat {p : ℕ | p.Prime} A := by
  intro A hA ε hε
  obtain ⟨Z₀, hZ₀, hbound⟩ := hNat A hA ε hε
  refine ⟨Z₀, hZ₀, ?_⟩
  intro Z hZ g₁ g₂ ϑ hg hgap h hh₁ hh₂
  have hZnonneg : 0 ≤ Z :=
    (Real.exp_pos (Real.exp 1)).le.trans (hZ₀.trans hZ)
  rw [← norm_naturalCorrelation_eq g₁ g₂ h hZnonneg]
  rcases LambertDigits.Correlation.Construction.positiveMultiplicative_one_cases hg.1 with h₁zero | h₁one
  · rw [naturalCorrelation_zero_left g₂ h Z
      (fun n hn => LambertDigits.Correlation.Construction.positiveMultiplicative_zero hg.1 h₁zero hn)]
    simpa only [norm_zero] using
      div_nonneg hε.le (sq_nonneg (LambertDigits.Correlation.Interface.lam Z))
  rcases LambertDigits.Correlation.Construction.positiveMultiplicative_one_cases hg.2.1 with h₂zero | h₂one
  · rw [naturalCorrelation_zero_right g₁ h Z
      (fun n hn => LambertDigits.Correlation.Construction.positiveMultiplicative_zero hg.2.1 h₂zero hn)]
    simpa only [norm_zero] using
      div_nonneg hε.le (sq_nonneg (LambertDigits.Correlation.Interface.lam Z))
  have hnormalized := primePairOnPrefix_allPrimes_zeroNormalize hg h₁one h₂one
  have hgap' : LambertDigits.Collision.distanceOfIntegers
      ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z ^ (-1 / 4 : ℝ)) ϑ := by
    simpa only [LambertDigits.Correlation.Interface.DistanceAtLeast, LambertDigits.Collision.distanceOfIntegers,
      LambertDigits.Correlation.Interface.lam, LambertDigits.Collision.lambda, neg_div] using hgap
  have hb := hbound Z hZ (LambertDigits.Correlation.Construction.zeroNormalize g₁)
    (LambertDigits.Correlation.Construction.zeroNormalize g₂) ϑ hnormalized hgap' h hh₁ hh₂
  rw [naturalCorrelation_zeroNormalize] at hb
  exact hb

/-- Paper: hyp:log-correlation (Hypothesis H_nat, Section),
the fully active natural input follows from Theorem AS.
-/
theorem correlationInputNat_of_theoremAS (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    ∀ A : ℝ, CorrelationInputNat {p : ℕ | p.Prime} A :=
  correlationInputNat_of_hNat (LambertDigits.Correlation.Natural.h_nat_from_theorem_as hAS)

#check @correlationInputNat_of_theoremAS
#print axioms norm_naturalCorrelation_eq
#print axioms naturalCorrelation_zeroNormalize
#print axioms naturalCorrelation_zero_left
#print axioms naturalCorrelation_zero_right
#print axioms primePairOnPrefix_allPrimes_zeroNormalize
#print axioms correlationInputNat_of_hNat
#print axioms correlationInputNat_of_theoremAS

end LambertDigits.Resonance.Natural
