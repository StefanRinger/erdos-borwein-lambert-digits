import LambertDigits.Partial.CappedValuationMeans

/-! # Exact finite CRT products for retained prime valuations -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Partial
set_option backward.isDefEq.respectTransparency false

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the exact weighted
CRT product for an arbitrary finite prime set and the literal cap k.
-/
theorem cappedPrimeProductMean (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (k : ℕ) (f : ℕ → ℕ → ℝ) :
    LambertDigits.Arithmetic.Model.residueAverage (∏ p ∈ S, p ^ (k + 1))
      (fun n => ∏ p ∈ S, f p (LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n)) =
      ∏ p ∈ S, cappedGeometricMean (p : ℝ)⁻¹ (f p) k := by
  have hcop : Pairwise (fun p q : S =>
      Nat.Coprime (p.val ^ (k + 1)) (q.val ^ (k + 1))) := by
    intro p q hpq
    apply Nat.coprime_pow_primes _ _ (hS p p.property) (hS q q.property)
    intro hpqval
    exact hpq (Subtype.ext hpqval)
  have h := residueAverageCoprimeProduct
    (fun p : S => p.val ^ (k + 1))
    (fun p => pow_pos (hS p p.property).pos _) hcop
    (fun p n => f p.val (LambertDigits.Resonance.ZeroBlocks.cappedValuation p.val (k + 1) n))
    (by
      intro p m n hmn
      exact congrArg (f p.val)
        (LambertDigits.Resonance.ZeroBlocks.cappedValuation_eq_of_modEq (dvd_refl _) hmn))
  have hl : (∏ p : S, LambertDigits.Arithmetic.Model.residueAverage (p.val ^ (k + 1))
      (fun n => f p.val (LambertDigits.Resonance.ZeroBlocks.cappedValuation p.val (k + 1) n))) =
      ∏ p : S, cappedGeometricMean (p.val : ℝ)⁻¹ (f p.val) k := by
    apply prod_congr rfl
    intro p hp
    exact cappedValuationMean (hS p p.property) k (f p.val)
  have hQ : (∏ p : S, p.val ^ (k + 1)) = ∏ p ∈ S, p ^ (k + 1) :=
    Finset.prod_coe_sort S (fun p : ℕ => p ^ (k + 1))
  have hf : (fun n => ∏ p : S, f p.val
      (LambertDigits.Resonance.ZeroBlocks.cappedValuation p.val (k + 1) n)) =
      (fun n => ∏ p ∈ S, f p (LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n)) := by
    funext n
    exact Finset.prod_coe_sort S
      (fun p : ℕ => f p (LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n))
  have hr : (∏ p : S, cappedGeometricMean (p.val : ℝ)⁻¹ (f p.val) k) =
      ∏ p ∈ S, cappedGeometricMean (p : ℝ)⁻¹ (f p) k :=
    Finset.prod_coe_sort S (fun p : ℕ => cappedGeometricMean (p : ℝ)⁻¹ (f p) k)
  have hh := h.trans hl
  rw [hQ, hf, hr] at hh
  exact hh

/-- Paper: eq:gaussian-unit-mass (Equation G.6), a finite conjunction
of local tests is exactly the product of its zero-one indicators.
-/
theorem finitePredicateIndicatorProduct (S : Finset ℕ) (A : ℕ → Prop) :
    (if ∀ p ∈ S, A p then (1 : ℝ) else 0) =
      ∏ p ∈ S, if A p then (1 : ℝ) else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
      simp only [mem_insert, forall_eq_or_imp, prod_insert hp]
      by_cases hAp : A p <;> simp [hAp, ← ih]

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the exact retained
prime and valuation-cutoff predicate density. The last local atom
represents every valuation at least k, including the zero residue.
-/
theorem cappedValuationPredicateDensity (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (k : ℕ) (A : ℕ → ℕ → Prop) :
    LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity
      (fun n => ∀ p ∈ S, A p (LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n))
      (∏ p ∈ S, p ^ (k + 1)) =
      ∏ p ∈ S, cappedGeometricMean (p : ℝ)⁻¹
        (fun v => if A p v then (1 : ℝ) else 0) k := by
  rw [LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity_eq_average]
  calc
    _ = LambertDigits.Arithmetic.Model.residueAverage (∏ p ∈ S, p ^ (k + 1))
        (fun n => ∏ p ∈ S,
          if A p (LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n) then (1 : ℝ) else 0) := by
      unfold LambertDigits.Arithmetic.Model.residueAverage
      congr 1
      apply sum_congr rfl
      intro n hn
      classical
      dsimp only
      by_cases hA : ∀ p ∈ S, A p (LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n)
      · have hprod : (∏ p ∈ S,
            if A p (LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n)
              then (1 : ℝ) else 0) = 1 :=
          prod_eq_one (fun p hp => if_pos (hA p hp))
        simp only [hA, ↓reduceIte, hprod]
        exact if_pos hA
      · have hNot := hA
        push_neg at hA
        obtain ⟨p, hp, hAp⟩ := hA
        have hprod : (∏ p ∈ S,
            if A p (LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n)
              then (1 : ℝ) else 0) = 0 := prod_eq_zero hp (if_neg hAp)
        simp only [hNot, ↓reduceIte, hprod]
    _ = _ := cappedPrimeProductMean S hS k
      (fun p v => if A p v then (1 : ℝ) else 0)

end LambertDigits.Partial
