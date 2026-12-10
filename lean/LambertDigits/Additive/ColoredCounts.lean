import LambertDigits.Additive.ResidueMassOne
import LambertDigits.Sieve.PrimeClasses

/-! # The genuine coloured additive prime-count vector

The colour is the original value w(p). Collapsing the entire coloured
vector preserves the one global coupling error; no independent remainder
or mixture of Poisson(1) windows is introduced.
-/
noncomputable section
open Filter Finset
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), each actual prime receives its original bounded value as colour. -/
def valueColor (w : ℕ → ℕ) (C : ℕ) (P : Finset ℕ)
    (hC : ∀ p ∈ P, w p ≤ C) (p : P) : Fin (C + 1) :=
  ⟨w p, Nat.lt_succ_of_le (hC p p.property)⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual additive prime count in the model window. -/
def weightedPrimeCounts (w : ℕ → ℕ) (T P : Finset ℕ) (n : ℕ) : Offset T → ℕ :=
  fun t => ∑ p : P, w p * primePatterns T P n p t

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the full simultaneous weighted colour sum. -/
def collapseColors (C : ℕ) (T : Finset ℕ)
    (z : Offset T × Fin (C + 1) → ℕ) : Offset T → ℕ :=
  fun t => ∑ b : Fin (C + 1), b.val * z (t, b)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual coloured vector collapses to the literal weighted arithmetic count. -/
theorem collapseArithmeticColors (w : ℕ → ℕ) (C : ℕ) (T P : Finset ℕ)
    (hC : ∀ p ∈ P, w p ≤ C) (n : ℕ) :
    collapseColors C T (colorCount T P (valueColor w C P hC) n) =
      weightedPrimeCounts w T P n := by
  funext t
  unfold collapseColors colorCount colorSum weightedPrimeCounts
  simp_rw [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  simp only [Finset.sum_ite_eq', mem_univ, if_true, valueColor]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the genuine colour means add up to the exact active prime-window mean. -/
theorem colorMeansTotal (w : ℕ → ℕ) (C : ℕ) (P : Finset ℕ)
    (hC : ∀ p ∈ P, w p ≤ C) :
    (∑ b : Fin (C + 1), colorMean P (valueColor w C P hC) b) = mean P := by
  unfold colorMean
  rw [sum_comm]
  calc
    _ = ∑ p : P, (p.val : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro p _
      rw [sum_eq_single (valueColor w C P hC p)]
      · simp
      · intro b _ hne
        exact if_neg hne
      · intro h
        exact (h (mem_univ _)).elim
    _ = mean P := by
      simpa only [mean, one_div] using (Finset.sum_coe_sort P (fun p : ℕ => (p : ℝ)⁻¹))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), inactive primes contribute exactly zero to the zero colour when the window is active. -/
theorem zeroColorMean (w : ℕ → ℕ) (C : ℕ) (P : Finset ℕ)
    (hC : ∀ p ∈ P, w p ≤ C) (hactive : ∀ p ∈ P, w p ≠ 0) :
    colorMean P (valueColor w C P hC) 0 = 0 := by
  apply sum_eq_zero
  intro p _
  have he : (0 : Fin (C + 1)) ≠ valueColor w C P hC p := by
    intro h
    have hv := congrArg Fin.val h
    exact hactive p p.property (by simpa only [valueColor, Fin.val_zero] using hv.symm)
  exact if_neg he

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), one coupling of all colours gives the same error for all weighted coordinates at once. -/
theorem weightedColorCouplingError (w : ℕ → ℕ) (C : ℕ) (T P : Finset ℕ)
    (hC : ∀ p ∈ P, w p ≤ C) {N ξ : ℝ} {Q : ℕ} {a : Fin Q}
    (K : ColorModelCoupling N ξ Q T P (valueColor w C P hC) a) :
    K.law.eventMass (fun nz =>
      weightedPrimeCounts w T P nz.1 ≠ collapseColors C T nz.2) ≤ 4 / ξ ^ 4 := by
  apply le_trans _ K.error
  apply K.law.event_mass_mono
  intro nz hne he
  apply hne
  rw [← collapseArithmeticColors w C T P hC nz.1, he]

end LambertDigits.Additive
#print axioms LambertDigits.Additive.collapseArithmeticColors
#print axioms LambertDigits.Additive.colorMeansTotal
#print axioms LambertDigits.Additive.zeroColorMean
#print axioms LambertDigits.Additive.weightedColorCouplingError
