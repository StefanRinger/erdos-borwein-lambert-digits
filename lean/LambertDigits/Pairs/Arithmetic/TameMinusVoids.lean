import LambertDigits.Pairs.Arithmetic.TameMinusCounts
import LambertDigits.Pairs.Arithmetic.BigOmegaCounts
import LambertDigits.Pairs.Arithmetic.ArithmeticInterfaceVoidLower

/-! # Actual tame-minus empty heights, without upper pair hypotheses -/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Pairs.Arithmetic

/-- Paper: prop:arith-interface (Proposition 3.3(iii)), final paragraph.
Emptiness refers to every positive original source of the integer minus map. -/
def additiveMinusEmpty (f : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → additiveMinusHeight f n ≠ (m : ℤ)

variable (f : ℕ → ℕ) (hf : LambertDigits.Additive.Model.Class f) (C : ℕ) (hC1 : 1 ≤ C)
  (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ C*v)

/-- Paper: prop:arith-interface (Proposition 3.3(iii)), final paragraph.
The actual pure coefficient data has full support, so its void constant
is exactly exp(-1). -/
theorem tamePureSupportDensity :
    (tamePureData f hf C hC1 hC).supportDensity = 1 := by
  apply LambertDigits.Resonance.ZeroBlocks.supportDensity_eq_one_of_nonzero
  intro n hn
  simp [LambertDigits.NumberFields.Galois.PartiallyActiveFactors.coeff,tamePureData,tameLocalFactors,
    Finset.prod_ne_zero_iff]

/-- Paper: prop:arith-interface (Proposition 3.3(iii)), final paragraph.
No exceptional zero mark or omitted source changes the original empty-height test. -/
theorem tamePureEmptyHeight :
    (tamePureData f hf C hC1 hC).EmptyHeight 1 = additiveMinusEmpty f := by
  funext m
  apply propext
  constructor
  · intro h n hn
    have hh := h n hn (by rw [tamePureUnit]; norm_num)
    simpa only [tamePureHeight f hf C hC1 hC (by omega : n ≠ 0)] using hh
  · intro h n hn hmark
    have hh := h n hn
    simpa only [tamePureHeight f hf C hC1 hC (by omega : n ≠ 0)] using hh

include hf C hC1 hC

/-- Paper: prop:arith-interface (Proposition 3.3(iii)), final paragraph.
The genuine tame-minus empty heights have the stated dyadic lower density
at every real scale, with no upper pair or correlation assumption. -/
theorem tameMinusDyadicNonvalues (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      (Real.exp (-1)-ε)*Y ≤ (LambertDigits.Arithmetic.Model.dyadicCount (additiveMinusEmpty f) Y : ℝ) := by
  have hh := (tamePureData f hf C hC1 hC).dyadic_empty_sites_partially_active 1 le_rfl ε hε
  simpa only [tamePureSupportDensity f hf C hC1 hC,tamePureEmptyHeight f hf C hC1 hC]
    using hh

/-- Paper: prop:arith-interface (Proposition 3.3(iii)), final paragraph.
The same original tame-minus empty heights have lower natural density
at least exp(-1), on all real prefix scales. -/
theorem tameMinusNaturalNonvalues (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      (Real.exp (-1)-ε)*X ≤ (LambertDigits.Arithmetic.Model.prefixCount (additiveMinusEmpty f) X : ℝ) := by
  have hh := (tamePureData f hf C hC1 hC).natural_empty_sites_partially_active 1 le_rfl ε hε
  simpa only [tamePureSupportDensity f hf C hC1 hC,tamePureEmptyHeight f hf C hC1 hC]
    using hh

omit hf C hC1 hC

/-- Paper: prop:arith-interface (Proposition 3.3), the explicit
Omega-minus specialization uses its literal finite preimage counter. -/
theorem bigOmegaMinusEmpty :
    additiveMinusEmpty ArithmeticFunction.cardFactors = fun m => bigOmegaMinusCount m = 0 := by
  funext m
  exact propext (bigOmegaMinusCountZeroIff m).symm

/-- Paper: prop:arith-interface (Proposition 3.3(iii)), the explicit
Omega-minus example has its genuine dyadic and natural nonvalue bounds. -/
theorem bigOmegaMinusNonvalues (ε : ℝ) (hε : 0 < ε) :
    (∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      (Real.exp (-1)-ε)*Y ≤
        (LambertDigits.Arithmetic.Model.dyadicCount (fun m => bigOmegaMinusCount m = 0) Y : ℝ)) ∧
    (∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      (Real.exp (-1)-ε)*X ≤
        (LambertDigits.Arithmetic.Model.prefixCount (fun m => bigOmegaMinusCount m = 0) X : ℝ)) := by
  constructor
  · simpa only [bigOmegaMinusEmpty] using tameMinusDyadicNonvalues
      ArithmeticFunction.cardFactors bigOmegaClass 1 le_rfl bigOmegaPrimePowerBound ε hε
  · simpa only [bigOmegaMinusEmpty] using tameMinusNaturalNonvalues
      ArithmeticFunction.cardFactors bigOmegaClass 1 le_rfl bigOmegaPrimePowerBound ε hε

end LambertDigits.Pairs.Arithmetic

#print axioms LambertDigits.Pairs.Arithmetic.tameMinusDyadicNonvalues
#print axioms LambertDigits.Pairs.Arithmetic.tameMinusNaturalNonvalues
#print axioms LambertDigits.Pairs.Arithmetic.bigOmegaMinusNonvalues
