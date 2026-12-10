import LambertDigits.Pairs.Arithmetic.TameMinusExcess
import LambertDigits.Pairs.Arithmetic.NaturalPairCriteria

/-! # Actual four-way pair criteria for tame integer minus maps -/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Pairs.Arithmetic

/-- Paper: cor:res-natural-conditional (Corollary 3.10), tame extension.
The sole unit class modulo two is the actual mark one.
-/
theorem tamePureUnitClasses (f : ℕ → ℕ) (hf : LambertDigits.Additive.Model.Class f)
    (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ C*v) :
    (tamePureData f hf C hC1 hC).unitClasses 1 1 = {1} := by
  change (range 2).filter (fun γ => Nat.Coprime γ 2) = {1}
  decide

/-- Paper: cor:res-natural-conditional (Corollary 3.10), tame extension.
All four conditions use the actual integer-minus source pairs and the
positive part before the original full dilation average.
-/
theorem tameMinusPairCriteria (f : ℕ → ℕ) (hf : LambertDigits.Additive.Model.Class f)
    (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ C*v) :
    (Tendsto (additiveMinusExcess f) atTop (𝓝 0) ↔
      limsup (fun X : ℝ => (((additiveMinusPairs f X:ℝ)/X):EReal)) atTop ≤ (1/2:EReal)) ∧
    ((limsup (fun X : ℝ => (((additiveMinusPairs f X:ℝ)/X):EReal)) atTop ≤ (1/2:EReal)) ↔
      Tendsto (fun X : ℝ => (additiveMinusPairs f X:ℝ)/X) atTop (𝓝 (1/2))) ∧
    (Tendsto (fun X : ℝ => (additiveMinusPairs f X:ℝ)/X) atTop (𝓝 (1/2)) ↔
      Tendsto (additiveMinusCollision f) atTop (𝓝 (1/2))) := by
  have h := markedPairCriteria (tamePureData f hf C hC1 hC) 1 1 (by norm_num)
  have hc : (tamePureData f hf C hC1 hC).collision 1 1 1 = additiveMinusCollision f := by
    funext Y
    exact tamePureCollision f hf C hC1 hC 1 le_rfl Y
  simpa only [LambertDigits.NumberFields.Galois.PartiallyActiveData.totalCumulativePairs,
    LambertDigits.NumberFields.Galois.PartiallyActiveData.totalCollisionConstant,
    LambertDigits.NumberFields.Galois.PartiallyActiveData.ClassCumulativeLimits,
    LambertDigits.NumberFields.Galois.PartiallyActiveData.ClassDyadicLimits,
    tamePureUnitClasses,tamePureExcess f hf C hC1 hC 1 le_rfl,
    sum_singleton,mem_singleton,forall_eq,
    tamePureCumulativePairs f hf C hC1 hC 1 le_rfl,
    hc,
    tamePureCollisionConstant f hf C hC1 hC 1 le_rfl 1,
    ite_true,EReal.coe_div,EReal.coe_one,
    show ((2:ℝ):EReal)=(2:EReal) by rfl] using h

end LambertDigits.Pairs.Arithmetic

#print axioms LambertDigits.Pairs.Arithmetic.tameMinusPairCriteria
