import LambertDigits.Pairs.Arithmetic.TameMinusCounts
import LambertDigits.Pairs.Arithmetic.ArithmeticInterfaceCollisionLower

/-! # Actual tame-minus excess and unconditional pair lower bounds -/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Pairs.Arithmetic
variable (f : ℕ → ℕ) (hf : LambertDigits.Additive.Model.Class f) (C : ℕ) (hC1 : 1 ≤ C)
  (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ C*v)

/-- Paper: prop:arith-interface (Proposition 3.3), final paragraph.
Every other unit-class collision count is literally empty. -/
theorem tamePureCollisionZero (R : ℕ) (hR : 1 ≤ R) {γ : ℕ} (hγ : γ ≠ 1)
    (Y : ℝ) : (tamePureData f hf C hC1 hC).collision 1 R γ Y = 0 := by
  have hempty : (((Ioc ⌊Y⌋₊ ⌊2*Y⌋₊) ×ˢ (Ioc ⌊Y⌋₊ ⌊2*Y⌋₊)).filter
      fun p => (tamePureData f hf C hC1 hC).IsClassPair 1 R γ p.1 p.2) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro p hp hpair
    obtain ⟨hn,hm⟩ := mem_product.mp hp
    have hh := (tamePureClassPair f hf C hC1 hC R hR γ p.1 p.2
      (by have := (mem_Ioc.mp hn).1; omega)
      (by have := (mem_Ioc.mp hm).1; omega)).mp hpair
    exact hγ hh.1
  simp only [LambertDigits.NumberFields.Galois.PartiallyActiveData.collision,
    LambertDigits.NumberFields.Galois.PartiallyActiveData.collisionCount,Finset.product_eq_sprod,
    hempty,card_empty,Nat.cast_zero,zero_div]

/-- Paper: prop:arith-interface (Proposition 3.3), final paragraph.
The positive parts in the original marked sum reduce exactly to the
single unmarked positive part. -/
theorem tamePurePointExcess (R : ℕ) (hR : 1 ≤ R) (Y : ℝ) :
    (tamePureData f hf C hC1 hC).pointExcess 1 R Y =
      max 0 (additiveMinusCollision f Y-1/2) := by
  unfold LambertDigits.NumberFields.Galois.PartiallyActiveData.pointExcess
  rw [sum_eq_single 1]
  · rw [tamePureCollision f hf C hC1 hC R hR Y,
      tamePureCollisionConstant f hf C hC1 hC R hR 1]
    simp
  · intro γ hmem hγ
    rw [tamePureCollisionZero f hf C hC1 hC R hR hγ Y,
      tamePureCollisionConstant f hf C hC1 hC R hR γ,if_neg hγ]
    simp
  · intro hnot
    have hpow : 1 < (2 : ℕ)^R := one_lt_pow₀ (by norm_num) (by omega)
    exact (hnot (by simpa [LambertDigits.NumberFields.Galois.PartiallyActiveData.unitClasses] using hpow)).elim

/-- Paper: prop:arith-interface (Proposition 3.3), final paragraph.
At every resolution the genuine marked paper excess equals the original
unmarked tame-minus excess, with no model or final conclusion as input. -/
theorem tamePureExcess (R : ℕ) (hR : 1 ≤ R) :
    (tamePureData f hf C hC1 hC).paperExcess 1 R = additiveMinusExcess f := by
  funext Y
  simp only [LambertDigits.NumberFields.Galois.PartiallyActiveData.paperExcess,
    tamePurePointExcess f hf C hC1 hC R hR,
    additiveMinusExcess,unmarkedDilationExcess]

include hf C hC1 hC

/-- Paper: prop:arith-interface (Proposition 3.3(i)), final paragraph.
The actual cumulative tame-minus pair lower half is unconditional. -/
theorem tameMinusPairsLower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, (1/2-ε)*X ≤ (additiveMinusPairs f X : ℝ) := by
  have hh := (tamePureData f hf C hC1 hC).cumulativePairs_lower
    1 1 1 (by norm_num) ε hε
  simpa only [tamePureCollisionConstant f hf C hC1 hC 1 le_rfl 1,
    tamePureCumulativePairs f hf C hC1 hC 1 le_rfl,ite_true] using hh

/-- Paper: prop:arith-interface (Proposition 3.3(i)), final paragraph.
The same original collision lower bound holds on every fixed near family
and, at eta=1/2, on the full family. -/
theorem tameMinusCollisionMeanLower (η : ℝ) (hη : 0 < η) (hηhalf : η ≤ 1/2)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, 1/2-ε ≤
      (∑ d ∈ LambertDigits.Arithmetic.Model.PaperArray.words Y η,
        additiveMinusCollision f ((LambertDigits.Arithmetic.Model.PaperParameter.D Y : ℝ)*Y/d)) /
        (LambertDigits.Arithmetic.Model.PaperArray.words Y η).card := by
  have hh := (tamePureData f hf C hC1 hC).collisionMean_lower
    1 1 1 (by norm_num) η hη hηhalf ε hε
  simpa only [tamePureCollisionConstant f hf C hC1 hC 1 le_rfl 1,
    LambertDigits.NumberFields.Galois.PartiallyActiveData.collisionMean,
    tamePureCollision f hf C hC1 hC 1 le_rfl,ite_true] using hh

end LambertDigits.Pairs.Arithmetic

#print axioms LambertDigits.Pairs.Arithmetic.tamePureExcess
#print axioms LambertDigits.Pairs.Arithmetic.tameMinusPairsLower
#print axioms LambertDigits.Pairs.Arithmetic.tameMinusCollisionMeanLower
