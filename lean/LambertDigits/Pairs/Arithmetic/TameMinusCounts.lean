import LambertDigits.Pairs.Arithmetic.TamePureData
import LambertDigits.Pairs.Arithmetic.PairConditions
import LambertDigits.Pairs.Arithmetic.UnmarkedExcessSelection

/-! # Exact tame minus heights, collision counts and unit-class constants -/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Pairs.Arithmetic

/-- Paper: prop:arith-interface (Proposition 3.3), final paragraph.
The genuine minus height is integer-valued; small negative heights are
not silently clipped by natural subtraction. -/
def additiveMinusHeight (f : ℕ → ℕ) (n : ℕ) : ℤ := (n : ℤ)-(f n : ℤ)

/-- Paper: prop:arith-interface (Proposition 3.3), final paragraph.
The actual unordered cumulative pairs of the integer minus map. -/
def additiveMinusPairs (f : ℕ → ℕ) (X : ℝ) : ℕ :=
  (((Icc 1 ⌊X⌋₊) ×ˢ (Icc 1 ⌊X⌋₊)).filter fun p =>
    p.1 < p.2 ∧ additiveMinusHeight f p.1 = additiveMinusHeight f p.2).card

/-- Paper: prop:arith-interface (Proposition 3.3), final paragraph.
The actual local minus collision statistic retains both original sources. -/
def additiveMinusCollision (f : ℕ → ℕ) (Y : ℝ) : ℝ :=
  ((((Ioc ⌊Y⌋₊ ⌊2*Y⌋₊) ×ˢ (Ioc ⌊Y⌋₊ ⌊2*Y⌋₊)).filter fun p =>
    p.1 < p.2 ∧ additiveMinusHeight f p.1 = additiveMinusHeight f p.2).card : ℝ)/Y

/-- Paper: prop:arith-interface (Proposition 3.3), final paragraph.
The original full positive excess for the tame minus map. -/
def additiveMinusExcess (f : ℕ → ℕ) : ℝ → ℝ :=
  unmarkedDilationExcess (additiveMinusCollision f) (1/2)

variable (f : ℕ → ℕ) (hf : LambertDigits.Additive.Model.Class f) (C : ℕ) (hC1 : 1 ≤ C)
  (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ C*v)

/-- Paper: prop:arith-interface (Proposition 3.3), final paragraph.
The pure construction has exactly the original integer minus height. -/
theorem tamePureHeight {n : ℕ} (hn : n ≠ 0) :
    (tamePureData f hf C hC1 hC).height 1 n = additiveMinusHeight f n := by
  simp only [LambertDigits.NumberFields.Galois.PartiallyActiveData.height,Nat.div_one,
    tamePureExponent f hf C hC1 hC hn,additiveMinusHeight]

/-- Paper: prop:arith-interface (Proposition 3.3), final paragraph.
The genuine nonzero unit class has density one in the sole source phase. -/
theorem tamePureClassDensity (R : ℕ) (hR : 1 ≤ R) (γ : ℕ) :
    (tamePureData f hf C hC1 hC).classDensity 1 R γ 0 =
      if γ = 1 then 1 else 0 := by
  have hpow : 1 < (2 : ℕ)^R := one_lt_pow₀ (by norm_num) (by omega)
  have hmod : (1 : ℤ) % (((2^1)^R : ℕ) : ℤ) = 1 := by
    apply Int.emod_eq_of_lt (by norm_num)
    simpa only [pow_one] using (show (1 : ℤ) < ((2^R : ℕ) : ℤ) by exact_mod_cast hpow)
  have hmod' : (1 : ℤ) % (2 : ℤ)^R = 1 := by
    simpa only [pow_one,Nat.cast_pow,Nat.cast_ofNat] using hmod
  by_cases hγ : γ = 1
  · rw [if_pos hγ]
    apply LambertDigits.Resonance.ZeroBlocks.supportDensity_eq_one_of_nonzero
    intro n hn
    simp [tamePureUnit,hγ,hmod']
  · rw [if_neg hγ]
    have hγ' : (1 : ℤ) ≠ (γ : ℤ) := by exact_mod_cast Ne.symm hγ
    have hz : LambertDigits.Resonance.ZeroBlocks.supportDensity (fun _ => 0) = 0 := by
      unfold LambertDigits.Resonance.ZeroBlocks.supportDensity
      have he : LambertDigits.Resonance.ZeroBlocks.supportProportion (fun _ => 0) = fun _ => 0 := by
        funext N
        simp [LambertDigits.Resonance.ZeroBlocks.supportProportion]
      rw [he]
      simp
    simpa [LambertDigits.NumberFields.Galois.PartiallyActiveData.classDensity,tamePureUnit,hmod',hγ'] using hz

/-- Paper: prop:arith-interface (Proposition 3.3), final paragraph.
The actual collision constant is one half in class one and zero elsewhere. -/
theorem tamePureCollisionConstant (R : ℕ) (hR : 1 ≤ R) (γ : ℕ) :
    (tamePureData f hf C hC1 hC).collisionConstant 1 R γ =
      if γ = 1 then 1/2 else 0 := by
  simp only [LambertDigits.NumberFields.Galois.PartiallyActiveData.collisionConstant,Nat.cast_one,
    mul_one,Finset.sum_range_one,tamePureClassDensity f hf C hC1 hC R hR γ]
  split_ifs <;> norm_num

/-- Paper: prop:arith-interface (Proposition 3.3), final paragraph.
For positive sources the marked pair predicate is precisely the original
minus equality in the single nonzero unit class. -/
theorem tamePureClassPair (R : ℕ) (hR : 1 ≤ R) (γ n m : ℕ)
    (hn : n ≠ 0) (hm : m ≠ 0) :
    (tamePureData f hf C hC1 hC).IsClassPair 1 R γ n m ↔
      γ = 1 ∧ n < m ∧ additiveMinusHeight f n = additiveMinusHeight f m := by
  have hpow : 1 < (2 : ℕ)^R := one_lt_pow₀ (by norm_num) (by omega)
  have hmod : (1 : ℤ) % (((2^1)^R : ℕ) : ℤ) = 1 := by
    apply Int.emod_eq_of_lt (by norm_num)
    simpa only [pow_one] using (show (1 : ℤ) < ((2^R : ℕ) : ℤ) by exact_mod_cast hpow)
  simp only [LambertDigits.NumberFields.Galois.PartiallyActiveData.IsClassPair,tamePureUnit,hmod,
    tamePureExponent f hf C hC1 hC hn,tamePureExponent f hf C hC1 hC hm,
    Nat.cast_one,one_mul,additiveMinusHeight]
  constructor
  · intro h
    exact ⟨by exact_mod_cast h.2.2.2.1.symm,h.1,by linarith [h.2.2.2.2.2]⟩
  · rintro ⟨rfl,hnm,heq⟩
    refine ⟨hnm,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
    linarith

/-- Paper: prop:arith-interface (Proposition 3.3), final paragraph.
The marked cumulative counter is exactly the actual tame minus counter. -/
theorem tamePureCumulativePairs (R : ℕ) (hR : 1 ≤ R) (X : ℝ) :
    (tamePureData f hf C hC1 hC).cumulativePairs 1 R 1 X = additiveMinusPairs f X := by
  apply congrArg Finset.card
  apply filter_congr
  intro p hp
  obtain ⟨hn,hm⟩ := mem_product.mp hp
  simpa only [true_and] using
    tamePureClassPair f hf C hC1 hC R hR 1 p.1 p.2
      (by have := (mem_Icc.mp hn).1; omega)
      (by have := (mem_Icc.mp hm).1; omega)

/-- Paper: prop:arith-interface (Proposition 3.3), final paragraph.
The marked dyadic counter is the actual tame minus collision statistic. -/
theorem tamePureCollision (R : ℕ) (hR : 1 ≤ R) (Y : ℝ) :
    (tamePureData f hf C hC1 hC).collision 1 R 1 Y = additiveMinusCollision f Y := by
  unfold LambertDigits.NumberFields.Galois.PartiallyActiveData.collision additiveMinusCollision
  congr 2
  apply congrArg Finset.card
  apply filter_congr
  intro p hp
  obtain ⟨hn,hm⟩ := mem_product.mp hp
  simpa only [true_and] using
    tamePureClassPair f hf C hC1 hC R hR 1 p.1 p.2
      (by have := (mem_Ioc.mp hn).1; omega)
      (by have := (mem_Ioc.mp hm).1; omega)

end LambertDigits.Pairs.Arithmetic

#print axioms LambertDigits.Pairs.Arithmetic.tamePureClassPair
#print axioms LambertDigits.Pairs.Arithmetic.tamePureCumulativePairs
#print axioms LambertDigits.Pairs.Arithmetic.tamePureCollision
