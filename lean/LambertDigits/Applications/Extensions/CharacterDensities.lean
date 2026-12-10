
import LambertDigits.Applications.Extensions.CharacterOriginalCounts

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology
namespace LambertDigits.Applications.Extensions
/-- Paper: rem:res-partial-scope (Remark G.5), the only nonzero
unit-class density is unchanged by the window depth.
-/
theorem modFourClassDensityAtOne (hAbel : ModFourPrimeAbelBound)
    (R : ℕ) (hR : 0 < R) (φ : ℕ) :
    (modFourPureData hAbel).classDensity 1 R 1 φ =
      (modFourPureData hAbel).classDensity 1 1 1 φ := by
  unfold LambertDigits.NumberFields.Galois.PartiallyActiveData.classDensity
  congr 1
  funext n
  simp only [modFourPureUnit]
  rw [modFourOneResidue R hR]
  norm_num

/-- A zero arithmetic coefficient has exactly zero lower support density. -/
theorem zeroArithmeticSupportDensity :
    LambertDigits.Resonance.ZeroBlocks.supportDensity (fun _ : ℕ => (0 : ℤ)) = 0 := by
  unfold LambertDigits.Resonance.ZeroBlocks.supportDensity
  have he : LambertDigits.Resonance.ZeroBlocks.supportProportion (fun _ => 0) = fun _ => 0 := by
    funext N
    simp [LambertDigits.Resonance.ZeroBlocks.supportProportion]
  rw [he]
  simp

/-- Each literal parity class has natural support density one half. -/
theorem parityIndicatorSupportDensity (φ : ℕ) (hφ : φ < 2) :
    LambertDigits.Resonance.ZeroBlocks.supportDensity (fun n => if n % 2 = φ then 1 else 0) = 1 / 2 := by
  have hper (n : ℕ) : (n + 2) % 2 = φ ↔ n % 2 = φ := by omega
  have ht := LambertDigits.Resonance.ZeroBlocks.predicateProportion_tendsto_of_periodic
    (fun n => n % 2 = φ) (show 0 < 2 by norm_num) hper
  have hd : LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity (fun n => n % 2 = φ) 2 = 1 / 2 := by
    have hcases : φ = 0 ∨ φ = 1 := by omega
    rcases hcases with rfl | rfl <;>
      norm_num [LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity, Finset.range_add_one,
        Finset.filter_insert, Finset.filter_singleton]
  rw [hd] at ht
  have he : LambertDigits.Resonance.ZeroBlocks.supportProportion (fun n => if n % 2 = φ then 1 else 0) =
      LambertDigits.Resonance.ZeroBlocks.predicateProportion (fun n => n % 2 = φ) := by
    funext N
    unfold LambertDigits.Resonance.ZeroBlocks.supportProportion LambertDigits.Resonance.ZeroBlocks.predicateProportion
    apply congrArg (fun A : Finset ℕ => (A.card : ℝ) / (N : ℝ))
    ext n
    by_cases hn : n % 2 = φ <;> simp [hn]
  unfold LambertDigits.Resonance.ZeroBlocks.supportDensity
  rw [he]
  exact ht.liminf_eq

/-- Paper: rem:res-partial-scope (Remark G.5), the exact class-one
mass in either source phase is one half. Its proof uses the actual
exponent and unit, not an independent phase proxy.
-/
theorem modFourClassDensityHalf (hAbel : ModFourPrimeAbelBound)
    (R : ℕ) (hR : 0 < R) (φ : ℕ) (hφ : φ < 2) :
    (modFourPureData hAbel).classDensity 1 R 1 φ = 1 / 2 := by
  have hmod := modFourOneResidue R hR
  have hφZ : (φ : ℤ) < 2 := by exact_mod_cast hφ
  have hφnonneg : (0 : ℤ) ≤ φ := Int.natCast_nonneg φ
  calc
    (modFourPureData hAbel).classDensity 1 R 1 φ =
        LambertDigits.Resonance.ZeroBlocks.supportDensity (fun n => if n % 2 = φ then 1 else 0) := by
      unfold LambertDigits.NumberFields.Galois.PartiallyActiveData.classDensity
      congr 1
      funext n
      have hnmod : ((n % 2 : ℕ) : ℤ) = (n : ℤ) % 2 := by norm_cast
      have hiff :
          ((modFourPureData hAbel).unitMark n ≠ 0 ∧
            (modFourPureData hAbel).unitMark n % (((2 ^ 1) ^ R : ℕ) : ℤ) = (1 : ℤ) ∧
            (((modFourPureData hAbel).exponent n : ℤ) - (1 : ℤ) * n) % 2 = φ) ↔
          n % 2 = φ := by
        simp only [modFourPureUnit, modFourPureExponent, hmod,
          Nat.cast_mul, Nat.cast_ofNat, one_mul, ne_eq, one_ne_zero,
          not_false_eq_true, true_and, and_true]
        omega
      simp only [Nat.cast_one, Nat.cast_ofNat, hiff]
    _ = 1 / 2 := parityIndicatorSupportDensity φ hφ

/-- Paper: rem:res-partial-scope (Remark G.5), every other actual
unit class has zero mass, before taking collision constants.
-/
theorem modFourClassDensityZero (hAbel : ModFourPrimeAbelBound)
    (R : ℕ) (hR : 0 < R) (γ φ : ℕ) (hγ : γ ≠ 1) :
    (modFourPureData hAbel).classDensity 1 R γ φ = 0 := by
  have hγZ : (1 : ℤ) ≠ (γ : ℤ) := by exact_mod_cast Ne.symm hγ
  have hmod := modFourOneResidue R hR
  simpa only [LambertDigits.NumberFields.Galois.PartiallyActiveData.classDensity, modFourPureUnit, hmod,
    hγZ, and_false, false_and, if_false] using zeroArithmeticSupportDensity

/-- Paper: rem:res-partial-scope (Remark G.5), Γ in the sole
possible class is independent of the window depth.
-/
theorem modFourCollisionConstantAtOne (hAbel : ModFourPrimeAbelBound)
    (R : ℕ) (hR : 0 < R) :
    (modFourPureData hAbel).collisionConstant 1 R 1 =
      (modFourPureData hAbel).collisionConstant 1 1 1 := by
  simp only [LambertDigits.NumberFields.Galois.PartiallyActiveData.collisionConstant,
    modFourClassDensityAtOne hAbel R hR]

/-- Paper: rem:res-partial-scope (Remark G.5), the literal Γ₁ is
one half for every positive window depth.
-/
theorem modFourCollisionConstantHalf (hAbel : ModFourPrimeAbelBound)
    (R : ℕ) (hR : 0 < R) :
    (modFourPureData hAbel).collisionConstant 1 R 1 = 1 / 2 := by
  have h0 := modFourClassDensityHalf hAbel R hR 0 (by norm_num)
  have h1 := modFourClassDensityHalf hAbel R hR 1 (by norm_num)
  norm_num [LambertDigits.NumberFields.Galois.PartiallyActiveData.collisionConstant, Finset.sum_range_succ, h0, h1]

/-- Paper: rem:res-partial-scope (Remark G.5), all other original
collision constants vanish exactly.
-/
theorem modFourCollisionConstantZero (hAbel : ModFourPrimeAbelBound)
    (R : ℕ) (hR : 0 < R) (γ : ℕ) (hγ : γ ≠ 1) :
    (modFourPureData hAbel).collisionConstant 1 R γ = 0 := by
  simp only [LambertDigits.NumberFields.Galois.PartiallyActiveData.collisionConstant,
    modFourClassDensityZero hAbel R hR γ _ hγ, zero_pow (by decide : 2 ≠ 0),
    sum_const_zero, mul_zero]

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.modFourClassDensityAtOne
#print axioms LambertDigits.Applications.Extensions.zeroArithmeticSupportDensity
#print axioms LambertDigits.Applications.Extensions.parityIndicatorSupportDensity
#print axioms LambertDigits.Applications.Extensions.modFourClassDensityHalf
#print axioms LambertDigits.Applications.Extensions.modFourClassDensityZero
#print axioms LambertDigits.Applications.Extensions.modFourCollisionConstantAtOne
#print axioms LambertDigits.Applications.Extensions.modFourCollisionConstantHalf
#print axioms LambertDigits.Applications.Extensions.modFourCollisionConstantZero
