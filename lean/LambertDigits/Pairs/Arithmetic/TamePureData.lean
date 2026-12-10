import LambertDigits.NumberFields.Galois.Foundations
import LambertDigits.Additive.Model.Arithmetic
import LambertDigits.Resonance.ZeroBlocks.Coefficients

/-! # Actual fully active pure data for each tame additive minus shift -/

noncomputable section
open Finset
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Pairs.Arithmetic

/-- Paper: prop:arith-interface (Proposition 3.3), final paragraph.
The actual local factors 2^(f(p^v)) realize every tame additive function;
all primes are active and no exceptional prime is introduced. -/
def tameLocalFactors (f : ℕ → ℕ) (hf : LambertDigits.Additive.Model.Class f)
    (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ C*v) :
    LambertDigits.NumberFields.Galois.PartiallyActiveFactors (2^1) where
  two_le_a := by norm_num
  S₀ := ∅
  S₀_prime := by simp
  P₀ := {p : ℕ | Nat.Prime p}
  P₀_prime := fun _ hp => hp
  P₀_disjoint := by simp
  G := fun p v => (2 : ℤ)^(f (p^v))
  H := fun _ _ => 1
  G_zero := by intro p hp hS; simp [LambertDigits.Additive.Model.additive.map_one hf.additive]
  G_one_active := by intro p hp; simp [hf.prime p hp]
  G_one_inactive := by intro p hp hS hP; exact (hP hp).elim
  H_zero := by simp
  K := (2 : ℝ)^C
  two_le_K := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hC1)
  C := fun _ => 1
  one_le_C := by simp
  G_growth := by
    intro p hp hS v
    have hv : f (p^v) ≤ C*v := by
      by_cases hzero : v = 0
      · simp [hzero,LambertDigits.Additive.Model.additive.map_one hf.additive]
      · exact hC p v hp (by omega)
    push_cast
    rw [abs_of_nonneg (by positivity),← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hv
  H_growth := by simp
  κ₀ := 1
  κ₀_pos := by norm_num
  active_mertens := LambertDigits.Resonance.ZeroBlocks.activeMertens_all_primes

/-- Paper: prop:arith-interface (Proposition 3.3), final paragraph.
The actual exponent is the prime-power decomposition of f and every
unit mark is one. This data construction uses no correlation theorem. -/
def tamePureData (f : ℕ → ℕ) (hf : LambertDigits.Additive.Model.Class f)
    (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ C*v) :
    LambertDigits.NumberFields.Galois.PartiallyActiveData 2 1 where
  two_le_c := by norm_num
  one_le_t := le_rfl
  factors := tameLocalFactors f hf C hC1 hC
  e := fun p v => f (p^v)
  u := fun _ _ => 1
  factor := by
    intro p hp v
    simp [LambertDigits.NumberFields.Galois.PartiallyActiveFactors.localFactor,tameLocalFactors]
  zero := by
    intro p hp v hz
    simp [LambertDigits.NumberFields.Galois.PartiallyActiveFactors.localFactor,tameLocalFactors] at hz
  unit := by intro p hp v hz; simp
  ordinary_zero := by intro p hp hS; simp [LambertDigits.Additive.Model.additive.map_one hf.additive]
  ordinary_one_active := by intro p hp; simp [hf.prime p hp]
  ordinary_one_inactive := by intro p hp hS hP; exact (hP hp).elim
  C := (C : ℝ)
  one_le_C := by exact_mod_cast hC1
  exponent_ordinary := by
    intro p hp hS v
    have hv : f (p^v) ≤ C*v := by
      by_cases hzero : v = 0
      · simp [hzero,LambertDigits.Additive.Model.additive.map_one hf.additive]
      · exact hC p v hp (by omega)
    exact_mod_cast hv
  exponent_exceptional := by simp [tameLocalFactors]
  unit_growth := by
    intro p hp v
    norm_num only [Int.cast_one,abs_one]
    have hC1R : (1 : ℝ) ≤ C := by exact_mod_cast hC1
    have hpow : (1 : ℝ) ≤ (1+(v : ℝ))^(C : ℝ) :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) v]) (by positivity)
    nlinarith

/-- Paper: prop:arith-interface (Proposition 3.3), final paragraph.
Every positive source has exactly its original tame exponent. -/
theorem tamePureExponent (f : ℕ → ℕ) (hf : LambertDigits.Additive.Model.Class f)
    (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ C*v)
    {n : ℕ} (hn : n ≠ 0) :
    (tamePureData f hf C hC1 hC).exponent n = f n := by
  simp only [LambertDigits.NumberFields.Galois.PartiallyActiveData.exponent,tamePureData,tameLocalFactors,
    sum_empty,sdiff_empty,zero_add,Nat.support_factorization]
  exact (LambertDigits.Additive.Model.additive.eq_sum_primePowers hf.additive hn).symm

/-- Paper: prop:arith-interface (Proposition 3.3), final paragraph.
All actual tame sources carry the same unit mark. -/
theorem tamePureUnit (f : ℕ → ℕ) (hf : LambertDigits.Additive.Model.Class f)
    (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ C*v) (n : ℕ) :
    (tamePureData f hf C hC1 hC).unitMark n = 1 := by
  simp [LambertDigits.NumberFields.Galois.PartiallyActiveData.unitMark,tamePureData]

end LambertDigits.Pairs.Arithmetic

#print axioms LambertDigits.Pairs.Arithmetic.tamePureExponent
#print axioms LambertDigits.Pairs.Arithmetic.tamePureUnit
