import LambertDigits.Binary.TruncatedData
import LambertDigits.Binary.CircleOrbit
import LambertDigits.Binary.TypeMass
import LambertDigits.Binary.LogTypeMoment

/-!
# Uniform circle-orbit budget for the actual truncation error

Both weights have one common denominator exponent, linear in the original
type height. The growth constant is independent of both cutoffs. This is
the uniform estimate needed before averaging over the arithmetic bad set.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Binary

private theorem power_bound_of_constants {a B C : ℕ} (d : GeneralLocalData a)
    (hC : exceptionalGrowthConstant d ≤ (B : ℝ) ^ C)
    (hK : d.K ≤ (B : ℝ) ^ C) (T : LocalType)
    (hp : ∀ p ∈ T.1.support, Nat.Prime p) :
    |(typeWeight d T : ℝ)| ≤ (B : ℝ) ^ (C * typeHeight T) := by
  calc
    _ ≤ exceptionalGrowthConstant d * d.K ^ T.1.sum (fun _ v => v) :=
      typeWeight_abs_le d T hp
    _ ≤ (B : ℝ) ^ C * ((B : ℝ) ^ C) ^ T.1.sum (fun _ v => v) :=
      mul_le_mul hC (pow_le_pow_left₀ (by have := d.two_le_K; linarith) hK _)
        (pow_nonneg (by have := d.two_le_K; linarith) _) (pow_nonneg (Nat.cast_nonneg B) _)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; unfold typeHeight; ring

/-- One size exponent works for the original and every truncated type weight. -/
theorem exists_uniform_cut_power_bound {a B : ℕ} (d : GeneralLocalData a)
    (hB : 2 ≤ B) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ T : LocalType, (∀ p ∈ T.1.support, Nat.Prime p) →
      |(typeWeight d T : ℝ)| ≤ (B : ℝ) ^ (C * typeHeight T) ∧
      ∀ (sites : Finset ℕ) (k : ℕ),
        |(typeWeight (d.cut sites k) T : ℝ)| ≤ (B : ℝ) ^ (C * typeHeight T) := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have hmax : 1 ≤ max (exceptionalGrowthConstant d) (max d.K (a : ℝ)) :=
    (one_le_exceptionalGrowthConstant d).trans (le_max_left _ _)
  obtain ⟨L, _, hhigh⟩ := exists_nat_pow_near hmax hB1
  have hC : exceptionalGrowthConstant d ≤ (B : ℝ) ^ (L + 1) :=
    (le_max_left _ _).trans hhigh.le
  have hK : max d.K (a : ℝ) ≤ (B : ℝ) ^ (L + 1) :=
    (le_max_right _ _).trans hhigh.le
  refine ⟨L + 1, by omega, fun T hp => ⟨?_, ?_⟩⟩
  · exact power_bound_of_constants d hC ((le_max_left _ _).trans hK) T hp
  · intro sites k
    exact power_bound_of_constants (d.cut sites k) hC hK T hp

/-- Error weight in the proxy subcell, as in the arithmetic truncation paragraph. -/
def cutDifference {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k : ℕ) (ρ : Fin r) (T : LocalType) : ℝ :=
  (c : ℝ) ^ ρ.val * ((typeWeight d T : ℝ) - (typeWeight (d.cut sites k) T : ℝ))

theorem cutDifference_denominator {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hr : 1 ≤ r) (sites : Finset ℕ) (k : ℕ) (ρ : Fin r) (T : LocalType) :
    ∃ z : ℤ, ((c ^ r : ℕ) : ℝ) ^ (t * typeHeight T) *
      cutDifference d sites k ρ T = z := by
  obtain ⟨z, hz⟩ := typeWeight_base_denominator d hr T
  obtain ⟨z', hz'⟩ := typeWeight_base_denominator (d.cut sites k) hr T
  refine ⟨(c : ℤ) ^ ρ.val * (z - z'), ?_⟩
  unfold cutDifference
  calc
    _ = (c : ℝ) ^ ρ.val *
        ((((c ^ r : ℕ) : ℝ) ^ (t * typeHeight T) * (typeWeight d T : ℝ)) -
          (((c ^ r : ℕ) : ℝ) ^ (t * typeHeight T) * (typeWeight (d.cut sites k) T : ℝ))) := by ring
    _ = _ := by rw [hz, hz']; push_cast; rfl

/-- Uniform version of (res-circle-orbit-sum) for the difference, with both
cutoffs outside the existential constant. -/
theorem exists_uniform_cut_orbit_budget {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (hr : 1 ≤ r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (sites : Finset ℕ) (k : ℕ) (ρ : Fin r) (T : LocalType),
      (∀ p ∈ T.1.support, Nat.Prime p) →
      Summable (circleOrbitNorm (c ^ r) (cutDifference d sites k ρ T)) ∧
      (∑' j : ℤ, circleOrbitNorm (c ^ r) (cutDifference d sites k ρ T) j) ≤
        K * typeHeight T := by
  have hB : 2 ≤ c ^ r := hc.trans (Nat.le_self_pow (by omega) c)
  have hBr : (1 : ℝ) ≤ (c ^ r : ℕ) := by exact_mod_cast (by omega : 1 ≤ c ^ r)
  have hcr : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
  obtain ⟨C, hC, hbound⟩ := exists_uniform_cut_power_bound d hB
  refine ⟨(t : ℝ) + C + 3, by positivity, ?_⟩
  intro sites k ρ T hprime
  have hden := cutDifference_denominator d hr sites k ρ T
  have hsize : |cutDifference d sites k ρ T| ≤
      ((c ^ r : ℕ) : ℝ) ^ (C * typeHeight T + 2) := by
    obtain ⟨hw, hcut⟩ := hbound T hprime
    have hρ : (c : ℝ) ^ ρ.val ≤ ((c ^ r : ℕ) : ℝ) := by
      rw [Nat.cast_pow]
      exact pow_le_pow_right₀ hcr ρ.isLt.le
    have htwo : (2 : ℝ) ≤ ((c ^ r : ℕ) : ℝ) := by exact_mod_cast hB
    rw [cutDifference, abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg c) _)]
    calc
      _ ≤ ((c ^ r : ℕ) : ℝ) *
          (|(typeWeight d T : ℝ)| + |(typeWeight (d.cut sites k) T : ℝ)|) :=
        mul_le_mul hρ (abs_sub _ _) (abs_nonneg _) (by positivity)
      _ ≤ ((c ^ r : ℕ) : ℝ) * (2 * ((c ^ r : ℕ) : ℝ) ^ (C * typeHeight T)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [hcut sites k]
      _ ≤ ((c ^ r : ℕ) : ℝ) *
          (((c ^ r : ℕ) : ℝ) * ((c ^ r : ℕ) : ℝ) ^ (C * typeHeight T)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right htwo (pow_nonneg (Nat.cast_nonneg _) _))
          (Nat.cast_nonneg _)
      _ = _ := by rw [pow_add]; ring
  refine ⟨circleOrbitNorm_summable hB hden hsize, ?_⟩
  have hh := circleOrbitNorm_tsum_le hB hden hsize
  have hT : (1 : ℝ) ≤ typeHeight T := by exact_mod_cast one_le_typeHeight T
  push_cast at hh
  nlinarith

#print axioms exists_uniform_cut_power_bound
#print axioms cutDifference_denominator
#print axioms exists_uniform_cut_orbit_budget

end LambertDigits.Binary
