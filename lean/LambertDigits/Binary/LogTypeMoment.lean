import LambertDigits.Binary.TypeMass
import LambertDigits.Binary.TypeWeight

/-!
# The logarithmic moment of the actual rational type weights

The proof uses the quadratic arithmetic type moment and the fixed integer
power bound. It does not require a finite first moment of the weight itself.
-/

noncomputable section

open Finset
open scoped BigOperators Classical

namespace LambertDigits.Binary

theorem one_le_typeHeight (T : LocalType) : 1 ≤ typeHeight T := by
  unfold typeHeight
  omega

theorem typeHeight_cast_le_sq (T : LocalType) :
    (typeHeight T : ℝ) ≤ (typeHeight T : ℝ) ^ 2 := by
  have hh : (1 : ℝ) ≤ typeHeight T := by exact_mod_cast one_le_typeHeight T
  nlinarith

theorem typeDensity_height_summable {a : ℕ} (d : GeneralLocalData a)
    {q : ℕ} (hq : 0 < q) :
    Summable (fun T : LocalType => typeDensity d q T * (typeHeight T : ℝ)) :=
  Summable.of_nonneg_of_le
    (fun T => mul_nonneg (typeDensity_nonneg d q T) (Nat.cast_nonneg _))
    (fun T => mul_le_mul_of_nonneg_left (typeHeight_cast_le_sq T) (typeDensity_nonneg d q T))
    (typeDensity_height_sq_summable d hq)

theorem typeDensity_height_tsum_le {a : ℕ} (d : GeneralLocalData a)
    {q : ℕ} (hq : 0 < q) :
    (∑' T : LocalType, typeDensity d q T * (typeHeight T : ℝ)) ≤
      dStarMomentConstant d.S₀ := by
  apply le_trans _ (typeDensity_height_sq_tsum_le d hq)
  exact (typeDensity_height_summable d hq).tsum_le_tsum
    (fun T => mul_le_mul_of_nonneg_left (typeHeight_cast_le_sq T) (typeDensity_nonneg d q T))
    (typeDensity_height_sq_summable d hq)

theorem exists_log_typeWeight_bound {a : ℕ} (d : GeneralLocalData a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : LocalType, (∀ p ∈ T.1.support, Nat.Prime p) →
      Real.log (2 + |(typeWeight d T : ℝ)|) ≤ C * (typeHeight T : ℝ) := by
  obtain ⟨K, hK, hbound⟩ := exists_typeWeight_power_bound (B := 2) d (by decide)
  let C : ℝ := Real.log 3 + (K : ℝ) * Real.log 2
  have hlog3 : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
  have hlog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  refine ⟨C, add_nonneg hlog3 (mul_nonneg (Nat.cast_nonneg K) hlog2), ?_⟩
  intro T hprime
  have hh : (1 : ℝ) ≤ typeHeight T := by exact_mod_cast one_le_typeHeight T
  have hp : (1 : ℝ) ≤ 2 ^ (K * typeHeight T) := one_le_pow₀ (by norm_num)
  have hw := hbound T hprime
  have hsize : 2 + |(typeWeight d T : ℝ)| ≤ 3 * (2 : ℝ) ^ (K * typeHeight T) := by
    norm_num only [Nat.cast_ofNat] at hw
    linarith
  have hlog := Real.log_le_log (by positivity : 0 < 2 + |(typeWeight d T : ℝ)|) hsize
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ (by norm_num)), Real.log_pow] at hlog
  simp only [Nat.cast_mul] at hlog
  dsimp [C]
  nlinarith

/-- The paper's required logarithmic integrability over the actual natural
type distribution. It remains true when the ordinary weight moment diverges. -/
theorem typeDensity_log_weight_summable {a : ℕ} (d : GeneralLocalData a)
    {q : ℕ} (hq : 0 < q) :
    Summable (fun T : LocalType => typeDensity d q T *
      Real.log (2 + |(typeWeight d T : ℝ)|)) := by
  obtain ⟨C, hC, hbound⟩ := exists_log_typeWeight_bound d
  apply Summable.of_nonneg_of_le
    (f := fun T : LocalType => C * (typeDensity d q T * (typeHeight T : ℝ)))
  · intro T
    exact mul_nonneg (typeDensity_nonneg d q T)
      (Real.log_nonneg (by have := abs_nonneg (typeWeight d T : ℝ); linarith))
  · intro T
    by_cases hT : typeDensity d q T = 0
    · simp only [hT, zero_mul, mul_zero, le_refl]
    · have h := mul_le_mul_of_nonneg_left
        (hbound T (fun p hp => typeDensity_ne_zero_support_prime d hq hT hp))
        (typeDensity_nonneg d q T)
      nlinarith
  · exact (typeDensity_height_summable d hq).mul_left C

#print axioms typeDensity_log_weight_summable

end LambertDigits.Binary
