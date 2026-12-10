import LambertDigits.Binary.CircleOrbit
import LambertDigits.Binary.TypeWeight
import LambertDigits.Binary.TypeMass
import LambertDigits.Binary.LogTypeMoment

/-!
# Absolute circle and Fourier budgets for the actual proxy model

The rates here are the literal phase-dependent rates of the manuscript.
Zero-density types contribute nothing. The only moment used is the proved
quadratic logarithmic type moment, never an absolute first moment of W.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology NNReal

namespace LambertDigits.Binary

def typeJumpOrbit {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (ρ : Fin r) (T : LocalType) (j : ℤ) : ℝ :=
  circleOrbitNorm (c ^ r) ((c : ℝ) ^ ρ.val * (typeWeight d T : ℝ)) (-j)

theorem exists_typeJumpOrbit_bound {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (hr : 1 ≤ r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ρ : Fin r, ∀ T : LocalType,
      (∀ p ∈ T.1.support, Nat.Prime p) →
      Summable (typeJumpOrbit d ρ T) ∧
        (∑' j : ℤ, typeJumpOrbit d ρ T j) ≤ K * typeHeight T := by
  have hB : 2 ≤ c ^ r := hc.trans (Nat.le_self_pow (by omega) c)
  have hcr : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
  have hBr : (1 : ℝ) ≤ (c ^ r : ℕ) := by exact_mod_cast (by omega : 1 ≤ c ^ r)
  obtain ⟨C, hC, hcontrol⟩ := exists_typeWeight_power_control d hc hr
  refine ⟨2 * C + 2, by positivity, ?_⟩
  intro ρ T hprime
  obtain ⟨b, z, hb, hz, hw⟩ := hcontrol T hprime
  have hden : ∃ k : ℤ, ((c ^ r : ℕ) : ℝ) ^ b *
      ((c : ℝ) ^ ρ.val * (typeWeight d T : ℝ)) = k := by
    refine ⟨(c : ℤ) ^ ρ.val * z, ?_⟩
    calc
      _ = (c : ℝ) ^ ρ.val *
          (((c ^ r : ℕ) : ℝ) ^ b * (typeWeight d T : ℝ)) := by ring
      _ = _ := by rw [hz]; push_cast; rfl
  have hsize : |(c : ℝ) ^ ρ.val * (typeWeight d T : ℝ)| ≤
      ((c ^ r : ℕ) : ℝ) ^ (C * typeHeight T + 1) := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ c) _)]
    calc
      _ ≤ ((c ^ r : ℕ) : ℝ) *
          ((c ^ r : ℕ) : ℝ) ^ (C * typeHeight T) := by
        apply mul_le_mul _ hw (abs_nonneg _) (by positivity)
        rw [Nat.cast_pow]
        exact pow_le_pow_right₀ hcr ρ.isLt.le
      _ = _ := by rw [pow_succ]; ring
  have hs := circleOrbitNorm_summable hB hden hsize
  have hsneg : Summable (typeJumpOrbit d ρ T) :=
    hs.comp_injective (Equiv.neg ℤ).injective
  refine ⟨hsneg, ?_⟩
  have heq : (∑' j : ℤ, typeJumpOrbit d ρ T j) =
      ∑' j : ℤ, circleOrbitNorm (c ^ r)
        ((c : ℝ) ^ ρ.val * (typeWeight d T : ℝ)) j :=
    (Equiv.neg ℤ).tsum_eq _
  rw [heq]
  have hh := circleOrbitNorm_tsum_le hB hden hsize
  have hb' : (b : ℝ) ≤ (C : ℝ) * typeHeight T := by exact_mod_cast hb
  have hT : (1 : ℝ) ≤ typeHeight T := by exact_mod_cast one_le_typeHeight T
  push_cast at hh
  nlinarith

theorem proxyRate_le_density {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (ψ : ℕ) (i : ProxyIndex r) :
    (proxyRate d ψ i : ℝ) ≤ (t : ℝ) / r * typeDensity d (phasePeriod r t) i.2.2 := by
  have hnonneg : 0 ≤ (t : ℝ) / r * typeDensity d (phasePeriod r t) i.2.2 :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (typeDensity_nonneg d _ _)
  unfold proxyRate
  split_ifs
  · rw [Real.coe_toNNReal _ hnonneg]
  · exact hnonneg

/-- The deterministic summability budget needed for the actual Poisson
family, at every phase. -/
theorem proxy_circle_budget_summable {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) (ψ : ℕ) :
    Summable (fun i : ProxyIndex r =>
      (proxyRate d ψ i : ℝ) * ‖(proxyJump d i : UnitAddCircle)‖) := by
  let q := phasePeriod r t
  have hq : 0 < q := Nat.div_pos (Nat.gcd_le_right r (by omega))
    (Nat.gcd_pos_of_pos_right r (by omega))
  obtain ⟨K, hK, hbound⟩ := exists_typeJumpOrbit_bound d hc hr
  have hslice (ρ : Fin r) (T : LocalType) :
      Summable (fun j : ℤ => typeDensity d q T * typeJumpOrbit d ρ T j) ∧
        (∑' j : ℤ, typeDensity d q T * typeJumpOrbit d ρ T j) ≤
          K * (typeDensity d q T * typeHeight T) := by
    by_cases hzero : typeDensity d q T = 0
    · simp [hzero]
    · have hp : ∀ p ∈ T.1.support, Nat.Prime p :=
        fun p hp => typeDensity_ne_zero_support_prime d hq hzero hp
      obtain ⟨hs, hsum⟩ := hbound ρ T hp
      refine ⟨hs.mul_left _, ?_⟩
      rw [tsum_mul_left]
      have hh := mul_le_mul_of_nonneg_left hsum (typeDensity_nonneg d q T)
      nlinarith
  have hρ (ρ : Fin r) : Summable (fun x : LocalType × ℤ =>
      typeDensity d q x.1 * typeJumpOrbit d ρ x.1 x.2) := by
    apply (summable_prod_of_nonneg
      (f := fun x : LocalType × ℤ => typeDensity d q x.1 * typeJumpOrbit d ρ x.1 x.2)
      (fun x =>
      mul_nonneg (typeDensity_nonneg d q x.1) (norm_nonneg _))).2
    refine ⟨fun T => (hslice ρ T).1, ?_⟩
    exact Summable.of_nonneg_of_le
      (fun T => tsum_nonneg (fun j => mul_nonneg (typeDensity_nonneg d q T) (norm_nonneg _)))
      (fun T => (hslice ρ T).2) ((typeDensity_height_summable d hq).mul_left K)
  have hall : Summable (fun x : Fin r × (LocalType × ℤ) =>
      typeDensity d q x.2.1 * typeJumpOrbit d x.1 x.2.1 x.2.2) := by
    apply (summable_prod_of_nonneg
      (f := fun x : Fin r × (LocalType × ℤ) =>
        typeDensity d q x.2.1 * typeJumpOrbit d x.1 x.2.1 x.2.2)
      (fun x =>
      mul_nonneg (typeDensity_nonneg d q x.2.1) (norm_nonneg _))).2
    exact ⟨hρ, (hasSum_fintype _).summable⟩
  have hinj : Function.Injective (fun i : ProxyIndex r => (i.2.1, (i.2.2, i.1))) := by
    intro i j hij
    apply Prod.ext
    · exact congrArg (fun z => z.2.2) hij
    · apply Prod.ext
      · exact congrArg (fun z : Fin r × (LocalType × ℤ) => z.1) hij
      · exact congrArg (fun z => z.2.1) hij
  have hraw : Summable (fun i : ProxyIndex r =>
      typeDensity d q i.2.2 * ‖(proxyJump d i : UnitAddCircle)‖) := by
    simpa only [Function.comp_def, typeJumpOrbit, circleOrbitNorm, proxyJump, mul_comm]
      using hall.comp_injective hinj
  apply Summable.of_nonneg_of_le
    (fun i => mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))
    (fun i => ?_) (hraw.mul_left ((t : ℝ) / r))
  have hh := mul_le_mul_of_nonneg_right (proxyRate_le_density d ψ i)
    (norm_nonneg (proxyJump d i : UnitAddCircle))
  simpa only [mul_assoc] using hh

/-- Absolute convergence of the exponent in equation (res-general-fourier)
for the literal phase-dependent model, without a correlation hypothesis. -/
theorem proxy_fourier_summable {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) (ψ : ℕ) (h : ℤ) :
    Summable (proxyFourierTerm (r := r) d ψ h) := by
  apply ((proxy_circle_budget_summable d hc hr ht ψ).mul_left
    (2 * Real.pi * |(h : ℝ)|)).of_norm_bounded
  intro i
  unfold proxyFourierTerm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
  have hh := mul_le_mul_of_nonneg_left
    (norm_phaseChar_int_mul_sub_one_le_circle h (proxyJump d i))
    (NNReal.coe_nonneg (proxyRate d ψ i))
  nlinarith

#print axioms proxy_circle_budget_summable
#print axioms proxy_fourier_summable

end LambertDigits.Binary
