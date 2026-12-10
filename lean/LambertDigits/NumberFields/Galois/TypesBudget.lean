import LambertDigits.NumberFields.Galois.CompensatedTypes
import LambertDigits.NumberFields.Galois.TruncatedData
import LambertDigits.Binary.TypeWeight
import LambertDigits.Binary.CircleOrbit

/-!
# A common budget for original and capped partially active types

The adapter uses only the existing size, denominator, and circle-orbit
estimates. The new cap has the same growth constants as the original data;
it is not identified with the original truncation that discards excessive valuations.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Galois
open LambertDigits.Binary

/-- A single power bound works for every datum with the same two growth bounds. -/
theorem typeWeight_power_bound_family {a B : ℕ} (D : GeneralLocalData a)
    (hB : 2 ≤ B) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ D' : GeneralLocalData a,
      D'.K ≤ D.K → exceptionalGrowthConstant D' ≤ exceptionalGrowthConstant D →
      ∀ T : LocalType, (∀ p ∈ T.1.support, Nat.Prime p) →
        |(typeWeight D' T : ℝ)| ≤ (B : ℝ) ^ (C * typeHeight T) := by
  have hmax : 1 ≤ max (exceptionalGrowthConstant D) D.K :=
    (one_le_exceptionalGrowthConstant D).trans (le_max_left _ _)
  obtain ⟨L, _, hpow⟩ := exists_nat_pow_near hmax
    (show (1 : ℝ) < B by exact_mod_cast (by omega : 1 < B))
  refine ⟨L + 1, by omega, ?_⟩
  intro D' hK hE T hprime
  have he : exceptionalGrowthConstant D' ≤ (B : ℝ) ^ (L + 1) :=
    hE.trans ((le_max_left _ _).trans hpow.le)
  have hk : D'.K ≤ (B : ℝ) ^ (L + 1) :=
    hK.trans ((le_max_right _ _).trans hpow.le)
  calc
    _ ≤ exceptionalGrowthConstant D' * D'.K ^ T.1.sum (fun _ v => v) :=
      typeWeight_abs_le D' T hprime
    _ ≤ (B : ℝ) ^ (L + 1) * ((B : ℝ) ^ (L + 1)) ^ T.1.sum (fun _ v => v) :=
      mul_le_mul he (pow_le_pow_left₀ (by linarith [D'.two_le_K]) hk _)
        (pow_nonneg (by linarith [D'.two_le_K]) _) (by positivity)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; unfold typeHeight; ring

/-- A difference of two weights with common denominator and size bounds. -/
theorem difference_orbit_control {B b M : ℕ} (hB : 2 ≤ B) {x y : ℝ}
    (hx : ∃ z : ℤ, (B : ℝ) ^ b * x = z)
    (hy : ∃ z : ℤ, (B : ℝ) ^ b * y = z)
    (hxs : |x| ≤ (B : ℝ) ^ M) (hys : |y| ≤ (B : ℝ) ^ M) (h : ℤ) :
    Summable (fun j : ℤ => ‖LambertDigits.Digits.Laws.phaseChar
      ((h : ℝ) * ((B : ℝ) ^ j * (x - y))) - 1‖) ∧
    (∑' j : ℤ, ‖LambertDigits.Digits.Laws.phaseChar
      ((h : ℝ) * ((B : ℝ) ^ j * (x - y))) - 1‖) ≤
        (2 * Real.pi * |(h : ℝ)|) * ((b : ℝ) + M + 2) := by
  obtain ⟨zx, hzx⟩ := hx
  obtain ⟨zy, hzy⟩ := hy
  have hd : ∃ z : ℤ, (B : ℝ) ^ b * (x - y) = z := by
    refine ⟨zx - zy, ?_⟩
    rw [mul_sub, hzx, hzy, Int.cast_sub]
  have hs : |x - y| ≤ (B : ℝ) ^ (M + 1) := by
    calc
      _ ≤ |x| + |y| := abs_sub _ _
      _ ≤ 2 * (B : ℝ) ^ M := by linarith
      _ ≤ (B : ℝ) * (B : ℝ) ^ M :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  exact ⟨(phaseChar_orbit_summable hB hd hs h).norm,
    by simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
      using phaseChar_orbit_norm_tsum_le hB hd hs h⟩

/-- The same orbit constant works for a whole family with fixed growth bounds. -/
theorem exists_type_family_orbit_budget {c t : ℕ} (D₀ : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (r : ℕ) (hr : 1 ≤ r) (h : ℤ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ D₁ : GeneralLocalData (c ^ t),
      D₁.K ≤ D₀.K → exceptionalGrowthConstant D₁ ≤ exceptionalGrowthConstant D₀ →
      ∀ (ρ : Fin r) (T : LocalType), (∀ p ∈ T.1.support, Nat.Prime p) →
      let w : ℝ := (c : ℝ) ^ ρ.val *
        ((typeWeight D₀ T : ℝ) - (typeWeight D₁ T : ℝ))
      Summable (fun j : ℤ => ‖LambertDigits.Digits.Laws.phaseChar
        ((h : ℝ) * (((c ^ r : ℕ) : ℝ) ^ j * w)) - 1‖) ∧
      (∑' j : ℤ, ‖LambertDigits.Digits.Laws.phaseChar
        ((h : ℝ) * (((c ^ r : ℕ) : ℝ) ^ j * w)) - 1‖) ≤ K * typeHeight T := by
  have hB : 2 ≤ c ^ r := hc.trans (Nat.le_self_pow (by omega) c)
  obtain ⟨C, hC, hbound⟩ := typeWeight_power_bound_family D₀ hB
  refine ⟨(2 * Real.pi * |(h : ℝ)|) * ((t : ℝ) + C + 3), by positivity, ?_⟩
  intro D₁ hK₁ hE₁ ρ T hp
  let x : ℝ := (c : ℝ) ^ ρ.val * (typeWeight D₀ T : ℝ)
  let y : ℝ := (c : ℝ) ^ ρ.val *
    (typeWeight D₁ T : ℝ)
  have hcontrol (D : GeneralLocalData (c ^ t))
      (hK : D.K ≤ D₀.K)
      (hE : exceptionalGrowthConstant D ≤ exceptionalGrowthConstant D₀) :
      (∃ z : ℤ, ((c ^ r : ℕ) : ℝ) ^ (t * typeHeight T) *
        ((c : ℝ) ^ ρ.val * (typeWeight D T : ℝ)) = z) ∧
      |(c : ℝ) ^ ρ.val * (typeWeight D T : ℝ)| ≤
        ((c ^ r : ℕ) : ℝ) ^ (C * typeHeight T + 1) := by
    obtain ⟨z, hz⟩ := typeWeight_base_denominator D hr T
    constructor
    · refine ⟨(c : ℤ) ^ ρ.val * z, ?_⟩
      calc
        _ = (c : ℝ) ^ ρ.val *
            (((c ^ r : ℕ) : ℝ) ^ (t * typeHeight T) * (typeWeight D T : ℝ)) := by ring
        _ = _ := by rw [hz]; push_cast; rfl
    · rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg c) _)]
      have hc : (1 : ℝ) ≤ c := by exact_mod_cast (by have := hc; omega : 1 ≤ c)
      have hρ : (c : ℝ) ^ ρ.val ≤ ((c ^ r : ℕ) : ℝ) := by
        rw [Nat.cast_pow]
        exact pow_le_pow_right₀ hc ρ.isLt.le
      calc
        _ ≤ ((c ^ r : ℕ) : ℝ) * ((c ^ r : ℕ) : ℝ) ^ (C * typeHeight T) :=
          mul_le_mul hρ (hbound D hK hE T hp) (abs_nonneg _) (by positivity)
        _ = _ := by rw [pow_succ]; ring
  obtain ⟨hx, hxs⟩ := hcontrol D₀ le_rfl le_rfl
  obtain ⟨hy, hys⟩ := hcontrol D₁ hK₁ hE₁
  have horbit := difference_orbit_control hB hx hy hxs hys h
  have hw : (c : ℝ) ^ ρ.val *
      ((typeWeight D₀ T : ℝ) -
        (typeWeight D₁ T : ℝ)) = x - y := by
    dsimp [x, y]; ring
  dsimp only
  rw [hw]
  refine ⟨horbit.1, horbit.2.trans ?_⟩
  have hD : (1 : ℝ) ≤ typeHeight T := by
    change (1 : ℝ) ≤ ((1 + T.1.sum (fun _ v => v) : ℕ) : ℝ)
    exact_mod_cast Nat.le_add_right 1 (T.1.sum (fun _ v => v))
  have hmul : 0 ≤ 2 * Real.pi * |(h : ℝ)| := by positivity
  calc
    _ ≤ (2 * Real.pi * |(h : ℝ)|) *
        (((t : ℝ) + C + 3) * typeHeight T) := by
      apply mul_le_mul_of_nonneg_left _ hmul
      push_cast
      nlinarith
    _ = _ := by ring

namespace PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

def activeTypeWeight (q n : ℕ) : ℝ :=
  (typeWeight d.factors.compensated (sourceType d.factors.compensated q n) : ℝ)

def activeTypeSubcell (r n : ℕ) : ℕ := t * d.activeOmega n % r

def activeTypeHeight (r n : ℕ) : ℤ :=
  (n : ℤ) - ((t * d.activeOmega n / r : ℕ) : ℤ)

/-- The uniform bound depends on the data and base, not on either cutoff. -/
theorem exists_active_type_orbit_budget (r : ℕ) (hr : 1 ≤ r) (h : ℤ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k)
      (ρ : Fin r) (T : LocalType), (∀ p ∈ T.1.support, Nat.Prime p) →
      let w : ℝ := (c : ℝ) ^ ρ.val *
        ((typeWeight d.factors.compensated T : ℝ) -
          (typeWeight (d.cut sites k hk).factors.compensated T : ℝ))
      Summable (fun j : ℤ => ‖LambertDigits.Digits.Laws.phaseChar
        ((h : ℝ) * (((c ^ r : ℕ) : ℝ) ^ j * w)) - 1‖) ∧
      (∑' j : ℤ, ‖LambertDigits.Digits.Laws.phaseChar
        ((h : ℝ) * (((c ^ r : ℕ) : ℝ) ^ j * w)) - 1‖) ≤ K * typeHeight T := by
  obtain ⟨K, hK, hbound⟩ := exists_type_family_orbit_budget
    d.factors.compensated d.two_le_c r hr h
  exact ⟨K, hK, fun sites k hk ρ T hp =>
    hbound (d.cut sites k hk).factors.compensated le_rfl le_rfl ρ T hp⟩

#print axioms exists_active_type_orbit_budget
end PartiallyActiveData
end LambertDigits.NumberFields.Galois
