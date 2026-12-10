import LambertDigits.Primes.Shifted.ShiftedOmega
import LambertDigits.Primes.Shifted.RealScales

/-! # The uniform shifted-prime estimate on real scales

`lem:shifted-omega`: taking the natural floor preserves the
counting set. The logarithmic power costs a factor at most four,
uniformly over every permitted weight and prime-factor threshold.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace LambertDigits.Primes.Shifted
set_option backward.isDefEq.respectTransparency false

/-- The literal count for real upper cutoffs. -/
def realShiftedOmegaCount (s : ℤ) (X k : ℝ) : ℕ :=
  shiftedOmegaCount s ⌊X⌋₊ k

/-- The real-scale statement retains constants uniform in w and k. -/
def HasRealShiftedOmegaBound (s : ℤ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀≤X →
    ∀ w : ℝ, 0<w → w≤1 → ∀ k : ℝ, 0≤k →
      (realShiftedOmegaCount s X k : ℝ) ≤
        C*w^(-k)*X*(Real.log X)^(w-2)*(Real.log (Real.log X))^(4 : ℕ)

/-- Above three, the negative logarithmic power loses at most four
under flooring, uniformly for all weights in (0,1]. -/
theorem shifted_omega_log_floor_bound {X w : ℝ} (hX : 3≤X)
    (hw : 0<w) (hw1 : w≤1) :
    (Real.log (⌊X⌋₊ : ℝ))^(w-2) ≤ 4*(Real.log X)^(w-2) := by
  obtain ⟨hN,hlog⟩ := log_floor_lower hX
  have hlX : 0<Real.log X := Real.log_pos (by linarith)
  have hp2 : (2 : ℝ)^(2-w) ≤ 4 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ)≤2)
      (show 2-w≤(2 : ℝ) by linarith)
    norm_num at hh ⊢
    exact hh
  calc
    _ ≤ (Real.log X/2)^(w-2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlog (by linarith)
    _ = (2 : ℝ)^(2-w)*(Real.log X)^(w-2) := by
      rw [Real.div_rpow hlX.le (by norm_num),div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ)≤2)]
      rw [show -(w-2)=2-w by ring,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right hp2 (Real.rpow_nonneg hlX.le _)

/-- The actual natural-scale theorem implies the printed real-scale
theorem with only the uniform multiplier four. -/
theorem HasShiftedOmegaBound.to_real {s : ℤ} (hs : HasShiftedOmegaBound s) :
    HasRealShiftedOmegaBound s := by
  obtain ⟨C,hC,X₀,hbound⟩ := hs
  refine ⟨4*C,by positivity,((max X₀ 3 : ℕ) : ℝ),?_⟩
  intro X hXlarge w hw hw1 k hk
  have hNlarge : max X₀ 3≤⌊X⌋₊ := Nat.le_floor hXlarge
  have hN : 3≤⌊X⌋₊ := (le_max_right _ _).trans hNlarge
  have hX : 3≤X := by
    have hh : (3 : ℝ)≤(max X₀ 3 : ℕ) := by exact_mod_cast le_max_right X₀ 3
    linarith
  have hX0 : 0≤X := by linarith
  have hnX := Nat.floor_le hX0
  have hlnN : 1≤Real.log (⌊X⌋₊ : ℝ) := by
    have hh : Real.log (3 : ℝ)≤Real.log (⌊X⌋₊ : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    linarith [LambertDigits.Rates.erdos_log_three_lower]
  have hlnN0 : 0<Real.log (⌊X⌋₊ : ℝ) := by linarith
  have hllN0 : 0≤Real.log (Real.log (⌊X⌋₊ : ℝ)) := Real.log_nonneg hlnN
  have hlog := Real.log_le_log (by exact_mod_cast (show 0<⌊X⌋₊ by omega)) hnX
  have hloglog := Real.log_le_log hlnN0 hlog
  have hp4 := pow_le_pow_left₀ hllN0 hloglog 4
  have hpow := shifted_omega_log_floor_bound hX hw hw1
  have hCw : 0≤C*w^(-k) := mul_nonneg hC.le (Real.rpow_nonneg hw.le _)
  have hpN : 0≤(Real.log (⌊X⌋₊ : ℝ))^(w-2) := Real.rpow_nonneg hlnN0.le _
  have hpX : 0≤(Real.log X)^(w-2) := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  calc
    (realShiftedOmegaCount s X k : ℝ) ≤
        C*w^(-k)*(⌊X⌋₊ : ℝ)*(Real.log (⌊X⌋₊ : ℝ))^(w-2)*
          (Real.log (Real.log (⌊X⌋₊ : ℝ)))^4 :=
      hbound ⌊X⌋₊ ((le_max_left _ _).trans hNlarge) w hw hw1 k hk
    _ ≤ C*w^(-k)*X*(Real.log (⌊X⌋₊ : ℝ))^(w-2)*
          (Real.log (Real.log (⌊X⌋₊ : ℝ)))^4 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnX hCw) hpN)
        (pow_nonneg hllN0 _)
    _ ≤ C*w^(-k)*X*(4*(Real.log X)^(w-2))*
          (Real.log (Real.log (⌊X⌋₊ : ℝ)))^4 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (mul_nonneg hCw hX0)) (pow_nonneg hllN0 _)
    _ ≤ C*w^(-k)*X*(4*(Real.log X)^(w-2))*(Real.log (Real.log X))^4 :=
      mul_le_mul_of_nonneg_left hp4 (by positivity)
    _ = _ := by ring

/-- The full shifted-prime factor estimate on literal real cutoffs. -/
theorem shifted_primes_omega_bound_real (s : ℤ) (hs : s≠0) :
    HasRealShiftedOmegaBound s := (shifted_primes_omega_bound s hs).to_real

end LambertDigits.Primes.Shifted
#print axioms LambertDigits.Primes.Shifted.shifted_omega_log_floor_bound
#print axioms LambertDigits.Primes.Shifted.HasShiftedOmegaBound.to_real
#print axioms LambertDigits.Primes.Shifted.shifted_primes_omega_bound_real
