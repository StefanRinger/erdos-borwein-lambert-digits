import LambertDigits.Additive.NonlinearFieldNormalization
import LambertDigits.Additive.PowerOmegaTails
import LambertDigits.Additive.Model.TameOutsideSources

/-! # Exponential tails for the literal nonlinear exterior sources -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Nonlinear
open LambertDigits.Additive.Model.TameModel

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), crossing
the actual nonlinear margin forces the original omega count above 12 lambda. -/
theorem exteriorOmegaLarge {alpha Y : ℝ} (ha : 0 < alpha) (hl : 0 ≤ scale Y)
    {q : ℕ} (hq : margin alpha Y < powerOmegaShift alpha q) :
    12*scale Y < (omega q : ℝ) := by
  by_contra hn
  have hm := Real.rpow_le_rpow (Nat.cast_nonneg (omega q)) (le_of_not_gt hn) ha.le
  have hfloor : (powerOmegaShift alpha q : ℝ) ≤ (omega q : ℝ)^alpha :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hceil : (12*scale Y)^alpha ≤ (margin alpha Y : ℝ) := Nat.le_ceil _
  have hqR : (margin alpha Y : ℝ) < (powerOmegaShift alpha q : ℝ) := by
    exact_mod_cast hq
  linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
exterior source set has an exponential tail for every real nonlinear exponent. -/
theorem exteriorPrefixLe {alpha Y : ℝ} (ha : 0 < alpha) (hl : 0 ≤ scale Y)
    (U : ℕ) {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    ((outsideSources (powerOmegaShift alpha) U (margin alpha Y)).card : ℝ) ≤
      z^(-(12*scale Y))*(U : ℝ)*
        Real.exp ((z-1)*∑p∈U.primesLE,(p : ℝ)⁻¹+momentError z) := by
  have hpoint (q : ℕ) (hq : q ∈ outsideSources (powerOmegaShift alpha) U (margin alpha Y)) :
      (1 : ℝ) ≤ z^(-(12*scale Y))*z^OmegaIn Set.univ q := by
    have hω := exteriorOmegaLarge ha hl (mem_filter.mp hq).2
    have hΩ : (omega q : ℝ) ≤ OmegaIn Set.univ q := by
      exact_mod_cast omega_le_OmegaIn_univ q
    have hlarge : 12*scale Y < (OmegaIn Set.univ q : ℝ) := hω.trans_le hΩ
    have h := omega_deletion_le (b := 1) (B := 12*scale Y)
      (k := OmegaIn Set.univ q) (by norm_num) hz1
    simpa only [if_pos hlarge,mul_one] using h
  have hm := moment_prefix_nat_le Set.univ hz1.le hz2 U
  simp only [Set.mem_univ,filter_true] at hm
  calc
    _ = ∑ _q ∈ outsideSources (powerOmegaShift alpha) U (margin alpha Y), (1 : ℝ) := by simp
    _ ≤ ∑ q ∈ outsideSources (powerOmegaShift alpha) U (margin alpha Y),
        z^(-(12*scale Y))*z^OmegaIn Set.univ q := sum_le_sum hpoint
    _ ≤ ∑ q ∈ Icc 1 U, z^(-(12*scale Y))*z^OmegaIn Set.univ q :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = z^(-(12*scale Y))*∑q∈Icc 1 U,z^OmegaIn Set.univ q := by rw [mul_sum]
    _ ≤ z^(-(12*scale Y))*((U : ℝ)*
        Real.exp ((z-1)*∑p∈U.primesLE,(p : ℝ)⁻¹+momentError z)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

end LambertDigits.Additive.Nonlinear
