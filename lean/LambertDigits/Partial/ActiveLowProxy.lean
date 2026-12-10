

import LambertDigits.Partial.ActiveLowClasses

/-!
# The integer-valued partially active proxy kernel

The proxy height `n-t*ω_P₀(n)` is used to connect to the existing
finite encoding. Higher local factors belong to the finite mark.
This prototype therefore represents only the simple active-prime
contributions; its exponents are everywhere divisible by t.
Fourier orthogonality consequently applies exactly.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.Binary
open LambertDigits.Binary.FiniteAutocorrelation
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Galois.PartiallyActiveData

variable {c t : ℕ} (d : PartiallyActiveData c t)

def activeOmegaFactors : PartiallyActiveFactors (c ^ t) where
  two_le_a := d.factors.two_le_a
  S₀ := ∅
  S₀_prime := by simp
  P₀ := d.factors.P₀
  P₀_prime := d.factors.P₀_prime
  P₀_disjoint := by simp
  G := fun p v => if p ∈ d.factors.P₀ ∧ v ≠ 0 then (c ^ t : ℕ) else 1
  H := fun _ _ => 1
  G_zero := by intro p hp hnot; simp
  G_one_active := by intro p hp; simp [hp]
  G_one_inactive := by intro p hp hnot hinactive; simp [hinactive]
  H_zero := by simp
  K := (c ^ t : ℕ)
  two_le_K := by exact_mod_cast d.factors.two_le_a
  C := fun _ => 1
  one_le_C := by simp
  G_growth := by
    intro p hp hnot v
    have haN := d.factors.two_le_a
    have ha : (1 : ℝ) ≤ (c ^ t : ℕ) := by exact_mod_cast (by omega : 1 ≤ c ^ t)
    by_cases h : p ∈ d.factors.P₀ ∧ v ≠ 0
    · simp only [if_pos h, Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg (c ^ t) : (0 : ℝ) ≤ ((c ^ t : ℕ) : ℝ))]
      simpa only [pow_one, one_mul] using pow_le_pow_right₀ ha (show 1 ≤ v by omega)
    · simp only [if_neg h, Int.cast_one, abs_one]
      simpa only [one_mul] using (one_le_pow₀ ha : (1 : ℝ) ≤ ((c ^ t : ℕ) : ℝ) ^ v)
  H_growth := by simp
  κ₀ := d.factors.κ₀
  κ₀_pos := d.factors.κ₀_pos
  active_mertens := d.factors.active_mertens

def activeOmegaData : PartiallyActiveData c t where
  two_le_c := d.two_le_c
  one_le_t := d.one_le_t
  factors := d.activeOmegaFactors
  e := fun p v => if p ∈ d.factors.P₀ ∧ v ≠ 0 then t else 0
  u := fun _ _ => 1
  factor := by
    intro p hp v
    simp only [activeOmegaFactors, PartiallyActiveFactors.localFactor, notMem_empty,
      if_false, mul_one]
    split_ifs <;> simp
  zero := by
    intro p hp v hzero
    have hc : c ≠ 0 := by have hh := d.two_le_c; omega
    have ha : (c ^ t : ℤ) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hc)
    simp only [activeOmegaFactors, PartiallyActiveFactors.localFactor, notMem_empty,
      if_false] at hzero
    split_ifs at hzero
    · exact False.elim (ha (by exact_mod_cast hzero))
    · norm_num at hzero
  unit := by intro p hp v hne; simp
  ordinary_zero := by intro p hp hnot; simp
  ordinary_one_active := by
    intro p hp
    change p ∈ d.factors.P₀ at hp
    simp [hp]
  ordinary_one_inactive := by
    intro p hp hnot hinactive
    change p ∉ d.factors.P₀ at hinactive
    simp [hinactive]
  C := t
  one_le_C := by exact_mod_cast d.one_le_t
  exponent_ordinary := by
    intro p hp hnot v
    by_cases h : p ∈ d.factors.P₀ ∧ v ≠ 0
    · simp only [if_pos h]
      exact le_mul_of_one_le_right (Nat.cast_nonneg t)
        (by exact_mod_cast (show 1 ≤ v by omega))
    · simp only [if_neg h, Nat.cast_zero]
      positivity
  exponent_exceptional := by simp [activeOmegaFactors]
  unit_growth := by
    intro p hp v
    have ht : (1 : ℝ) ≤ t := by exact_mod_cast d.one_le_t
    simp only [Int.cast_one, abs_one, Real.rpow_natCast]
    exact one_le_mul_of_one_le_of_one_le ht (one_le_pow₀
      (le_add_of_nonneg_right (Nat.cast_nonneg v) : (1 : ℝ) ≤ 1 + v))

@[simp] theorem active_omega_data_activity :
    d.activeOmegaData.factors.P₀ = d.factors.P₀ := rfl

@[simp] theorem active_omega_data_density :
    d.activeOmegaData.factors.κ₀ = d.factors.κ₀ := rfl

theorem active_omega_data_exponent (n : ℕ) :
    d.activeOmegaData.exponent n = t * d.activeOmega n := by
  unfold PartiallyActiveData.exponent activeOmegaData activeOmegaFactors
  simp only [sum_empty, zero_add, sdiff_empty]
  have hval (p : ℕ) (hp : p ∈ n.factorization.support) : n.factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp hp
  calc
    _ = ∑ p ∈ n.factorization.support, if p ∈ d.factors.P₀ then t else 0 := by
      apply sum_congr rfl
      intro p hp
      simp only [hval p hp, ne_eq, not_false_eq_true, and_true]
    _ = t * d.activeOmega n := by
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul, Nat.support_factorization, activeOmega,
        Nat.cast_id, Nat.mul_comm]

@[simp] theorem active_omega_data_unit (n : ℕ) : d.activeOmegaData.unitMark n = 1 := by
  simp [PartiallyActiveData.unitMark, activeOmegaData, activeOmegaFactors]

def activeProxyHeight (r : ℕ) (n : ℕ) : ℤ := (r : ℤ) * n - t * d.activeOmega n

def activeProxyKernelSum (X u : ℝ) (S : Finset ℕ) (gap : ℕ → ℕ)
    (g : ℕ → ℕ → ℂ) : ℂ :=
  ∑ q ∈ S, sourcesMean u (fun n => g q n * kernel (L₀ X)
    ((d.activeOmega (n + gap q) : ℝ) - (d.activeOmega n : ℝ) - q))

theorem active_omega_data_normalized_defect (b : ℕ) (q : ℤ) (n : ℕ) :
    d.activeOmegaData.normalizedDefect b q n =
      (d.activeOmega (n + b) : ℝ) - (d.activeOmega n : ℝ) - q := by
  have ht : (t : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt d.one_le_t)
  unfold normalizedDefect
  rw [d.active_omega_data_exponent, d.active_omega_data_exponent]
  push_cast
  field_simp

theorem active_omega_data_kernel_sum (X u : ℝ) (S : Finset ℕ) (gap : ℕ → ℕ)
    (g : ℕ → ℕ → ℂ) :
    d.activeOmegaData.activeKernelSum X u S gap g = d.activeProxyKernelSum X u S gap g := by
  simp only [activeKernelSum, activeKernelMean, activeProxyKernelSum,
    d.active_omega_data_normalized_defect, Int.cast_natCast]

theorem active_proxy_classes_kernel_uniform {M : ℕ} [NeZero M]
    (f : ℕ → ℝ) (hper : Function.Periodic f (t * M))
    (hf : ∀ n, f n = 0 ∨ f n = 1) (ξ : Fin t)
    (hphase : ∀ n, f n ≠ 0 → n % t = ξ.val) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖d.activeProxyKernelSum X u (Icc 1 (scaledCollisionCutoff t X)) (fun q => t * q)
        (fun q n => (f n : ℂ) * (f (n + t * q) : ℂ)) -
        (((t : ℝ) * (residueAverage (t * M) f) ^ 2 : ℝ) : ℂ) / 2‖ ≤ ε := by
  simpa only [d.active_omega_data_kernel_sum] using
    d.activeOmegaData.active_classes_kernel_uniform f hper hf ξ hphase ε hε

end LambertDigits.NumberFields.Galois.PartiallyActiveData

#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveData.active_omega_data_exponent
#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveData.active_proxy_classes_kernel_uniform
