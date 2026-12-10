import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RoughnessCRT
import LambertDigits.Arithmetic.Model.DivisorDensityBasis.DensityBasic

/-!
# The true ceiling residue average

The residue s remains uniform on the actual modulus Q. Complete ceiling
fibres have exactly r points; the two endpoints cancel because the test
is periodic. Thus no idealised substitute for the residue law is used.
-/

noncomputable section
open Finset LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Averages LambertDigits.Averages.Ordinary
open scoped Classical

namespace LambertDigits.Resonance.Geometry.Converse

theorem sum_range_eq_sum_Ioc_of_endpoints (f : ℕ → ℝ) (N : ℕ)
    (he : f N=f 0) : (∑ s ∈ range N, f s)=∑ s ∈ Ioc 0 N, f s := by
  have h := add_sum_Ioc_eq_sum_Icc (f := f) (Nat.zero_le N)
  rw [← Nat.range_succ_eq_Icc_zero, sum_range_succ] at h
  linarith

theorem ceilIndex_mul_self {r : ℕ} (hr : 0 < r) (m : ℕ) :
    ceilIndex r (r*m)=m := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  simp [ceilIndex, Nat.cast_mul, mul_div_cancel_left₀ _ hr0]

theorem mean_ceil_of_dvd_period {r P Q : ℕ} (hr : 0 < r) (hP : 0 < P)
    (hQ : 0 < Q) (hdiv : r*P ∣ Q) (f : ℕ → ℝ)
    (hf : ∀ n, f (n+P)=f n) :
    (∑ s ∈ range Q, f (ceilIndex r s))/(Q : ℝ) =
      (∑ x ∈ range P, f x)/(P : ℝ) := by
  obtain ⟨k, hk⟩ := hdiv
  have hkpos : 0 < k := by
    by_contra hh
    have hk0 : k=0 := by omega
    rw [hk0, Nat.mul_zero] at hk
    omega
  have hPk : 0 < P*k := Nat.mul_pos hP hkpos
  have he : f (P*k)=f 0 := by
    simpa only [zero_add, Nat.mul_comm] using periodic_add_mul_nat f hf 0 k
  have heceil : f (ceilIndex r (r*(P*k)))=f (ceilIndex r 0) := by
    rw [ceilIndex_mul_self hr]
    simpa only [ceilIndex, Nat.cast_zero, zero_div,
      Nat.ceil_zero] using he
  have hsum := sum_ceilBlocks_nat hr 0 (P*k) f
  simp only [Nat.mul_zero] at hsum
  rw [← sum_range_eq_sum_Ioc_of_endpoints (fun s => f (ceilIndex r s)) _ heceil,
    ← sum_range_eq_sum_Ioc_of_endpoints f _ he] at hsum
  rw [hk, Nat.mul_assoc]
  rw [hsum, Nat.cast_mul]
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [mul_div_mul_left _ _ hr0]
  exact mean_range_eq_of_dvd_period hP hPk (dvd_mul_right P k) f hf

theorem smallPrime_dvd_roughPeriod {D p : ℕ} (hp : p.Prime) (hpD : p ≤ D) :
    p ∣ roughPeriod D := by
  rw [roughPeriod_eq]
  exact dvd_prod_of_mem id (Nat.mem_primesLE.mpr ⟨hpD, hp⟩)

theorem roughAt_modEq {D x y : ℕ} (h : Nat.ModEq (roughPeriod D) x y) :
    RoughAt D x ↔ RoughAt D y := by
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  apply forall_congr'
  intro hpD
  exact not_congr (h.dvd_iff (smallPrime_dvd_roughPeriod hp hpD))

theorem roughAt_add_period (D n : ℕ) :
    RoughAt D (n+roughPeriod D) ↔ RoughAt D n := by
  apply roughAt_modEq
  change (n+roughPeriod D) % roughPeriod D = n % roughPeriod D
  simp

theorem rough_indicator_periodic (D : ℕ) :
    ∀ n, (if RoughAt D (n+roughPeriod D) then (1 : ℝ) else 0)=
      (if RoughAt D n then 1 else 0) := by
  intro n
  rw [roughAt_add_period]

theorem rough_indicator_range_mean (D : ℕ) :
    (∑ x ∈ range (roughPeriod D), if RoughAt D x then (1 : ℝ) else 0)/
      roughPeriod D = roughDensity D := by
  rw [← LambertDigits.Averages.Ordinary.uniformMean_zmod_eq_range]
  exact rough_single_mean D

theorem rough_residue_mean {D r Q : ℕ} (hr : 0 < r) (hQ : 0 < Q)
    (hdiv : r*roughPeriod D ∣ Q) (j : ℕ) :
    (∑ s ∈ range Q, if RoughAt D (ceilIndex r s+j) then (1 : ℝ) else 0)/Q =
      roughDensity D := by
  have hperiod : ∀ n, (if RoughAt D (n+j+roughPeriod D) then (1 : ℝ) else 0)=
      (if RoughAt D (n+j) then 1 else 0) := fun n => rough_indicator_periodic D (n+j)
  rw [mean_ceil_of_dvd_period hr (roughPeriod_pos D) hQ hdiv
    (fun n => if RoughAt D (n+j) then (1 : ℝ) else 0)
    (fun n => by simpa only [Nat.add_right_comm] using hperiod n)]
  rw [sum_range_add_of_periodic (fun n => if RoughAt D n then (1 : ℝ) else 0)
    (rough_indicator_periodic D) j]
  exact rough_indicator_range_mean D

theorem dilation_mul_roughPeriod_dvd_modulus {D r : ℕ} (hr : 0 < r) (hrD : r ≤ D) :
    r*roughPeriod D ∣ dilationCRTModulus D := by
  rw [roughPeriod_eq]
  exact Nat.mul_dvd_mul (dvd_dilationLcm hr hrD) (dvd_refl _)

def roughPairIndicator (D h n : ℕ) : ℝ :=
  (if RoughAt D n then 1 else 0)*(if RoughAt D (n+h) then 1 else 0)

theorem roughPairIndicator_periodic (D h : ℕ) :
    ∀ n, roughPairIndicator D h (n+roughPeriod D)=roughPairIndicator D h n := by
  intro n
  unfold roughPairIndicator
  rw [roughAt_add_period, Nat.add_right_comm n (roughPeriod D) h, roughAt_add_period]

theorem rough_pair_range_mean (D h : ℕ) :
    (∑ n ∈ range (roughPeriod D), roughPairIndicator D h n)/roughPeriod D =
      ∏ p : SmallPrime D, (1-2/(p.val : ℝ)+(if p.val ∣ h then (p.val : ℝ)⁻¹ else 0)) := by
  rw [← LambertDigits.Averages.Ordinary.uniformMean_zmod_eq_range]
  exact rough_pair_mean D h

theorem rough_residue_pair_mean_ordered {D r Q : ℕ} (hr : 0 < r) (hQ : 0 < Q)
    (hdiv : r*roughPeriod D ∣ Q) (j k : ℕ) (hjk : j ≤ k) :
    (∑ s ∈ range Q,
      (if RoughAt D (ceilIndex r s+j) then (1 : ℝ) else 0)*
        (if RoughAt D (ceilIndex r s+k) then (1 : ℝ) else 0))/Q =
      ∏ p : SmallPrime D, (1-2/(p.val : ℝ)+
        (if Nat.ModEq p.val j k then (p.val : ℝ)⁻¹ else 0)) := by
  have hform (n : ℕ) :
      (if RoughAt D (n+j) then (1 : ℝ) else 0)*(if RoughAt D (n+k) then 1 else 0) =
        roughPairIndicator D (k-j) (n+j) := by
    unfold roughPairIndicator
    rw [Nat.add_assoc, Nat.add_sub_of_le hjk]
  simp_rw [hform]
  rw [mean_ceil_of_dvd_period hr (roughPeriod_pos D) hQ hdiv
    (fun n => roughPairIndicator D (k-j) (n+j))
    (fun n => by simpa only [Nat.add_right_comm] using
      roughPairIndicator_periodic D (k-j) (n+j))]
  rw [sum_range_add_of_periodic (roughPairIndicator D (k-j))
    (roughPairIndicator_periodic D (k-j)) j, rough_pair_range_mean]
  apply prod_congr rfl
  intro p _
  simp only [Nat.modEq_iff_dvd' hjk]

theorem rough_residue_pair_mean {D r Q : ℕ} (hr : 0 < r) (hQ : 0 < Q)
    (hdiv : r*roughPeriod D ∣ Q) (j k : ℕ) :
    (∑ s ∈ range Q,
      (if RoughAt D (ceilIndex r s+j) then (1 : ℝ) else 0)*
        (if RoughAt D (ceilIndex r s+k) then (1 : ℝ) else 0))/Q =
      ∏ p : SmallPrime D, (1-2/(p.val : ℝ)+
        (if Nat.ModEq p.val j k then (p.val : ℝ)⁻¹ else 0)) := by
  by_cases hjk : j ≤ k
  · exact rough_residue_pair_mean_ordered hr hQ hdiv j k hjk
  · have hh := rough_residue_pair_mean_ordered hr hQ hdiv k j (by omega)
    simpa only [Nat.ModEq.comm, mul_comm] using hh

#print axioms mean_ceil_of_dvd_period
#print axioms rough_residue_mean
#print axioms rough_residue_pair_mean

end LambertDigits.Resonance.Geometry.Converse
