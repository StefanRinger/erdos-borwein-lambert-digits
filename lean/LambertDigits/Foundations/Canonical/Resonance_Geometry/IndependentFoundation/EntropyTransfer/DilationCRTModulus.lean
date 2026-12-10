import LambertDigits.Foundations.Canonical.Resonance_Geometry.IndependentFoundation.EntropyTransfer.ProfileTailScale
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.PrimeCounting

/-!
# The actual dilation CRT modulus and its elementary size bound

The modulus is lcm(1,...,D) times the product of the primes at most D.
Every dilation divides it, every small-prime valuation cap exceeds D,
and every prime larger than D is coprime to it. Its subpolynomial growth
on the literal D=floor(log log M) scale follows from a finite product
bound. No Chebyshev estimate or prime-number theorem is needed here.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset Filter Real
open scoped Topology
noncomputable section

def dilationLcm (D : ℕ) : ℕ := (Icc 1 D).lcm id

def dilationCRTModulus (D : ℕ) : ℕ :=
  dilationLcm D * ∏ p ∈ D.primesLE, p

def loglogDilation (M : ℕ) : ℕ := ⌊profileTailLogLog M⌋₊

theorem dilationLcm_pos (D : ℕ) : 0 < dilationLcm D := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro n hn
  exact Nat.ne_of_gt (show 0 < n by have := (mem_Icc.mp hn).1; omega)

theorem dilationCRTModulus_pos (D : ℕ) : 0 < dilationCRTModulus D := by
  apply Nat.mul_pos (dilationLcm_pos D)
  exact prod_pos fun p hp => (Nat.mem_primesLE.mp hp).2.pos

theorem dvd_dilationLcm {d D : ℕ} (hd : 0 < d) (hdD : d ≤ D) :
    d ∣ dilationLcm D :=
  Finset.dvd_lcm (mem_Icc.mpr ⟨hd,hdD⟩)

theorem dvd_dilationCRTModulus {d D : ℕ} (hd : 0 < d) (hdD : d ≤ D) :
    d ∣ dilationCRTModulus D :=
  (dvd_dilationLcm hd hdD).trans (dvd_mul_right _ _)

theorem dilationLcm_dvd_intervalProduct (D : ℕ) :
    dilationLcm D ∣ ∏ n ∈ Icc 1 D, n :=
  Finset.lcm_dvd (fun n hn => Finset.dvd_prod_of_mem id hn)

theorem dilationPrimeProduct_dvd_intervalProduct (D : ℕ) :
    (∏ p ∈ D.primesLE, p) ∣ ∏ n ∈ Icc 1 D, n := by
  apply prod_dvd_prod_of_subset D.primesLE (Icc 1 D) id
  intro p hp
  obtain ⟨hpD,hprime⟩ := Nat.mem_primesLE.mp hp
  exact mem_Icc.mpr ⟨hprime.pos,hpD⟩

theorem dilationCRTModulus_dvd_intervalProduct_sq (D : ℕ) :
    dilationCRTModulus D ∣ (∏ n ∈ Icc 1 D, n)^2 := by
  simpa only [dilationCRTModulus,pow_two] using
    mul_dvd_mul (dilationLcm_dvd_intervalProduct D)
      (dilationPrimeProduct_dvd_intervalProduct D)

theorem dilationCRTModulus_coprime_large_prime {D p : ℕ}
    (hp : Nat.Prime p) (hDp : D < p) : Nat.Coprime (dilationCRTModulus D) p := by
  have hprod : Nat.Coprime (∏ n ∈ Icc 1 D, n) p := by
    apply Nat.coprime_prod_left_iff.mpr
    intro n hn
    obtain ⟨hn1,hnD⟩ := mem_Icc.mp hn
    apply (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hpn
    have hpnle := Nat.le_of_dvd (show 0 < n by omega) hpn
    omega
  have hsq : Nat.Coprime ((∏ n ∈ Icc 1 D, n)^2) p := by
    rw [pow_two,Nat.coprime_mul_iff_left]
    exact ⟨hprod,hprod⟩
  exact hsq.coprime_dvd_left (dilationCRTModulus_dvd_intervalProduct_sq D)

theorem dilationCRTModulus_prime_support {D p : ℕ}
    (hp : Nat.Prime p) (hdiv : p ∣ dilationCRTModulus D) : p ≤ D := by
  by_contra h
  have hcop := (dilationCRTModulus_coprime_large_prime hp (lt_of_not_ge h)).symm
  exact (hp.coprime_iff_not_dvd.mp hcop) hdiv

/-- Multiplying the lcm by one copy of every small prime supplies the
next prime power, so the threshold is genuinely above D. -/
theorem dilationCRTModulus_small_prime_power {D p : ℕ}
    (hp : Nat.Prime p) (hpD : p ≤ D) :
    D < p ^ (dilationCRTModulus D).factorization p := by
  have hD0 : D ≠ 0 := by have := hp.pos; omega
  have hlow : p ^ Nat.log p D ∣ dilationLcm D :=
    dvd_dilationLcm (pow_pos hp.pos _) (Nat.pow_log_le_self p hD0)
  have hprime : p ∣ ∏ q ∈ D.primesLE, q :=
    Finset.dvd_prod_of_mem id (Nat.mem_primesLE.mpr ⟨hpD,hp⟩)
  have hfull : p ^ (Nat.log p D+1) ∣ dilationCRTModulus D := by
    simpa only [pow_succ,dilationCRTModulus] using mul_dvd_mul hlow hprime
  have hfactor := (hp.pow_dvd_iff_le_factorization (dilationCRTModulus_pos D).ne').mp hfull
  exact (Nat.lt_pow_succ_log_self hp.one_lt D).trans_le
    (Nat.pow_le_pow_right (by have := hp.pos; omega) hfactor)

theorem intervalProduct_le_power (D : ℕ) :
    (∏ n ∈ Icc 1 D, n) ≤ (max 2 D)^D := by
  calc
    _ ≤ ∏ _n ∈ Icc 1 D, max 2 D := prod_le_prod' fun n hn =>
      (mem_Icc.mp hn).2.trans (le_max_right _ _)
    _ = _ := by simp

theorem dilationCRTModulus_le_power (D : ℕ) :
    dilationCRTModulus D ≤ (max 2 D)^(2*D) := by
  have hprod : 0 < ∏ n ∈ Icc 1 D, n := prod_pos fun n hn => by
    have := (mem_Icc.mp hn).1
    omega
  calc
    _ ≤ (∏ n ∈ Icc 1 D, n)^2 := Nat.le_of_dvd (pow_pos hprod _)
      (dilationCRTModulus_dvd_intervalProduct_sq D)
    _ ≤ ((max 2 D)^D)^2 := Nat.pow_le_pow_left (intervalProduct_le_power D) _
    _ = _ := by rw [← pow_mul]; congr 1; omega

theorem log_dilationCRTModulus_le {D : ℕ} (hD : 2 ≤ D) :
    log (dilationCRTModulus D : ℝ) ≤ 2 * (D : ℝ)^2 := by
  have hQ0 : (0 : ℝ) < dilationCRTModulus D := by exact_mod_cast dilationCRTModulus_pos D
  have hbound : (dilationCRTModulus D : ℝ) ≤ (D : ℝ)^(2*D) := by
    exact_mod_cast (by simpa only [max_eq_right hD] using dilationCRTModulus_le_power D)
  have hlog := log_le_log hQ0 hbound
  rw [log_pow] at hlog
  have hlogD : log (D : ℝ) ≤ (D : ℝ) := log_le_self (Nat.cast_nonneg D)
  have hmul := mul_le_mul_of_nonneg_left hlogD (show (0 : ℝ) ≤ 2*D by positivity)
  push_cast at hlog
  nlinarith

theorem loglogDilation_le {M : ℕ} (hM : 0 ≤ profileTailLogLog M) :
    (loglogDilation M : ℝ) ≤ profileTailLogLog M := Nat.floor_le hM

theorem loglogDilation_eventually_pos : ∀ᶠ M in atTop, 1 ≤ loglogDilation M := by
  filter_upwards [profileTailLogLog_tendsto_atTop.eventually_ge_atTop 1] with M hM
  exact Nat.le_floor (by simpa only [Nat.cast_one] using hM)

theorem loglogDilation_tendsto_atTop : Tendsto loglogDilation atTop atTop := by
  apply tendsto_atTop.2
  intro K
  filter_upwards [profileTailLogLog_tendsto_atTop.eventually_ge_atTop (K : ℝ)] with M hM
  exact Nat.le_floor hM

theorem loglogDilation_polynomial_bound :
    ∀ᶠ M in atTop, (loglogDilation M : ℝ) ≤ 1 * profileTailLogLog M ^ 1 := by
  filter_upwards [profileTailLogLog_tendsto_atTop.eventually_ge_atTop 0] with M hM
  simpa only [one_mul,pow_one] using loglogDilation_le hM

theorem dilationCRTModulus_loglog_exp_bound :
    ∀ᶠ M in atTop, (dilationCRTModulus (loglogDilation M) : ℝ) ≤
      exp (2 * profileTailLogLog M ^ 2) := by
  filter_upwards [profileTailLogLog_tendsto_atTop.eventually_ge_atTop 2] with M hM
  have hD : 2 ≤ loglogDilation M := Nat.le_floor hM
  have hDL := loglogDilation_le (show 0 ≤ profileTailLogLog M by linarith)
  have hlog := log_dilationCRTModulus_le hD
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (loglogDilation M)) hDL 2
  have hQ0 : (0 : ℝ) < dilationCRTModulus (loglogDilation M) := by
    exact_mod_cast dilationCRTModulus_pos (loglogDilation M)
  rw [← exp_log hQ0]
  apply exp_le_exp.mpr
  linarith

theorem dilationCRTModulus_loglog_ratio_tendsto_zero :
    Tendsto (fun M => (dilationCRTModulus (loglogDilation M) : ℝ)/
      ((loglogDilation M*M : ℕ) : ℝ)) atTop (𝓝 0) :=
  exp_loglog_polynomial_modulus_ratio_tendsto_zero loglogDilation
    (fun M => dilationCRTModulus (loglogDilation M)) 2 2 loglogDilation_eventually_pos
    dilationCRTModulus_loglog_exp_bound

theorem loglogDilation_div_nat_tendsto_zero :
    Tendsto (fun M => (loglogDilation M : ℝ)/(M : ℝ)) atTop (𝓝 0) := by
  simpa only [rpow_one] using nat_loglog_polynomial_div_rpow_tendsto_zero loglogDilation
    (by norm_num : (0 : ℝ) ≤ 1) 1 (by norm_num : (0 : ℝ) < 1)
    loglogDilation_polynomial_bound

theorem loglogDilation_sq_polynomial_bound :
    ∀ᶠ M in atTop, ((loglogDilation M)^2 : ℝ) ≤ 1 * profileTailLogLog M ^ 2 := by
  filter_upwards [profileTailLogLog_tendsto_atTop.eventually_ge_atTop 0] with M hM
  simpa only [one_mul] using pow_le_pow_left₀
    (Nat.cast_nonneg (loglogDilation M)) (loglogDilation_le hM) 2

/-- The literal pure-case word length D^2 and the actual ceiling tail
padding satisfy the growing-word tail factor criterion. -/
theorem profileJointTailFactor_pure_loglog_tendsto_zero {b C : ℝ}
    (hb : 1 < b) (hrate : 1 < C * log b) :
    Tendsto (fun M => profileJointTailFactor b M (loglogDilation M)
      ((loglogDilation M)^2) (profileTailCutoff C M ((loglogDilation M)^2)))
      atTop (𝓝 0) := by
  apply profileJointTailFactor_cutoff_tendsto_zero hb (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 1) hrate 1 2 (by norm_num) loglogDilation
    (fun M => (loglogDilation M)^2) loglogDilation_polynomial_bound
  filter_upwards [loglogDilation_sq_polynomial_bound] with M hM
  exact_mod_cast hM

end
end LambertDigits.Digits.Foundation.EntropyTransfer
