

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.InfiniteSum.Order
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Truncation
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Arithmetic
import LambertDigits.Foundations.Canonical.Foundations_Entropy.ArithmeticElementary
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Entropy
import LambertDigits.Foundations.Canonical.Foundations_Entropy.NormalityAdapter
import LambertDigits.Foundations.Canonical.Foundations_Entropy.NormalityDefinitions
import LambertDigits.Foundations.Entropy.FrameworkParameter
import LambertDigits.Foundations.Entropy.RoughnessChain
import LambertDigits.Foundations.Canonical.Foundations_Entropy.RemainderMean
import LambertDigits.Foundations.Canonical.Facades.Foundations_Entropy.PreparationAssembly
import LambertDigits.Foundations.Canonical.Foundations_Entropy.DigitsAlphabet

section ExampleArithmetic_000

/-!
# Literal ceiling source for the rough-chain law

The complete residue source is the actual ceiling `ceil(s/d)`.
Its law is transported by counting the exact finite fibers, with no
independence claim between different sites or between counts and remainders.
The proof uses the following arithmetic estimates.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace LambertDigits.Foundations.Entropy.Roughness

/-- The actual ceiling map, not an abstract quotient surrogate. -/
def ceilIndex (d n : ℕ) : ℕ := ⌈(n : ℝ) / d⌉₊

def ceilBlockNat (d : ℕ) (p : ℕ × Fin d) : ℕ := d * p.1 - p.2.val

theorem ceilBlockNat_positive {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (r : Fin d) :
    0 < ceilBlockNat d (m,r) := by
  have hdm : d ≤ d*m := by simpa using Nat.mul_le_mul_left d hm
  have hr := r.isLt
  dsimp [ceilBlockNat]
  omega

theorem ceilIndex_ceilBlockNat {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (r : Fin d) :
    ceilIndex d (ceilBlockNat d (m,r)) = m := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdm : d ≤ d*m := by simpa using Nat.mul_le_mul_left d hm
  have hrle : r.val ≤ d*m := (Nat.le_of_lt r.isLt).trans hdm
  have hrR : (r.val : ℝ) < d := by exact_mod_cast r.isLt
  unfold ceilIndex ceilBlockNat
  apply (Nat.ceil_eq_iff hm.ne').mpr
  rw [Nat.cast_sub hrle, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  constructor
  · rw [lt_div_iff₀ hdR]
    nlinarith
  · rw [div_le_iff₀ hdR]
    have hr0 : (0 : ℝ) ≤ r.val := Nat.cast_nonneg _
    nlinarith

theorem ceilBlockNat_injOn {d : ℕ} (hd : 0 < d) (a b : ℕ) :
    Set.InjOn (ceilBlockNat d) (↑((Ioc a b) ×ˢ (univ : Finset (Fin d))) : Set (ℕ × Fin d)) := by
  rintro ⟨m,r⟩ hm ⟨n,s⟩ hn h
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le a) (mem_Ioc.mp (mem_product.mp hm).1).1
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le a) (mem_Ioc.mp (mem_product.mp hn).1).1
  have hmn := congrArg (ceilIndex d) h
  rw [ceilIndex_ceilBlockNat hd hm0, ceilIndex_ceilBlockNat hd hn0] at hmn
  subst n
  have hdm : d ≤ d*m := by simpa using Nat.mul_le_mul_left d hm0
  have hrs : r = s := by
    apply Fin.ext
    have hr := r.isLt
    have hs := s.isLt
    dsimp [ceilBlockNat] at h
    omega
  subst s
  rfl

theorem image_ceilBlocks_nat {d : ℕ} (hd : 0 < d) (a b : ℕ) :
    (((Ioc a b) ×ˢ (univ : Finset (Fin d))).image (ceilBlockNat d)) = Ioc (d*a) (d*b) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  ext n
  constructor
  · intro hn
    obtain ⟨⟨m,r⟩, hp, rfl⟩ := mem_image.mp hn
    have hm := mem_Ioc.mp (mem_product.mp hp).1
    have hr := r.isLt
    have hdam : d*a+d ≤ d*m := by
      simpa only [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left d (Nat.succ_le_of_lt hm.1)
    have hdmb : d*m ≤ d*b := Nat.mul_le_mul_left d hm.2
    exact mem_Ioc.mpr ⟨by dsimp [ceilBlockNat]; omega, by dsimp [ceilBlockNat]; omega⟩
  · intro hn
    have hn' := mem_Ioc.mp hn
    let m := ceilIndex d n
    have hm : a < m ∧ m ≤ b := by
      constructor
      · apply Nat.lt_ceil.mpr
        rw [lt_div_iff₀ hdR]
        exact_mod_cast (by simpa only [Nat.mul_comm] using hn'.1 : a*d < n)
      · apply Nat.ceil_le.mpr
        rw [div_le_iff₀ hdR]
        exact_mod_cast (by simpa only [Nat.mul_comm] using hn'.2 : n ≤ b*d)
    have hndm : n ≤ d*m := by
      have hc := Nat.le_ceil ((n : ℝ)/d)
      have hmul := (div_le_iff₀ hdR).mp hc
      dsimp [m, ceilIndex]
      exact_mod_cast (by nlinarith : (n : ℝ) ≤ d * ⌈(n : ℝ)/d⌉₊)
    have hdmlt : d*m < n+d := by
      have hc := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg n) hdR.le)
      have hmul := mul_lt_mul_of_pos_right hc hdR
      have hcancel := div_mul_cancel₀ (n : ℝ) hdR.ne'
      have hr : (d : ℝ) * m < n+d := by
        dsimp [m, ceilIndex]
        nlinarith
      exact_mod_cast hr
    let r : Fin d := ⟨d*m-n, by omega⟩
    apply mem_image.mpr
    refine ⟨(m,r), mem_product.mpr ⟨mem_Ioc.mpr hm, mem_univ _⟩, ?_⟩
    dsimp [ceilBlockNat, r]
    omega

/-- Summing over complete fibers repeats each actual quotient exactly `d` times. -/
theorem sum_ceilBlocks_nat {d : ℕ} (hd : 0 < d) (a b : ℕ) (F : ℕ → ℝ) :
    (∑ n ∈ Ioc (d*a) (d*b), F (ceilIndex d n)) =
      d * ∑ m ∈ Ioc a b, F m := by
  rw [← image_ceilBlocks_nat hd, sum_image (ceilBlockNat_injOn hd a b), sum_product]
  rw [mul_sum]
  apply sum_congr rfl
  intro m hm
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le a) (mem_Ioc.mp hm).1
  simp only [ceilIndex_ceilBlockNat hd hm0, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- A finite periodic block has the same sum after any natural shift. -/
theorem sum_periodic_block (Q : ℕ) (f : ℕ → ℝ)
    (hperiod : ∀ n, f (n + Q) = f n) (j : ℕ) :
    (∑ a ∈ range Q, f (a + j)) = ∑ a ∈ range Q, f a := by
  induction j with
  | zero => simp
  | succ j ih =>
      have h0 := sum_range_succ (fun a => f (a + j)) Q
      have h1 := sum_range_succ' (fun a => f (a + j)) Q
      have he : (fun a => f ((a + 1) + j)) = fun a => f (a + (j + 1)) := by
        funext a
        congr 1
        omega
      rw [he] at h1
      have hp : f (Q + j) = f j := by simpa only [Nat.add_comm] using hperiod j
      simp only [Nat.zero_add, hp] at h0 h1
      linarith

theorem roughAt_congr_modEq (P : Finset ℕ) {q x y : ℕ}
    (hP : ∀ p ∈ P, p ∣ q) (h : Nat.ModEq q x y) :
    roughAt P x ↔ roughAt P y := by
  unfold roughAt
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  exact not_congr (h.dvd_iff (hP p hp))

theorem roughProgressionCount_mod (P H : Finset ℕ) {q : ℕ}
    (hP : ∀ p ∈ P, p ∣ q) (stride n : ℕ) :
    roughProgressionCount P H stride (n%q) = roughProgressionCount P H stride n := by
  unfold roughProgressionCount
  congr 1
  apply filter_congr
  intro h _
  exact roughAt_congr_modEq P hP ((Nat.mod_modEq n q).add_right (stride*h))

theorem sum_Ioc_zero_eq_range {q : ℕ} (F : ℕ → ℝ) (hF : F q = F 0) :
    (∑ n ∈ Ioc 0 q, F n) = ∑ n ∈ range q, F n := by
  have he : insert 0 (Ioc 0 q) = range (q+1) := by
    ext n
    simp only [mem_insert, mem_Ioc, mem_range]
    omega
  have hs := congrArg (fun S : Finset ℕ => ∑ n ∈ S, F n) he
  rw [sum_insert (by simp : 0 ∉ Ioc 0 q), sum_range_succ, hF] at hs
  linarith

theorem ceilIndex_mul {d : ℕ} (hd : 0 < d) (q : ℕ) :
    ceilIndex d (d*q) = q := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp [ceilIndex, Nat.cast_mul, hdR]

/-- A complete source modulo d*q induces the exact uniform ceiling law
modulo q. The test function may be any q-periodic observable. -/
theorem mean_ceiling_source {d q : ℕ} (hd : 0 < d) (hq : 0 < q)
    (F : ℕ → ℝ) (hF : F q = F 0) :
    (∑ s ∈ range (d*q), F (ceilIndex d s))/(d*q : ℕ) =
      (∑ n ∈ range q, F n)/(q : ℝ) := by
  have hFceil : F (ceilIndex d (d*q)) = F (ceilIndex d 0) := by
    rw [ceilIndex_mul hd]
    simpa only [ceilIndex, Nat.cast_zero, zero_div, Nat.ceil_zero] using hF
  have hs := sum_ceilBlocks_nat hd 0 q F
  simp only [Nat.mul_zero] at hs
  rw [sum_Ioc_zero_eq_range _ hFceil, sum_Ioc_zero_eq_range F hF] at hs
  rw [hs, Nat.cast_mul]
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  exact mul_div_mul_left _ _ hdR

theorem roughProgressionCount_periodic (P H : Finset ℕ) {q : ℕ}
    (hP : ∀ p ∈ P, p ∣ q) (stride n : ℕ) :
    roughProgressionCount P H stride (n+q) = roughProgressionCount P H stride n := by
  unfold roughProgressionCount
  congr 1
  apply filter_congr
  intro j _
  apply roughAt_congr_modEq P hP
  exact (show Nat.ModEq q (n+q) n by simp [Nat.ModEq]).add_right (stride*j)

/-- This is equality of complete laws, so it transports variance and tail
events as well as expectations. Arbitrary fixed block origins are allowed. -/
theorem mean_rough_ceiling_law {d q : ℕ} (hd : 0 < d) (hq : 0 < q)
    (P H : Finset ℕ) (hP : ∀ p ∈ P, p ∣ q) (origin : ℕ) (F : ℕ → ℝ) :
    (∑ s ∈ range (d*q), F (roughProgressionCount P H 1
      (ceilIndex d s+origin)))/(d*q : ℕ) =
      (∑ n ∈ range q, F (roughProgressionCount P H 1 n))/(q : ℝ) := by
  have hperiod (n : ℕ) :
      F (roughProgressionCount P H 1 (n+q)) = F (roughProgressionCount P H 1 n) :=
    congrArg F (roughProgressionCount_periodic P H hP 1 n)
  have hends : F (roughProgressionCount P H 1 (q+origin)) =
      F (roughProgressionCount P H 1 (0+origin)) := by
    simpa only [Nat.add_comm q origin, Nat.zero_add] using hperiod origin
  rw [mean_ceiling_source hd hq
    (fun n => F (roughProgressionCount P H 1 (n+origin))) hends]
  congr 1
  exact sum_periodic_block q (fun n => F (roughProgressionCount P H 1 n)) hperiod origin

/-- Lemma for the actual ceiling source, before identifying d*q with L*.
-/
theorem chain_ceil_variance {d q : ℕ} (hd : 0 < d) (hq : 0 < q)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hprod : (∏ p ∈ P, p) ∣ q)
    (origin K : ℕ) :
    (∑ s ∈ range (d*q),
      ((roughProgressionCount P (range K) 1 (ceilIndex d s+origin) : ℝ)-
        K*rho P)^2)/(d*q : ℕ) ≤ K*rho P := by
  have hpq (p : ℕ) (hp : p ∈ P) : p ∣ q :=
    (dvd_prod_of_mem (fun p : ℕ => p) hp).trans hprod
  rw [mean_rough_ceiling_law hd hq P (range K) hpq origin
    (fun k => ((k : ℝ)-K*rho P)^2)]
  exact chain_variance hq P hP hprod K

#print axioms mean_ceiling_source
#print axioms mean_rough_ceiling_law
#print axioms chain_ceil_variance

end LambertDigits.Foundations.Entropy.Roughness
end
end ExampleArithmetic_000

section ExampleArithmetic_001

/-! # Literal cofactor modulus for the rough-chain estimate -/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.Foundations.Entropy

def frameworkPrimes (D : ℕ) : Finset ℕ := (range (D+1)).filter Nat.Prime

theorem framework_primes_prime (D : ℕ) : ∀ p ∈ frameworkPrimes D, p.Prime :=
  fun _ hp => (mem_filter.mp hp).2

theorem framework_modulus_div_d {D d : ℕ} (hd : 0 < d) (hdD : d ≤ D) :
    frameworkModulus D/d = (LambertDigits.Arithmetic.Model.divisorModulus D/d)*(∏ p ∈ frameworkPrimes D, p) := by
  obtain ⟨k, hk⟩ := LambertDigits.Arithmetic.Model.dvd_divisor_modulus (mem_Icc.mpr ⟨hd,hdD⟩)
  change (LambertDigits.Arithmetic.Model.divisorModulus D*(∏ p ∈ frameworkPrimes D, p))/d = _
  rw [hk, Nat.mul_div_cancel_left _ hd, Nat.mul_assoc, Nat.mul_div_cancel_left _ hd]

theorem prime_product_dvd_framework_quotient {D d : ℕ} (hd : 0 < d) (hdD : d ≤ D) :
    (∏ p ∈ frameworkPrimes D, p) ∣ frameworkModulus D/d := by
  rw [framework_modulus_div_d hd hdD]
  exact dvd_mul_left _ _

theorem framework_quotient_pos {D d : ℕ} (hd : 0 < d) (hdD : d ≤ D) :
    0 < frameworkModulus D/d := by
  have hdQ : d ∣ frameworkModulus D :=
    dvd_mul_of_dvd_left (LambertDigits.Arithmetic.Model.dvd_divisor_modulus (mem_Icc.mpr ⟨hd,hdD⟩)) _
  exact Nat.div_pos (Nat.le_of_dvd (framework_modulus_pos D) hdQ) hd

/-- Sharp chain variance at the paper's actual quotient L*/d. -/
theorem chain_framework_quotient_variance {D d : ℕ} (hd : 0 < d) (hdD : d ≤ D) (K : ℕ) :
    (∑ n ∈ range (frameworkModulus D/d),
      ((Roughness.roughProgressionCount (frameworkPrimes D) (range K) 1 n : ℝ)-
        K*Roughness.rho (frameworkPrimes D))^2)/(frameworkModulus D/d : ℕ) ≤
      K*Roughness.rho (frameworkPrimes D) :=
  Roughness.chain_variance (framework_quotient_pos hd hdD) (frameworkPrimes D)
    (framework_primes_prime D) (prime_product_dvd_framework_quotient hd hdD) K

/-- Sharp variance at the literal source s modulo L*, with the literal
ceiling cofactor ceil(s/d), for every consecutive block origin. -/
theorem chain_actual_source_variance {D d : ℕ} (hd : 0 < d) (hdD : d ≤ D)
    (origin K : ℕ) :
    (∑ s ∈ range (frameworkModulus D),
      ((Roughness.roughProgressionCount (frameworkPrimes D) (range K) 1
        (Roughness.ceilIndex d s+origin) : ℝ)-
        K*Roughness.rho (frameworkPrimes D))^2)/(frameworkModulus D : ℝ) ≤
      K*Roughness.rho (frameworkPrimes D) := by
  have hdQ : d ∣ frameworkModulus D :=
    dvd_mul_of_dvd_left (LambertDigits.Arithmetic.Model.dvd_divisor_modulus (mem_Icc.mpr ⟨hd,hdD⟩)) _
  have hmul : d*(frameworkModulus D/d) = frameworkModulus D := Nat.mul_div_cancel' hdQ
  simpa only [hmul] using Roughness.chain_ceil_variance hd (framework_quotient_pos hd hdD)
    (frameworkPrimes D) (framework_primes_prime D)
    (prime_product_dvd_framework_quotient hd hdD) origin K

#print axioms framework_modulus_div_d
#print axioms chain_framework_quotient_variance
#print axioms chain_actual_source_variance

end LambertDigits.Foundations.Entropy
end
end ExampleArithmetic_001

section ExampleArithmetic_002

/-!
# Sharp exceptional fractions for the literal cofactor source

The random source is exactly s in [0,L*), and the tested cofactor block starts
at ceil(s/d)+origin. These are finite counting statements. They impose no
independence on distinct positions or on any remainder coupled to the source.
-/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Foundations.Entropy

def cofactorChainsCount (D d K origin s : ℕ) : ℕ :=
  Roughness.roughProgressionCount (frameworkPrimes D) (range K) 1
    (Roughness.ceilIndex d s+origin)

/-- The exact first moment in Lemma for the literal source, with any block origin.
-/
theorem chain_actual_expectation {D d : ℕ} (hd : 0 < d) (hdD : d ≤ D)
    (origin K : ℕ) :
    (∑ s ∈ range (frameworkModulus D), (cofactorChainsCount D d K origin s : ℝ))/
      (frameworkModulus D : ℝ) = (K : ℝ)*Roughness.rho (frameworkPrimes D) := by
  have hdQ : d ∣ frameworkModulus D :=
    dvd_mul_of_dvd_left (LambertDigits.Arithmetic.Model.dvd_divisor_modulus (mem_Icc.mpr ⟨hd,hdD⟩)) _
  have hmul : d*(frameworkModulus D/d) = frameworkModulus D := Nat.mul_div_cancel' hdQ
  have hpq (p : ℕ) (hp : p ∈ frameworkPrimes D) : p ∣ frameworkModulus D/d :=
    (dvd_prod_of_mem (fun p : ℕ => p) hp).trans (prime_product_dvd_framework_quotient hd hdD)
  have hlaw := Roughness.mean_rough_ceiling_law hd (framework_quotient_pos hd hdD)
    (frameworkPrimes D) (range K) hpq origin (fun k => (k : ℝ))
  calc
    _ = (∑ n ∈ range (frameworkModulus D/d),
        (Roughness.roughProgressionCount (frameworkPrimes D) (range K) 1 n : ℝ))/
        (frameworkModulus D/d : ℕ) := by simpa only [hmul, cofactorChainsCount] using hlaw
    _ = _ := Roughness.chain_expectation (framework_quotient_pos hd hdD)
      (frameworkPrimes D) (framework_primes_prime D)
      (prime_product_dvd_framework_quotient hd hdD) K

/-- The literal source has no rough position with probability at most 1/(Kρ). -/
theorem chain_actual_no_site {D d : ℕ} (hd : 0 < d) (hdD : d ≤ D)
    (origin : ℕ) {K : ℕ} (hK : 0 < K) :
    (((range (frameworkModulus D)).filter fun s => cofactorChainsCount D d K origin s = 0).card : ℝ)/
      (frameworkModulus D : ℝ) ≤ 1/((K : ℝ)*Roughness.rho (frameworkPrimes D)) := by
  let X : ℕ → ℝ := fun s => cofactorChainsCount D d K origin s
  let m : ℝ := K*Roughness.rho (frameworkPrimes D)
  have hm : 0 < m := mul_pos (by exact_mod_cast hK)
    (Roughness.rho_pos (frameworkPrimes D) (framework_primes_prime D))
  have hvar : (∑ s ∈ range (frameworkModulus D), (X s-m)^2)/(frameworkModulus D : ℝ) ≤ m :=
    chain_actual_source_variance hd hdD origin K
  have hh := Roughness.empirical_lower_tail_bound
    (framework_modulus_pos D) X m m m hm hvar
  have hf : (range (frameworkModulus D)).filter (fun s => X s ≤ m-m) =
      (range (frameworkModulus D)).filter (fun s => cofactorChainsCount D d K origin s = 0) := by
    ext s
    simp only [mem_filter, sub_self, X, Nat.cast_nonpos, Nat.le_zero]
  rw [hf] at hh
  calc
    _ ≤ m/m^2 := hh
    _ = 1/m := by field_simp [hm.ne']
    _ = _ := rfl

/-- The explicit Lemma constant 7 for the actual ceiling source.
-/
theorem chain_actual_few_positions {D d : ℕ} (hd : 0 < d) (hdD : d ≤ D)
    (origin : ℕ) {K : ℕ} (hK : 0 < K) :
    (((range (frameworkModulus D)).filter fun s => (cofactorChainsCount D d K origin s : ℝ) <
      (3/5 : ℝ)*((K : ℝ)*Roughness.rho (frameworkPrimes D))).card : ℝ)/
      (frameworkModulus D : ℝ) ≤ 7/((K : ℝ)*Roughness.rho (frameworkPrimes D)) := by
  let X : ℕ → ℝ := fun s => cofactorChainsCount D d K origin s
  let m : ℝ := K*Roughness.rho (frameworkPrimes D)
  have hm : 0 < m := mul_pos (by exact_mod_cast hK)
    (Roughness.rho_pos (frameworkPrimes D) (framework_primes_prime D))
  have ha : 0 < (2/5 : ℝ)*m := mul_pos (by norm_num) hm
  have hvar : (∑ s ∈ range (frameworkModulus D), (X s-m)^2)/(frameworkModulus D : ℝ) ≤ m :=
    chain_actual_source_variance hd hdD origin K
  have hh := Roughness.empirical_lower_tail_bound
    (framework_modulus_pos D) X m ((2/5)*m) m ha hvar
  have hsub : (range (frameworkModulus D)).filter (fun s => X s < (3/5 : ℝ)*m) ⊆
      (range (frameworkModulus D)).filter (fun s => X s ≤ m-(2/5)*m) := by
    intro s hs
    obtain ⟨hsQ, hsX⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hsQ, by linarith⟩
  have hQr : (0 : ℝ) ≤ frameworkModulus D := by positivity
  calc
    _ ≤ (((range (frameworkModulus D)).filter fun s => X s ≤ m-(2/5)*m).card : ℝ)/
        (frameworkModulus D : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub) hQr
    _ ≤ m/((2/5)*m)^2 := hh
    _ ≤ 7/m := by
      apply (div_le_div_iff₀ (sq_pos_of_pos ha) hm).mpr
      nlinarith [sq_nonneg m]
    _ = _ := rfl

/-- The finite prime set in the CRT calculation is exactly paper roughness. -/
theorem framework_rough_iff (D x : ℕ) :
    Roughness.roughAt (frameworkPrimes D) x ↔ isRough D x := by
  constructor
  · intro h p hp hpD
    exact h p (mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩)
  · intro h p hp
    obtain ⟨hpD,hpP⟩ := mem_filter.mp hp
    exact h p hpP (by have := mem_range.mp hpD; omega)

def unpartitionedChainsCount (D d K origin s : ℕ) : ℕ :=
  ((range K).filter fun j => LambertDigits.Digits.Foundation.Pivot.IsUnshared D d
    (Roughness.ceilIndex d s+origin+j)).card

/-- Every actually rough cofactor is an actually unshared site in the octave. -/
theorem rough_chain_le_unpartitioned {D d : ℕ}
    (hd : LambertDigits.Digits.Foundation.Pivot.InOctave D d) (K origin s : ℕ) :
    cofactorChainsCount D d K origin s ≤ unpartitionedChainsCount D d K origin s := by
  unfold cofactorChainsCount Roughness.roughProgressionCount unpartitionedChainsCount
  apply card_le_card
  intro j hj
  obtain ⟨hjK,hjr⟩ := mem_filter.mp hj
  apply mem_filter.mpr
  refine ⟨hjK,unpartitioned_of_rough hd ?_⟩
  apply (framework_rough_iff D _).mp
  simpa only [one_mul] using hjr

/-- The paper's lower-tail constant for actual unshared sites, not model sites. -/
theorem unpartitioned_chain_few_positions {D d : ℕ}
    (hd : LambertDigits.Digits.Foundation.Pivot.InOctave D d) (origin : ℕ) {K : ℕ} (hK : 0 < K) :
    (((range (frameworkModulus D)).filter fun s => (unpartitionedChainsCount D d K origin s : ℝ) <
      (3/5 : ℝ)*((K : ℝ)*Roughness.rho (frameworkPrimes D))).card : ℝ)/
      (frameworkModulus D : ℝ) ≤ 7/((K : ℝ)*Roughness.rho (frameworkPrimes D)) := by
  have hdpos : 0 < d := by have := hd.1; omega
  have hsub : (range (frameworkModulus D)).filter (fun s =>
      (unpartitionedChainsCount D d K origin s : ℝ) <
        (3/5 : ℝ)*((K : ℝ)*Roughness.rho (frameworkPrimes D))) ⊆
      (range (frameworkModulus D)).filter (fun s =>
      (cofactorChainsCount D d K origin s : ℝ) <
        (3/5 : ℝ)*((K : ℝ)*Roughness.rho (frameworkPrimes D))) := by
    intro s hs
    obtain ⟨hsQ,hsX⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨hsQ,lt_of_le_of_lt ?_ hsX⟩
    exact_mod_cast rough_chain_le_unpartitioned hd K origin s
  exact le_trans
    (div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub) (by positivity))
    (chain_actual_few_positions hdpos hd.2 origin hK)

/-- The corresponding no-unshared-site bound is 1/(Kρ). -/
theorem unpartitioned_chain_no_site {D d : ℕ}
    (hd : LambertDigits.Digits.Foundation.Pivot.InOctave D d) (origin : ℕ) {K : ℕ} (hK : 0 < K) :
    (((range (frameworkModulus D)).filter fun s => unpartitionedChainsCount D d K origin s = 0).card : ℝ)/
      (frameworkModulus D : ℝ) ≤ 1/((K : ℝ)*Roughness.rho (frameworkPrimes D)) := by
  have hdpos : 0 < d := by have := hd.1; omega
  have hsub : (range (frameworkModulus D)).filter (fun s =>
      unpartitionedChainsCount D d K origin s = 0) ⊆
      (range (frameworkModulus D)).filter (fun s =>
      cofactorChainsCount D d K origin s = 0) := by
    intro s hs
    obtain ⟨hsQ,hsX⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨hsQ,?_⟩
    have h := rough_chain_le_unpartitioned hd K origin s
    omega
  exact le_trans
    (div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub) (by positivity))
    (chain_actual_no_site hdpos hd.2 origin hK)

#print axioms chain_actual_expectation
#print axioms unpartitioned_chain_few_positions
#print axioms unpartitioned_chain_no_site

#print axioms chain_actual_no_site
#print axioms chain_actual_few_positions

end LambertDigits.Foundations.Entropy
end
end ExampleArithmetic_002

section ExampleArithmetic_003

/-!
# The actual first rough candidate in each complete example block

Blocks have length k+L0 and begin at H0. Each search uses exactly its last
L0 positions. A candidate is the first actual rough cofactor for the residue
s; no random model is used in this selection. The complete-block convention
is the half-open interval [H0,ell-L0), so its exact count is the natural quotient
(ell-L0-H0)/(k+L0). The last incomplete block is discarded explicitly.
-/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Foundations.Entropy

def suchStart (H0 k L0 b : ℕ) : ℕ := H0+b*(k+L0)+k

def roughSearchSites (D d H0 k L0 s b : ℕ) : Finset ℕ :=
  (range L0).filter fun t => Roughness.roughAt (frameworkPrimes D)
    (Roughness.ceilIndex d s+suchStart H0 k L0 b+t)

def firstRoughSite (D d H0 k L0 s b : ℕ) : ℕ :=
  suchStart H0 k L0 b +
    if h : (roughSearchSites D d H0 k L0 s b).Nonempty then
      (roughSearchSites D d H0 k L0 s b).min' h else 0

def candidateBlocks (D H0 k L0 B s : ℕ) : Finset (ℕ × ℕ) :=
  ((dilations D).product (range B)).filter fun db =>
    (roughSearchSites D db.1 H0 k L0 s db.2).Nonempty

def candidatesField (D H0 k L0 B s : ℕ) : Finset (ℕ × ℕ) :=
  (candidateBlocks D H0 k L0 B s).image fun db =>
    (db.1,firstRoughSite D db.1 H0 k L0 s db.2)

def fullBlocks (H0 k L0 ell : ℕ) : ℕ := (ell-L0-H0)/(k+L0)

theorem first_rough_site_in_search (D d H0 k s b : ℕ) {L0 : ℕ} (hL : 0 < L0) :
    suchStart H0 k L0 b ≤ firstRoughSite D d H0 k L0 s b ∧
      firstRoughSite D d H0 k L0 s b < suchStart H0 k L0 b+L0 := by
  unfold firstRoughSite
  split_ifs with h
  · have hm := (mem_filter.mp (min'_mem (roughSearchSites D d H0 k L0 s b) h)).1
    have ht := mem_range.mp hm
    omega
  · omega

/-- The selected position is genuinely rough whenever the search succeeded. -/
theorem first_rough_site_rough (D d H0 k L0 s b : ℕ)
    (h : (roughSearchSites D d H0 k L0 s b).Nonempty) :
    Roughness.roughAt (frameworkPrimes D)
      (Roughness.ceilIndex d s+firstRoughSite D d H0 k L0 s b) := by
  have hm := (mem_filter.mp (min'_mem (roughSearchSites D d H0 k L0 s b) h)).2
  simpa only [firstRoughSite, dif_pos h, Nat.add_assoc] using hm

/-- Minimum selection: no earlier offset in the search is rough. -/
theorem first_rough_site_first (D d H0 k L0 s b : ℕ)
    (h : (roughSearchSites D d H0 k L0 s b).Nonempty)
    {t : ℕ} (ht : t ∈ roughSearchSites D d H0 k L0 s b) :
    firstRoughSite D d H0 k L0 s b ≤ suchStart H0 k L0 b+t := by
  unfold firstRoughSite
  rw [dif_pos h]
  exact Nat.add_le_add_left (min'_le _ _ ht) _

/-- Distinct blocks force the exact separation required by the binary tower. -/
theorem first_rough_site_distance (D d H0 k s : ℕ) {L0 b c : ℕ}
    (hL : 0 < L0) (hbc : b < c) :
    firstRoughSite D d H0 k L0 s b+k < firstRoughSite D d H0 k L0 s c := by
  have hb := first_rough_site_in_search D d H0 k s b hL
  have hc := first_rough_site_in_search D d H0 k s c hL
  have hmul := Nat.mul_le_mul_right (k+L0) (Nat.succ_le_of_lt hbc)
  simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at hmul
  dsimp only [suchStart] at hb hc
  omega

theorem first_rough_site_injective (D d H0 k s : ℕ) {L0 : ℕ} (hL : 0 < L0) :
    Function.Injective (firstRoughSite D d H0 k L0 s) := by
  intro b c he
  rcases lt_trichotomy b c with h | h | h
  · have hh := first_rough_site_distance D d H0 k s hL h
    omega
  · exact h
  · have hh := first_rough_site_distance D d H0 k s hL h
    omega

theorem candidate_pair_injective (D H0 k s : ℕ) {L0 : ℕ} (hL : 0 < L0) :
    Function.Injective (fun db : ℕ × ℕ =>
      (db.1,firstRoughSite D db.1 H0 k L0 s db.2)) := by
  rintro ⟨d,b⟩ ⟨e,c⟩ he
  have hd : d = e := congrArg Prod.fst he
  subst e
  have hj := congrArg Prod.snd he
  exact congrArg (Prod.mk d) (first_rough_site_injective D d H0 k s hL hj)

theorem candidates_field_card (D H0 k B s : ℕ) {L0 : ℕ} (hL : 0 < L0) :
    (candidatesField D H0 k L0 B s).card = (candidateBlocks D H0 k L0 B s).card :=
  card_image_of_injective _ (candidate_pair_injective D H0 k s hL)

/-- Exact double-indicator form of the actual number of candidates. -/
theorem candidates_field_card_sum (D H0 k B s : ℕ) {L0 : ℕ} (hL : 0 < L0) :
    ((candidatesField D H0 k L0 B s).card : ℝ) =
      ∑ d ∈ dilations D, ∑ b ∈ range B,
        if (roughSearchSites D d H0 k L0 s b).Nonempty then (1 : ℝ) else 0 := by
  rw [candidates_field_card D H0 k B s hL]
  simp only [candidateBlocks, card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  exact Finset.sum_product _ _ _

/-- Failure in one fixed complete block is the actual no-rough-site event. -/
theorem candidates_block_failure {D d L0 : ℕ} (hd : 0 < d) (hdD : d ≤ D)
    (hL : 0 < L0) (H0 k b : ℕ) :
    (((range (frameworkModulus D)).filter fun s =>
      ¬(roughSearchSites D d H0 k L0 s b).Nonempty).card : ℝ)/(frameworkModulus D : ℝ) ≤
        1/((L0 : ℝ)*Roughness.rho (frameworkPrimes D)) := by
  have he (s : ℕ) : ¬(roughSearchSites D d H0 k L0 s b).Nonempty ↔
      cofactorChainsCount D d L0 (suchStart H0 k L0 b) s = 0 := by
    simp only [roughSearchSites, cofactorChainsCount, Roughness.roughProgressionCount,
      one_mul, not_nonempty_iff_eq_empty, card_eq_zero]
  simpa only [he] using
    chain_actual_no_site hd hdD (suchStart H0 k L0 b) hL

/-- A single block succeeds with its actual finite-source probability. -/
theorem candidates_block_success {D d L0 : ℕ} (hd : 0 < d) (hdD : d ≤ D)
    (hL : 0 < L0) (H0 k b : ℕ) :
    1-1/((L0 : ℝ)*Roughness.rho (frameworkPrimes D)) ≤
      (∑ s ∈ range (frameworkModulus D),
        if (roughSearchSites D d H0 k L0 s b).Nonempty then (1 : ℝ) else 0)/
        (frameworkModulus D : ℝ) := by
  have hfail := candidates_block_failure hd hdD hL H0 k b
  have hQr : (0 : ℝ) < frameworkModulus D := by exact_mod_cast framework_modulus_pos D
  have hpartition :
      (∑ s ∈ range (frameworkModulus D),
        if (roughSearchSites D d H0 k L0 s b).Nonempty then (1 : ℝ) else 0)+
      (((range (frameworkModulus D)).filter fun s =>
        ¬(roughSearchSites D d H0 k L0 s b).Nonempty).card : ℝ) = frameworkModulus D := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      ← sum_add_distrib]
    calc
      _ = ∑ _s ∈ range (frameworkModulus D), (1 : ℝ) := by
        apply sum_congr rfl
        intro s _
        split_ifs <;> norm_num
      _ = _ := by simp
  have he :
      (∑ s ∈ range (frameworkModulus D),
        if (roughSearchSites D d H0 k L0 s b).Nonempty then (1 : ℝ) else 0)/
        (frameworkModulus D : ℝ)+
      (((range (frameworkModulus D)).filter fun s =>
        ¬(roughSearchSites D d H0 k L0 s b).Nonempty).card : ℝ)/(frameworkModulus D : ℝ) = 1 := by
    rw [← add_div, hpartition, div_self hQr.ne']
  linarith

/-- The exact M times number-of-blocks candidate lower bound in class mean. -/
theorem candidates_field_expectation (D H0 k B : ℕ) {L0 : ℕ} (hL : 0 < L0) :
    ((dilations D).card : ℝ)*(B : ℝ)*
        (1-1/((L0 : ℝ)*Roughness.rho (frameworkPrimes D))) ≤
      (∑ s ∈ range (frameworkModulus D), ((candidatesField D H0 k L0 B s).card : ℝ))/
        (frameworkModulus D : ℝ) := by
  have hcard (s : ℕ) := candidates_field_card_sum D H0 k B s hL
  simp_rw [hcard]
  rw [sum_comm]
  simp_rw [sum_comm (s := range (frameworkModulus D)) (t := range B)]
  rw [sum_div]
  simp_rw [sum_div]
  calc
    _ = ∑ d ∈ dilations D, ∑ _b ∈ range B,
        (1-1/((L0 : ℝ)*Roughness.rho (frameworkPrimes D))) := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro d hd
      have hmem := mem_Ioc.mp hd
      have hdpos : 0 < d := by omega
      apply sum_le_sum
      intro b _
      simpa only [sum_div] using candidates_block_success hdpos hmem.2 hL H0 k b

theorem mem_candidates_field {D H0 k L0 B s d j : ℕ} :
    (d,j) ∈ candidatesField D H0 k L0 B s ↔
      d ∈ dilations D ∧ ∃ b < B,
        (roughSearchSites D d H0 k L0 s b).Nonempty ∧
        firstRoughSite D d H0 k L0 s b = j := by
  constructor
  · intro hj
    obtain ⟨⟨e,b⟩,hb,he⟩ := mem_image.mp hj
    have hed : e = d := congrArg Prod.fst he
    subst e
    have hej : firstRoughSite D d H0 k L0 s b = j := congrArg Prod.snd he
    obtain ⟨hpair,hrough⟩ := mem_filter.mp hb
    obtain ⟨hd,hb⟩ := mem_product.mp hpair
    exact ⟨hd,b,mem_range.mp hb,hrough,hej⟩
  · rintro ⟨hd,b,hb,hr,hej⟩
    apply mem_image.mpr
    refine ⟨(d,b),mem_filter.mpr ⟨mem_product.mpr ⟨hd,mem_range.mpr hb⟩,hr⟩,?_⟩
    exact congrArg (Prod.mk d) hej

/-- The quotient really counts complete blocks in the chosen half-open interval. -/
theorem full_blocks_fits (H0 k L0 ell : ℕ) (hH : H0+L0 ≤ ell) :
    H0+fullBlocks H0 k L0 ell*(k+L0)+L0 ≤ ell := by
  have h := Nat.div_mul_le_self (ell-L0-H0) (k+L0)
  unfold fullBlocks
  omega

/-- The candidate interval is inside the exact bounds used by the binary tower. -/
theorem candidates_field_positions {D H0 k L0 B s d j ell : ℕ}
    (hL : 0 < L0) (hfit : H0+B*(k+L0)+L0 ≤ ell)
    (hj : (d,j) ∈ candidatesField D H0 k L0 B s) :
    H0 ≤ j ∧ j+L0 ≤ ell := by
  obtain ⟨_,b,hb,_,hej⟩ := mem_candidates_field.mp hj
  have hbounds := first_rough_site_in_search D d H0 k s b hL
  have hmul := Nat.mul_le_mul_right (k+L0) (Nat.succ_le_of_lt hb)
  simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at hmul
  dsimp only [suchStart] at hbounds
  omega

/-- Sorted actual candidates in a row have the strict spacing j+k<t. -/
theorem candidates_field_distance {D H0 k L0 B s d j t : ℕ}
    (hL : 0 < L0) (hj : (d,j) ∈ candidatesField D H0 k L0 B s)
    (ht : (d,t) ∈ candidatesField D H0 k L0 B s) (hjt : j < t) : j+k < t := by
  obtain ⟨_,b,_,_,hb⟩ := mem_candidates_field.mp hj
  obtain ⟨_,c,_,_,hc⟩ := mem_candidates_field.mp ht
  rcases lt_trichotomy b c with h | h | h
  · have hh := first_rough_site_distance D d H0 k s hL h
    omega
  · subst c
    omega
  · have hh := first_rough_site_distance D d H0 k s hL h
    omega

/-- Every selected field position is genuinely unshared. -/
theorem candidates_field_unpartitioned {D H0 k L0 B s d j : ℕ}
    (hj : (d,j) ∈ candidatesField D H0 k L0 B s) :
    LambertDigits.Digits.Foundation.Pivot.InOctave D d ∧
      LambertDigits.Digits.Foundation.Pivot.IsUnshared D d (Roughness.ceilIndex d s+j) := by
  obtain ⟨⟨e,b⟩,hb,he⟩ := mem_image.mp hj
  have hed : e = d := congrArg Prod.fst he
  subst e
  have hej : firstRoughSite D d H0 k L0 s b = j := congrArg Prod.snd he
  obtain ⟨hpair,hrough⟩ := mem_filter.mp hb
  have hd := (mem_product.mp hpair).1
  have hmem := mem_Ioc.mp hd
  have hoct : LambertDigits.Digits.Foundation.Pivot.InOctave D d := ⟨by omega,hmem.2⟩
  refine ⟨hoct,unpartitioned_of_rough hoct ?_⟩
  apply (framework_rough_iff D _).mp
  rw [← hej]
  exact first_rough_site_rough D d H0 k L0 s b hrough
/-- Exact rounding bounds for the original residue, including s=0. -/
theorem ceil_cofactor_bounds {d : ℕ} (hd : 0 < d) (s : ℕ) :
    s ≤ d*Roughness.ceilIndex d s ∧ d*Roughness.ceilIndex d s < s+d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlo : (s : ℝ)/(d : ℝ) ≤ (Roughness.ceilIndex d s : ℝ) :=
    Nat.le_ceil ((s : ℝ)/(d : ℝ))
  have hhi : (Roughness.ceilIndex d s : ℝ) < (s : ℝ)/(d : ℝ)+1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hlo' := (div_le_iff₀ hdR).mp hlo
  have hhi' := mul_lt_mul_of_pos_right hhi hdR
  have he : ((s : ℝ)/(d : ℝ)+1)*(d : ℝ) = (s : ℝ)+d := by
    rw [add_mul, div_mul_cancel₀ _ hdR.ne', one_mul]
  rw [he] at hhi'
  constructor
  · have h : (s : ℝ) ≤ (d : ℝ)*(Roughness.ceilIndex d s : ℝ) := by
      simpa only [mul_comm] using hlo'
    exact_mod_cast h
  · have h : (d : ℝ)*(Roughness.ceilIndex d s : ℝ) < (s : ℝ)+d := by
      simpa only [mul_comm] using hhi'
    exact_mod_cast h

def candidatesSite (d s j : ℕ) : ℕ := d*(Roughness.ceilIndex d s+j)
def candidatesOffset (d s j : ℕ) : ℕ := candidatesSite d s j-s

theorem candidates_site_covers {d : ℕ} (hd : 0 < d) (s j : ℕ) :
    s ≤ candidatesSite d s j := by
  have h := (ceil_cofactor_bounds hd s).1
  unfold candidatesSite
  rw [Nat.mul_add]
  omega

theorem candidates_offset_add {d : ℕ} (hd : 0 < d) (s j : ℕ) :
    s+candidatesOffset d s j = candidatesSite d s j := by
  have h := candidates_site_covers hd s j
  unfold candidatesOffset
  omega

/-- This is the original offset t_d+d*j, with 0≤t_d<d. -/
theorem candidates_offset_lt {d : ℕ} (hd : 0 < d) (s j : ℕ) :
    candidatesOffset d s j < d*(j+1) := by
  have h := ceil_cofactor_bounds hd s
  unfold candidatesOffset candidatesSite
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  omega

theorem candidates_offset_step {d : ℕ} (hd : 0 < d) (s j : ℕ) :
    candidatesOffset d s j = candidatesOffset d s 0+d*j := by
  have h := (ceil_cofactor_bounds hd s).1
  unfold candidatesOffset candidatesSite
  simp only [Nat.add_zero,Nat.mul_add]
  omega

/-- The offset attached to a residue is literally the offset at every source
integer in that progression, including the ceiling convention. -/
theorem candidates_offset_mod_eq {d n s : ℕ} (hd : 0 < d) (hns : Nat.ModEq d n s)
    (j : ℕ) : candidatesOffset d n j = candidatesOffset d s j := by
  have hn : Nat.ModEq d (n+candidatesOffset d n 0) 0 := by
    rw [candidates_offset_add hd]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have hs : Nat.ModEq d (s+candidatesOffset d s 0) 0 := by
    rw [candidates_offset_add hd]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have ht := hns.add_left_cancel (hn.trans hs.symm)
  have htn : candidatesOffset d n 0 < d := by
    simpa only [Nat.zero_add,Nat.mul_one] using candidates_offset_lt hd n 0
  have hts : candidatesOffset d s 0 < d := by
    simpa only [Nat.zero_add,Nat.mul_one] using candidates_offset_lt hd s 0
  have he := ht.eq_of_lt_of_lt htn hts
  rw [candidates_offset_step hd n j,candidates_offset_step hd s j,he]

/-- The model offset and the true dilated digit position name the same integer. -/
theorem candidates_offset_source_identity {D d n s : ℕ} (hd : 0 < d) (hdD : d ≤ D)
    (hns : Nat.ModEq (frameworkModulus D) n s) (j : ℕ) :
    n+candidatesOffset d s j = d*(Roughness.ceilIndex d n+j) := by
  have hdQ : d ∣ frameworkModulus D :=
    dvd_mul_of_dvd_left (LambertDigits.Arithmetic.Model.dvd_divisor_modulus (mem_Icc.mpr ⟨hd,hdD⟩)) _
  rw [← candidates_offset_mod_eq hd (hns.of_dvd hdQ) j]
  exact candidates_offset_add hd n j

/-- A retained candidate is rough and unshared at every actual source in the
class; its small-prime correction vanishes there exactly. -/
theorem candidates_field_at_source {D H0 k L0 B n s d j : ℕ}
    (hj : (d,j) ∈ candidatesField D H0 k L0 B s)
    (hns : Nat.ModEq (frameworkModulus D) n s) :
    isRough D (Roughness.ceilIndex d n+j) ∧
      LambertDigits.Digits.Foundation.Pivot.IsUnshared D d (Roughness.ceilIndex d n+j) ∧
      smallCount D (Roughness.ceilIndex d n+j) = 0 := by
  have hoct := (candidates_field_unpartitioned hj).1
  have hd : 0 < d := by have := hoct.1; omega
  obtain ⟨_,b,_,hrough,hpos⟩ := mem_candidates_field.mp hj
  have hx : isRough D (Roughness.ceilIndex d s+j) := by
    apply (framework_rough_iff D _).mp
    rw [← hpos]
    exact first_rough_site_rough D d H0 k L0 s b hrough
  have hactual := unpartitioned_at_actual_source hoct hx hns
    (candidates_offset_source_identity hd hoct.2 hns j)
    (candidates_offset_add hd s j)
  exact ⟨hactual.2.1,unpartitioned_of_rough hoct hactual.2.1,hactual.2.2⟩

#print axioms candidates_offset_source_identity
#print axioms candidates_field_at_source

/-- Unshared sites make the actual model-offset map injective across all rows. -/
theorem candidates_offset_inj_on (D H0 k L0 B s : ℕ) :
    Set.InjOn (fun dj : ℕ × ℕ => candidatesOffset dj.1 s dj.2)
      (↑(candidatesField D H0 k L0 B s) : Set (ℕ × ℕ)) := by
  rintro ⟨d,j⟩ hdj ⟨e,t⟩ het heq
  obtain ⟨hoctd,hu⟩ := candidates_field_unpartitioned hdj
  obtain ⟨hocte,_⟩ := candidates_field_unpartitioned het
  have hd : 0 < d := by have := hoctd.1; omega
  have he : 0 < e := by have := hocte.1; omega
  have hsite : candidatesSite d s j = candidatesSite e s t := by
    rw [← candidates_offset_add hd s j, ← candidates_offset_add he s t]
    exact congrArg (fun x => s+x) heq
  have hde : d = e := by
    by_contra hde
    apply hu e hocte (fun hed => hde hed.symm)
    change e ∣ candidatesSite d s j
    rw [hsite]
    exact dvd_mul_right _ _
  subst e
  have hjt : j = t := by
    have h := Nat.eq_of_mul_eq_mul_left hd hsite
    omega
  exact congrArg (Prod.mk d) hjt

def candidatesOffsets (D H0 k L0 B s : ℕ) : Finset ℕ :=
  (candidatesField D H0 k L0 B s).image fun dj => candidatesOffset dj.1 s dj.2

theorem candidates_offsets_card (D H0 k L0 B s : ℕ) :
    (candidatesOffsets D H0 k L0 B s).card = (candidatesField D H0 k L0 B s).card :=
  card_image_iff.mpr (candidates_offset_inj_on D H0 k L0 B s)

/-- No row collision is hidden when candidate count is passed to the model field. -/
theorem candidates_offsets_expectation (D H0 k B : ℕ) {L0 : ℕ} (hL : 0 < L0) :
    ((dilations D).card : ℝ)*(B : ℝ)*
        (1-1/((L0 : ℝ)*Roughness.rho (frameworkPrimes D))) ≤
      (∑ s : Fin (frameworkModulus D), ((candidatesOffsets D H0 k L0 B s.val).card : ℝ))/
        (frameworkModulus D : ℝ) := by
  simp_rw [candidates_offsets_card]
  rw [Fin.sum_univ_eq_sum_range
    (fun s => ((candidatesField D H0 k L0 B s).card : ℝ))]
  exact candidates_field_expectation D H0 k B hL

theorem candidates_offset_lt_window {D H0 k L0 B s d j ell : ℕ}
    (hL : 0 < L0) (hfit : H0+B*(k+L0)+L0 ≤ ell)
    (hj : (d,j) ∈ candidatesField D H0 k L0 B s) :
    candidatesOffset d s j < D*(ell+1) := by
  have hoct := (candidates_field_unpartitioned hj).1
  have hd : 0 < d := by have := hoct.1; omega
  have hpos := candidates_field_positions hL hfit hj
  exact (candidates_offset_lt hd s j).trans_le
    (Nat.mul_le_mul hoct.2 (by omega))

/-- Candidate coordinates in the original finite offset alphabet Fin C. -/
def candidatesModelIndex {D H0 k L0 B s ell C : ℕ}
    (hL : 0 < L0) (hfit : H0+B*(k+L0)+L0 ≤ ell) (hC : D*(ell+1) ≤ C)
    (dj : ↥(candidatesField D H0 k L0 B s)) : Fin C :=
  ⟨candidatesOffset dj.val.1 s dj.val.2,
    lt_of_lt_of_le (candidates_offset_lt_window hL hfit dj.property) hC⟩

theorem candidates_model_index_injective {D H0 k L0 B s ell C : ℕ}
    (hL : 0 < L0) (hfit : H0+B*(k+L0)+L0 ≤ ell) (hC : D*(ell+1) ≤ C) :
    Function.Injective (candidatesModelIndex (s := s) hL hfit hC) := by
  intro a b h
  apply Subtype.ext
  exact (candidates_offset_inj_on D H0 k L0 B s) a.property b.property (congrArg Fin.val h)

/-- A genuine unshared candidate cannot occur anywhere in another row;
in its own row the offset determines the original position uniquely. -/
theorem candidates_offset_unique_against_row {D H0 k L0 B s e j d u : ℕ}
    (hj : (e,j) ∈ candidatesField D H0 k L0 B s)
    (hd : LambertDigits.Digits.Foundation.Pivot.InOctave D d)
    (heq : candidatesOffset d s u = candidatesOffset e s j) : e = d ∧ j = u := by
  obtain ⟨he,hu⟩ := candidates_field_unpartitioned hj
  have he0 : 0 < e := by have := he.1; omega
  have hd0 : 0 < d := by have := hd.1; omega
  have hsite : candidatesSite d s u = candidatesSite e s j := by
    rw [← candidates_offset_add hd0,← candidates_offset_add he0]
    exact congrArg (fun x => s+x) heq
  have hed : e = d := by
    by_contra hne
    apply hu d hd (fun hde => hne hde.symm)
    change d ∣ candidatesSite e s j
    rw [← hsite]
    exact dvd_mul_right _ _
  subst d
  have hpos : u = j := by
    have h := Nat.eq_of_mul_eq_mul_left he0 hsite
    omega
  exact ⟨rfl,hpos.symm⟩

/-- The actual read matrix, before any specialization of its numerical weights. -/
def candidatesReadCoeff (w : ℕ → ℝ) (L d s t : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 L, if candidatesOffset d s j = t then w j else 0

/-- On an unshared candidate the actual read matrix is exactly a one-row,
one-position coefficient. In particular w(j)=2^(-j) gives the Tower interface. -/
theorem candidates_read_coeff_at_candidate {D H0 k L0 B s e j d L : ℕ}
    (w : ℕ → ℝ) (hj : (e,j) ∈ candidatesField D H0 k L0 B s)
    (hd : LambertDigits.Digits.Foundation.Pivot.InOctave D d) (hj0 : 0 < j) (hjL : j ≤ L) :
    candidatesReadCoeff w L d s (candidatesOffset e s j) =
      if e = d then w j else 0 := by
  unfold candidatesReadCoeff
  by_cases he : e = d
  · subst e
    rw [if_pos rfl]
    calc
      _ = if candidatesOffset d s j = candidatesOffset d s j then w j else 0 := by
        apply sum_eq_single j
        · intro u _ hu
          apply if_neg
          intro hoff
          have hpos := (candidates_offset_unique_against_row hj hd hoff).2
          exact hu hpos.symm
        · intro hnot
          exact False.elim (hnot (mem_Ioc.mpr ⟨hj0,hjL⟩))
      _ = w j := if_pos rfl
  · rw [if_neg he]
    apply sum_eq_zero
    intro u _
    apply if_neg
    intro hoff
    exact he (candidates_offset_unique_against_row hj hd hoff).1

#print axioms candidates_offset_unique_against_row
#print axioms candidates_read_coeff_at_candidate

/-- The same actual field, indexed by the finite subtype of dilations. -/
def candidatesRowsField (D H0 k L0 B s : ℕ) :
    Finset ((↥(dilations D)) × ℕ) :=
  (candidatesField D H0 k L0 B s).attach.image fun dj =>
    (⟨dj.val.1,(mem_candidates_field.mp dj.property).1⟩,dj.val.2)

theorem mem_candidates_rows_field {D H0 k L0 B s j : ℕ} {d : ↥(dilations D)} :
    (d,j) ∈ candidatesRowsField D H0 k L0 B s ↔
      (d.val,j) ∈ candidatesField D H0 k L0 B s := by
  constructor
  · intro h
    obtain ⟨a,_,ha⟩ := mem_image.mp h
    have he := congrArg (fun dj : (↥(dilations D)) × ℕ => (dj.1.val,dj.2)) ha
    exact he ▸ a.property
  · intro h
    refine mem_image.mpr ⟨⟨(d.val,j),h⟩,mem_attach _ _,?_⟩
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl

theorem candidates_rows_forget_injective (D : ℕ) :
    Function.Injective (fun dj : (↥(dilations D)) × ℕ => (dj.1.val,dj.2)) := by
  intro a b h
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg Prod.fst h
  · exact congrArg (fun p : ℕ × ℕ => p.2) h

theorem candidates_rows_field_card (D H0 k L0 B s : ℕ) :
    (candidatesRowsField D H0 k L0 B s).card =
      (candidatesField D H0 k L0 B s).card := by
  have he : (candidatesRowsField D H0 k L0 B s).image
      (fun dj : (↥(dilations D)) × ℕ => (dj.1.val,dj.2)) =
      candidatesField D H0 k L0 B s := by
    ext dj
    constructor
    · intro h
      obtain ⟨a,ha,he⟩ := mem_image.mp h
      rw [← he]
      exact mem_candidates_rows_field.mp ha
    · intro h
      have hd := (mem_candidates_field.mp h).1
      exact mem_image.mpr ⟨(⟨dj.1,hd⟩,dj.2),mem_candidates_rows_field.mpr h,rfl⟩
  rw [← he,card_image_of_injective _ (candidates_rows_forget_injective D)]

/-- A total original model index. Its fallback is never used on the candidate field. -/
def candidatesOffsetFin {D C : ℕ} (hC : 0 < C) (s : ℕ)
    (dj : (↥(dilations D)) × ℕ) : Fin C :=
  if h : candidatesOffset dj.1.val s dj.2 < C then
    ⟨candidatesOffset dj.1.val s dj.2,h⟩ else ⟨0,hC⟩

theorem candidates_offset_fin_value {D H0 k L0 B s ell C : ℕ}
    (hL : 0 < L0) (hfit : H0+B*(k+L0)+L0 ≤ ell)
    (hC0 : 0 < C) (hC : D*(ell+1) ≤ C)
    {dj : (↥(dilations D)) × ℕ}
    (hj : dj ∈ candidatesRowsField D H0 k L0 B s) :
    (candidatesOffsetFin hC0 s dj).val = candidatesOffset dj.1.val s dj.2 := by
  have hb := (candidates_offset_lt_window hL hfit
    (mem_candidates_rows_field.mp hj)).trans_le hC
  simp only [candidatesOffsetFin,dif_pos hb]

theorem candidates_offset_fin_inj_on {D H0 k L0 B s ell C : ℕ}
    (hL : 0 < L0) (hfit : H0+B*(k+L0)+L0 ≤ ell)
    (hC0 : 0 < C) (hC : D*(ell+1) ≤ C) :
    Set.InjOn (candidatesOffsetFin (D := D) hC0 s)
      (↑(candidatesRowsField D H0 k L0 B s) : Set ((↥(dilations D)) × ℕ)) := by
  intro a ha b hb he
  have hv := congrArg Fin.val he
  rw [candidates_offset_fin_value hL hfit hC0 hC ha,
    candidates_offset_fin_value hL hfit hC0 hC hb] at hv
  apply candidates_rows_forget_injective D
  exact candidates_offset_inj_on D H0 k L0 B s
    (mem_candidates_rows_field.mp ha) (mem_candidates_rows_field.mp hb) hv

/-- The genuine finite model candidate set, with no duplicate offset coordinates. -/
def candidatesModelField {D C : ℕ} (hC : 0 < C) (H0 k L0 B s : ℕ) : Finset (Fin C) :=
  (candidatesRowsField D H0 k L0 B s).image (candidatesOffsetFin hC s)

theorem candidates_model_field_card {D H0 k L0 B s ell C : ℕ}
    (hL : 0 < L0) (hfit : H0+B*(k+L0)+L0 ≤ ell)
    (hC0 : 0 < C) (hC : D*(ell+1) ≤ C) :
    (candidatesModelField (D := D) hC0 H0 k L0 B s).card =
      (candidatesField D H0 k L0 B s).card := by
  rw [candidatesModelField,
    card_image_iff.mpr (candidates_offset_fin_inj_on hL hfit hC0 hC),
    candidates_rows_field_card]

#print axioms candidates_rows_field_card
#print axioms candidates_offset_fin_inj_on
#print axioms candidates_model_field_card

/-- Retained positions in one row, with no hidden ordering or multiplicity. -/
def retainedRowsPositions {A I : Type*} [DecidableEq A]
    (P : Finset (A × ℕ)) (offset : A × ℕ → I) (e : I → Option ℕ) (d : A) : Finset ℕ :=
  (P.filter fun dj => dj.1 = d ∧ e (offset dj) = none).image Prod.snd

/-- The exact increasing row itinerary used in the product-fiber theorem. -/
def retainedRowsList {A I : Type*} [DecidableEq A]
    (P : Finset (A × ℕ)) (offset : A × ℕ → I) (e : I → Option ℕ) (d : A) : List ℕ :=
  (retainedRowsPositions P offset e d).sort (· ≤ ·)

theorem mem_retained_rows_list {A I : Type*} [DecidableEq A]
    (P : Finset (A × ℕ)) (offset : A × ℕ → I) (e : I → Option ℕ) (d : A) (j : ℕ) :
    j ∈ retainedRowsList P offset e d ↔ (d,j) ∈ P ∧ e (offset (d,j)) = none := by
  unfold retainedRowsList
  rw [Finset.mem_sort]
  constructor
  · intro h
    obtain ⟨⟨d',j'⟩,hmem,heq⟩ := mem_image.mp h
    obtain ⟨hp,hd,hnone⟩ := mem_filter.mp hmem
    dsimp only [Prod.fst,Prod.snd] at hd heq
    subst d'
    subst j'
    exact ⟨hp,hnone⟩
  · rintro ⟨hp,he⟩
    exact mem_image.mpr ⟨(d,j),mem_filter.mpr ⟨hp,rfl,he⟩,rfl⟩

theorem retained_rows_list_nodup {A I : Type*} [DecidableEq A]
    (P : Finset (A × ℕ)) (offset : A × ℕ → I) (e : I → Option ℕ) (d : A) :
    (retainedRowsList P offset e d).Nodup :=
  (retainedRowsPositions P offset e d).sort_nodup (· ≤ ·)

/-- Sorting retains the quantitative separation of the original candidate field. -/
theorem retained_rows_list_distance {A I : Type*} [DecidableEq A]
    (P : Finset (A × ℕ)) (offset : A × ℕ → I) (e : I → Option ℕ) (k : ℕ)
    (hsep : ∀ d j t, (d,j) ∈ P → (d,t) ∈ P → j < t → j+k < t) (d : A) :
    (retainedRowsList P offset e d).Pairwise (fun j t => j+k < t) := by
  apply List.pairwise_iff_get.mpr
  intro i j hij
  have hi := ((mem_retained_rows_list P offset e d _).mp
    (List.get_mem (retainedRowsList P offset e d) i)).1
  have hj := ((mem_retained_rows_list P offset e d _).mp
    (List.get_mem (retainedRowsList P offset e d) j)).1
  have hlt : (retainedRowsList P offset e d).get i <
      (retainedRowsList P offset e d).get j :=
    (retainedRowsPositions P offset e d).sortedLT_sort.strictMono_get hij
  exact hsep d _ _ hi hj hlt

/-- Any genuine field-position bounds pass unchanged to the retained itinerary. -/
theorem retained_rows_list_positions {A I : Type*} [DecidableEq A]
    (P : Finset (A × ℕ)) (offset : A × ℕ → I) (e : I → Option ℕ)
    (H0 L0 ell : ℕ)
    (hpos : ∀ d j, (d,j) ∈ P → H0 ≤ j ∧ j+L0 ≤ ell)
    {d : A} {j : ℕ} (hj : j ∈ retainedRowsList P offset e d) :
    H0 ≤ j ∧ j+L0 ≤ ell :=
  hpos d j ((mem_retained_rows_list P offset e d j).mp hj).1

#print axioms mem_retained_rows_list
#print axioms retained_rows_list_nodup
#print axioms retained_rows_list_distance
#print axioms retained_rows_list_positions

#print axioms candidates_offset_inj_on
#print axioms candidates_offsets_expectation
#print axioms candidates_model_index_injective

#print axioms candidates_field_positions
#print axioms candidates_field_distance
#print axioms first_rough_site_distance
#print axioms candidates_field_card_sum
#print axioms candidates_block_failure
#print axioms candidates_field_expectation
#print axioms candidates_field_unpartitioned

end LambertDigits.Foundations.Entropy
end
end ExampleArithmetic_003

section ExampleArithmetic_004

/-! # The literal parameters of the binary example

The four common scales are exactly the existing definitions.
The boundary H0 and pivot lengths are the values.
The prime window uses the paper's strict real lower bound;
it is not silently identified with the window, whose rounding
convention differs at one point.
-/

noncomputable section
open Finset Real Filter
open scoped Classical Topology

namespace LambertDigits.Foundations.Entropy.ExampleParameters

abbrev lambda := LambertDigits.Arithmetic.Model.PaperParameter.lambda
abbrev nu := LambertDigits.Arithmetic.Model.PaperParameter.nu
abbrev D := LambertDigits.Arithmetic.Model.PaperParameter.D
abbrev N := LambertDigits.Arithmetic.Model.PaperParameter.N
abbrev ell := LambertDigits.Arithmetic.Model.PaperParameter.ell

def H0 (Y : ℝ) : ℕ := ⌈4 * lambda Y / log 2⌉₊
def L0 (Y : ℝ) : ℕ := ⌈nu Y ^ (9 / 10 : ℝ)⌉₊
def k (Y μ : ℝ) : ℕ := ⌈logb 2 (nu Y * sqrt μ)⌉₊ + L0 Y

def primeWindowSet (Y : ℝ) : Finset ℕ :=
  (range (⌊(N Y) ^ ((lambda Y ^ 4)⁻¹)⌋₊ + 1)).filter
    (fun p => p.Prime ∧ lambda Y ^ 12 < (p : ℝ))

def mu (Y : ℝ) : ℝ := ∑ p ∈ primeWindowSet Y, (p : ℝ)⁻¹

def offsetField (Y : ℝ) : Finset ℕ := range (D Y * (ell Y + H0 Y + 1) + 1)

theorem lambda_tendsto : Tendsto lambda atTop atTop :=
  LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto

theorem nu_tendsto : Tendsto nu atTop atTop :=
  LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto

theorem D_tendsto : Tendsto D atTop atTop := LambertDigits.Arithmetic.Model.PaperParameter.D_tendsto

theorem ell_tendsto : Tendsto ell atTop atTop := LambertDigits.Arithmetic.Model.PaperParameter.ell_tendsto

theorem N_tendsto : Tendsto N atTop atTop := LambertDigits.Arithmetic.Model.PaperParameter.N_tendsto

theorem H0_div_lambda_tendsto :
    Tendsto (fun Y => (H0 Y : ℝ) / lambda Y) atTop (𝓝 (4 / log 2)) := by
  have h := (tendsto_nat_ceil_mul_div_atTop
    (by positivity : (0 : ℝ) ≤ 4 / log 2)).comp lambda_tendsto
  convert h using 1
  funext Y
  congr 2
  unfold H0
  congr 2
  ring

theorem H0_div_ell_tendsto :
    Tendsto (fun Y => (H0 Y : ℝ) / ell Y) atTop (𝓝 0) := by
  have h := (H0_div_lambda_tendsto.mul
    (tendsto_inv_atTop_zero.comp lambda_tendsto)).div
    LambertDigits.Arithmetic.Model.PaperParameter.ell_div_lambda_sq_tendsto (by norm_num : (1 : ℝ) ≠ 0)
  simp only [mul_zero, zero_div] at h
  apply h.congr'
  filter_upwards [lambda_tendsto.eventually_gt_atTop 0,
    ell_tendsto.eventually_ge_atTop 1] with Y hl he
  have he0 : (ell Y : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt he)
  change ((H0 Y : ℝ) / lambda Y * (lambda Y)⁻¹) /
    ((ell Y : ℝ) / lambda Y ^ 2) = (H0 Y : ℝ) / ell Y
  field_simp

theorem L0_tendsto : Tendsto L0 atTop atTop :=
  tendsto_nat_ceil_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp nu_tendsto)

theorem lambda_div_log_tendsto :
    Tendsto (fun Y => lambda Y / log Y) atTop (𝓝 0) := by
  simpa only [lambda, LambertDigits.Arithmetic.Model.PaperParameter.lambda, Function.comp_def,
    one_mul, add_zero, pow_one] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      Real.tendsto_log_atTop

theorem lambda_sq_div_Y_tendsto :
    Tendsto (fun Y => lambda Y ^ 2 / Y) atTop (𝓝 0) := by
  have hlog : Tendsto (fun Y : ℝ => log Y ^ 2 / Y) atTop (𝓝 0) := by
    simpa only [one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have h := (lambda_div_log_tendsto.pow 2).mul hlog
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] at h
  apply h.congr'
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with Y hY
  field_simp

/-- The actual rounded word length is o(Y). -/
theorem ell_div_Y_tendsto :
    Tendsto (fun Y => (ell Y : ℝ) / Y) atTop (𝓝 0) := by
  have h := LambertDigits.Arithmetic.Model.PaperParameter.ell_div_lambda_sq_tendsto.mul
    lambda_sq_div_Y_tendsto
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [lambda_tendsto.eventually_gt_atTop 0] with Y hY
  field_simp

theorem offset_field_card (Y : ℝ) :
    (offsetField Y).card = D Y * (ell Y + H0 Y + 1) + 1 := by
  simp only [offsetField, card_range]

theorem mu_nonneg (Y : ℝ) : 0 ≤ mu Y := by
  unfold mu
  positivity

#print axioms H0_div_ell_tendsto
#print axioms L0_tendsto
#print axioms ell_div_Y_tendsto

end LambertDigits.Foundations.Entropy.ExampleParameters
end
end ExampleArithmetic_004

section ExampleArithmetic_005

/-!
# The vanishing roughness exception in the binary example

Mertens II suffices: for p at least three, log(1-1/p) is bounded below
by -3/(2p). The single prime two costs a fixed constant.
When log D is at most sqrt nu, rho is at least a constant times
nu^(-3/4). The candidate length ceil(nu^(9/10)) dominates this loss.
No Mertens III theorem is assumed.
-/

noncomputable section
open Finset Real Filter
open scoped Classical Topology

namespace LambertDigits.Foundations.Entropy

private theorem log_rough_factor_ge {p : ℕ} (hp : p.Prime) :
    -(3 / 2 : ℝ) / p - (if p = 2 then (1 : ℝ) else 0) ≤
      log (1 - 1 / (p : ℝ)) := by
  by_cases hp2 : p = 2
  · subst p
    have h := one_sub_inv_le_log_of_pos
      (by norm_num : (0 : ℝ) < 1 - 1 / 2)
    norm_num at h ⊢
    linarith
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have hp0 : (0 : ℝ) < p := by linarith
    have hpm : 0 < (p : ℝ) - 1 := by linarith
    have heq : (1 : ℝ) - 1 / p = ((p : ℝ) - 1) / p := by
      field_simp [hp0.ne']
      <;> ring
    have hlog := one_sub_inv_le_log_of_pos (div_pos hpm hp0)
    rw [inv_div] at hlog
    have hident : (1 : ℝ) - (p : ℝ) / ((p : ℝ) - 1) =
        -(1 / ((p : ℝ) - 1)) := by
      field_simp [hpm.ne']
      <;> ring
    rw [hident] at hlog
    have hfrac : 1 / ((p : ℝ) - 1) ≤ (3 / 2 : ℝ) / p := by
      apply (div_le_div_iff₀ hpm hp0).mpr
      nlinarith
    simp only [hp2, if_false, sub_zero, heq]
    rw [neg_div]
    exact (neg_le_neg hfrac).trans hlog

/-- A lower bound for every finite prime Euler product, with the exceptional
prime two paid by a constant independent of the prime set. -/
theorem log_rho_ge_reciprocal (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    -1 - (3 / 2 : ℝ) * (∑ p ∈ P, 1 / (p : ℝ)) ≤ log (Roughness.rho P) := by
  have hlocal := sum_le_sum (s := P) (fun p hp => log_rough_factor_ge (hP p hp))
  have htwo : (∑ p ∈ P, if p = 2 then (1 : ℝ) else 0) ≤ 1 := by
    simp only [sum_ite_eq']
    split_ifs <;> norm_num
  have hprod : log (Roughness.rho P) = ∑ p ∈ P, log (1 - 1 / (p : ℝ)) := by
    unfold Roughness.rho
    apply log_prod
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (hP p hp).one_lt
    exact (sub_pos.mpr ((div_lt_one hp0).mpr hp1)).ne'
  rw [hprod]
  have hsum : (∑ p ∈ P, -(3 / 2 : ℝ) / p) =
      -(3 / 2 : ℝ) * (∑ p ∈ P, 1 / (p : ℝ)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    ring
  rw [sum_sub_distrib, hsum] at hlocal
  linarith

/-- The actual small-prime set has the usual finite-cutoff reciprocal mass. -/
theorem framework_reciprocal_mass (D : ℕ) :
    (∑ p ∈ frameworkPrimes D, 1 / (p : ℝ)) =
      LambertDigits.Averages.primeReciprocalMass (D : ℝ) := by
  rw [LambertDigits.Averages.primeReciprocalMass_eq_sum, Nat.floor_natCast]
  rfl

/-- The only analytic prime input is the already proved upper half of
Mertens II. -/
theorem log_rho_framework_ge (D : ℕ) (hD : 3 ≤ D) :
    -1 - (3 / 2 : ℝ) *
        (log (log (D : ℝ)) + LambertDigits.Averages.logMertensConstant) ≤
      log (Roughness.rho (frameworkPrimes D)) := by
  have h := log_rho_ge_reciprocal (frameworkPrimes D) (framework_primes_prime D)
  rw [framework_reciprocal_mass] at h
  have hm := LambertDigits.Averages.bandMertensConstants_spec.2.2.2
    (D : ℝ) (by exact_mod_cast hD)
  linarith

namespace ExampleParameters

/-- A pointwise lower bound on the logarithm of the expected rough-site
count in a complete candidate stretch. -/
theorem log_L0_rho_ge (Y : ℝ) (hnu : 0 < nu Y) (hD : 3 ≤ D Y) :
    (3 / 20 : ℝ) * log (nu Y) -
        (1 + (3 / 2 : ℝ) * LambertDigits.Averages.logMertensConstant) ≤
      log ((L0 Y : ℝ) * Roughness.rho (frameworkPrimes (D Y))) := by
  have hD0 : (0 : ℝ) < D Y := by exact_mod_cast (show 0 < D Y by omega)
  have hD1 : (1 : ℝ) < D Y := by exact_mod_cast (show 1 < D Y by omega)
  have hfloor : (D Y : ℝ) ≤ exp (sqrt (nu Y)) := by
    exact Nat.floor_le (exp_pos _).le
  have hlogD : log (D Y : ℝ) ≤ sqrt (nu Y) := by
    have h := log_le_log hD0 hfloor
    simpa only [log_exp] using h
  have hloglogD : log (log (D Y : ℝ)) ≤ log (nu Y) / 2 := by
    have h := log_le_log (log_pos hD1) hlogD
    simpa only [log_sqrt hnu.le] using h
  have hpow : 0 < nu Y ^ (9 / 10 : ℝ) := rpow_pos_of_pos hnu _
  have hceil : nu Y ^ (9 / 10 : ℝ) ≤ (L0 Y : ℝ) := Nat.le_ceil _
  have hL : 0 < (L0 Y : ℝ) := hpow.trans_le hceil
  have hlogL : (9 / 10 : ℝ) * log (nu Y) ≤ log (L0 Y : ℝ) := by
    have h := log_le_log hpow hceil
    simpa only [log_rpow hnu] using h
  have hrho := log_rho_framework_ge (D Y) hD
  have hrhop := Roughness.rho_pos (frameworkPrimes (D Y)) (framework_primes_prime (D Y))
  rw [log_mul hL.ne' hrhop.ne']
  linarith

/-- The expected number of rough candidate sites tends to infinity. -/
theorem L0_mul_rho_tendsto :
    Tendsto (fun Y => (L0 Y : ℝ) * Roughness.rho (frameworkPrimes (D Y)))
      atTop atTop := by
  let C : ℝ := 1 + (3 / 2 : ℝ) * LambertDigits.Averages.logMertensConstant
  have hlog : Tendsto (fun Y => (3 / 20 : ℝ) * log (nu Y) - C) atTop atTop := by
    simpa only [sub_eq_add_neg, Function.comp_def] using tendsto_atTop_add_const_right atTop (-C)
      ((Real.tendsto_log_atTop.comp nu_tendsto).const_mul_atTop
        (by norm_num : (0 : ℝ) < 3 / 20))
  have hexp := Real.tendsto_exp_atTop.comp hlog
  apply tendsto_atTop_mono' atTop ?_ hexp
  filter_upwards [nu_tendsto.eventually_gt_atTop 0,
    D_tendsto.eventually_ge_atTop 3] with Y hnu hD
  have h := log_L0_rho_ge Y hnu hD
  have hL : 0 < (L0 Y : ℝ) :=
    (rpow_pos_of_pos hnu (9 / 10 : ℝ)).trans_le (Nat.le_ceil _)
  have hrho := Roughness.rho_pos (frameworkPrimes (D Y)) (framework_primes_prime (D Y))
  simpa only [Function.comp_apply, exp_log (mul_pos hL hrho)] using exp_le_exp.mpr h

/-- The actual upper bound for the chance of an empty candidate stretch
vanishes for the literal rounded parameters.
-/
theorem roughness_exception_tendsto :
    Tendsto (fun Y => 1 / ((L0 Y : ℝ) * Roughness.rho (frameworkPrimes (D Y))))
      atTop (𝓝 0) := by
  simpa only [one_div, Function.comp_def] using
    tendsto_inv_atTop_zero.comp L0_mul_rho_tendsto

end ExampleParameters
end LambertDigits.Foundations.Entropy

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.log_rho_framework_ge
#print axioms LambertDigits.Foundations.Entropy.log_rho_framework_ge
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.ExampleParameters.roughness_exception_tendsto
#print axioms LambertDigits.Foundations.Entropy.ExampleParameters.roughness_exception_tendsto
end
end ExampleArithmetic_005

section ExampleArithmetic_006

/-! # A deterministic tail bound for the worked omega example

The elementary prime-factor proof is adapted from supplied LambertDigits.Arithmetic.Model/Multiple.lean.
The actual infinite tail, rather than a model tail, is bounded by a logarithmic
quantity times 2^(-L). This specialization is stronger than a probability bound
for omega; it is not asserted for the general multiplicative coefficient class.
-/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.Foundations.Entropy

theorem two_high_total_factors {n : ℕ} (hn : n ≠ 0) :
    2 ^ ArithmeticFunction.cardFactors n ≤ n := by
  have hsum : ArithmeticFunction.cardFactors n =
      ∑ p ∈ n.primeFactors, n.factorization p := by
    simp only [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
      Nat.support_factorization]
  rw [hsum, ← prod_pow_eq_pow_sum]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      apply prod_le_prod₀ (fun p hp => Nat.zero_le _)
      intro p hp
      exact Nat.pow_le_pow_left ((Nat.mem_primeFactors_of_ne_zero hn).mp hp).1.two_le _
    _ = n := by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self hn

theorem two_high_omega {n : ℕ} (hn : n ≠ 0) :
    2 ^ ArithmeticFunction.cardDistinctFactors n ≤ n := by
  have hcard : ArithmeticFunction.cardDistinctFactors n ≤ ArithmeticFunction.cardFactors n := by
    rw [ArithmeticFunction.cardDistinctFactors_apply, ArithmeticFunction.cardFactors_apply]
    exact (List.dedup_sublist _).length_le
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hcard).trans
    (two_high_total_factors hn)

theorem omega_le_log_two {n : ℕ} (hn : n ≠ 0) :
    ArithmeticFunction.cardDistinctFactors n ≤ Nat.log 2 n :=
  Nat.le_log_of_pow_le (by decide) (two_high_omega hn)

theorem log_mul_power_of_two {m : ℕ} (hm : 0 < m) (j : ℕ) :
    Nat.log 2 (m*2^j) = Nat.log 2 m+j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← Nat.mul_assoc,
      Nat.log_mul_base (by decide : 1 < 2) (Nat.mul_ne_zero hm.ne' (pow_ne_zero _ (by decide))), ih]
    omega

theorem add_le_mul_power_of_two {m : ℕ} (hm : 0 < m) (j : ℕ) :
    m+j ≤ m*2^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    nlinarith

theorem omega_shifted_log_bound {m : ℕ} (hm : 0 < m) (j : ℕ) :
    ArithmeticFunction.cardDistinctFactors (m+j) ≤ Nat.log 2 m+j := by
  calc
    _ ≤ Nat.log 2 (m+j) := omega_le_log_two (by omega)
    _ ≤ Nat.log 2 (m*2^j) := Nat.log_mono_right (add_le_mul_power_of_two hm j)
    _ = _ := log_mul_power_of_two hm j

/-- The actual tail after position L; j=0 corresponds to L+1. -/
def omegaTail (m L : ℕ) : ℝ :=
  ∑' j : ℕ, (ArithmeticFunction.cardDistinctFactors (m+L+1+j) : ℝ)/(2 : ℝ)^(L+1+j)

theorem affine_geometric_sum (a : ℝ) (L : ℕ) :
    HasSum (fun j : ℕ => (a+j)/(2 : ℝ)^(L+1+j)) ((a+1)/(2 : ℝ)^L) := by
  have hg : HasSum (fun j : ℕ => (1/2 : ℝ)^j) 2 := by
    exact hasSum_geometric_two
  have hj : HasSum (fun j : ℕ => (j : ℝ)*(1/2 : ℝ)^j) 2 := by
    convert! hasSum_coe_mul_geometric_of_norm_lt_one (r := (1/2 : ℝ)) (by norm_num) using 1 <;> norm_num
  have hs := ((hg.mul_left a).add hj).div_const ((2 : ℝ)^(L+1))
  convert! hs using 1
  · funext j
    change (a+(j : ℝ))/(2 : ℝ)^(L+1+j) =
      (a*(1/2 : ℝ)^j+(j : ℝ)*(1/2 : ℝ)^j)/(2 : ℝ)^(L+1)
    rw [pow_add, one_div_pow]
    field_simp
    <;> ring
  · rw [pow_succ]
    field_simp
    <;> ring

theorem omega_tail_summable (m L : ℕ) :
    Summable (fun j : ℕ =>
      (ArithmeticFunction.cardDistinctFactors (m+L+1+j) : ℝ)/(2 : ℝ)^(L+1+j)) := by
  refine Summable.of_nonneg_of_le
    (f := fun j : ℕ => ((Nat.log 2 (m+L+1) : ℝ)+j)/(2 : ℝ)^(L+1+j))
    (g := fun j : ℕ => (ArithmeticFunction.cardDistinctFactors (m+L+1+j) : ℝ)/(2 : ℝ)^(L+1+j))
    (fun _ => by positivity) ?_
    (affine_geometric_sum (Nat.log 2 (m+L+1)) L).summable
  intro j
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast omega_shifted_log_bound (by omega : 0 < m+L+1) j

/-- A deterministic bound on the actual arithmetic tail of Section4. -/
theorem omega_tail_le (m L : ℕ) :
    omegaTail m L ≤ ((Nat.log 2 (m+L+1) : ℝ)+1)/(2 : ℝ)^L := by
  calc
    _ ≤ ∑' j : ℕ, ((Nat.log 2 (m+L+1) : ℝ)+j)/(2 : ℝ)^(L+1+j) :=
      Summable.tsum_le_tsum (fun j => div_le_div_of_nonneg_right
        (by exact_mod_cast omega_shifted_log_bound (by omega : 0 < m+L+1) j)
        (by positivity)) (omega_tail_summable m L)
        (affine_geometric_sum (Nat.log 2 (m+L+1)) L).summable
    _ = _ := (affine_geometric_sum (Nat.log 2 (m+L+1)) L).tsum_eq

/-- Absolute convergence of the actual real number in the endpoint. -/
theorem omega_series_summable :
    Summable (fun n : ℕ => (ArithmeticFunction.cardDistinctFactors n : ℝ)/(2 : ℝ)^n) := by
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.zero_add, Nat.add_comm 1] using omega_tail_summable 0 0

#print axioms omega_series_summable

#print axioms two_high_omega
#print axioms omega_shifted_log_bound
#print axioms omega_tail_le

end LambertDigits.Foundations.Entropy
end
end ExampleArithmetic_006

section ExampleArithmetic_007

/-! # The actual series and its words in Section

The prefix is an integer. The shifted arithmetic tail therefore reads
exactly the canonical words of the actual real number.
The final bound is a deterministic specialization of the truncation
step to the linear function omega.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace LambertDigits.Foundations.Entropy

def omegaNumber : ℝ :=
  ∑' n : ℕ, (ArithmeticFunction.cardDistinctFactors n : ℝ) / (2 : ℝ) ^ n

def omegaOrbit (m : ℕ) : ℝ :=
  ∑' j : ℕ, (ArithmeticFunction.cardDistinctFactors (m + j + 1) : ℝ) /
    (2 : ℝ) ^ (j + 1)

def omegaIntegerPrefix (m : ℕ) : ℤ :=
  LambertDigits.Averages.arithmeticPrefix 2 LambertDigits.Averages.littleOmega m

theorem omega_orbit_summable (m : ℕ) :
    Summable (fun j : ℕ => (ArithmeticFunction.cardDistinctFactors (m + j + 1) : ℝ) /
      (2 : ℝ) ^ (j + 1)) := by
  simpa only [LambertDigits.Averages.littleOmega, Int.cast_natCast, Nat.cast_ofNat] using
    LambertDigits.Averages.summable_arithmeticTail_of_summable
      (by decide : (2 : ℕ) ≠ 0)
      (LambertDigits.Averages.summable_littleOmegaSeries (by decide : 2 ≤ 2)) m

/-- The difference between the scaled series value and its tail is an integer. -/
theorem omega_number_prefix_and_orbit (m : ℕ) :
    (2 : ℝ) ^ m * omegaNumber = (omegaIntegerPrefix m : ℝ) + omegaOrbit m := by
  have hzahl : LambertDigits.Averages.littleOmegaSeries 2 = omegaNumber := by
    simpa only [omegaNumber, Nat.cast_ofNat] using
      littleOmegaSeries_eq_tsum (by decide : 2 ≤ 2)
  rw [← hzahl]
  simpa only [LambertDigits.Averages.littleOmegaSeries, omegaIntegerPrefix,
    omegaOrbit, LambertDigits.Averages.arithmeticTail, LambertDigits.Averages.littleOmega,
    Int.cast_natCast, Nat.cast_ofNat] using
    LambertDigits.Averages.pow_mul_additiveSeries_eq_prefix_add_tail
      (by decide : (2 : ℕ) ≠ 0)
      (LambertDigits.Averages.summable_littleOmegaSeries (by decide : 2 ≤ 2)) m

theorem omega_number_fract_eq_orbit (m : ℕ) :
    Int.fract ((2 : ℝ) ^ m * omegaNumber) = Int.fract (omegaOrbit m) := by
  rw [omega_number_prefix_and_orbit, Int.fract_intCast_add]

/-- The paper's `Xi_r(m)` is exactly `BinaryObstruction.wordAt` for the actual series. -/
theorem omega_word_actual (r m : ℕ) :
    LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 2 r omegaNumber m =
      ⌊(2 : ℝ) ^ r * Int.fract (omegaOrbit m)⌋₊ := by
  simp only [LambertDigits.Digits.Foundation.BinaryObstruction.wordAt, Nat.cast_ofNat, omega_number_fract_eq_orbit]

def omegaTruncated (m L : ℕ) : ℝ :=
  ∑ j ∈ range L, (ArithmeticFunction.cardDistinctFactors (m + j + 1) : ℝ) /
    (2 : ℝ) ^ (j + 1)

/-- Exact truncation of the actual tail, without a model variable. -/
theorem omega_orbit_truncated (m L : ℕ) :
    omegaTruncated m L + omegaTail m L = omegaOrbit m := by
  have h := (omega_orbit_summable m).sum_add_tsum_nat_add L
  simpa only [omegaTruncated, omegaTail, omegaOrbit,
    Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

theorem omega_tail_nonneg (m L : ℕ) : 0 ≤ omegaTail m L := by
  apply tsum_nonneg
  intro j
  positivity

/-- An explicit sufficient condition for the actual tail to be small.
For omega, no exceptional event is needed once this inequality holds. -/
theorem omega_tail_small_as_cell (m ell H : ℕ)
    (hH : (Nat.log 2 (m + (ell + H) + 1) : ℝ) + 1 < (2 : ℝ) ^ H) :
    (2 : ℝ) ^ ell * |omegaTail m (ell + H)| < 1 := by
  rw [abs_of_nonneg (omega_tail_nonneg m (ell + H))]
  calc
    _ ≤ (2 : ℝ) ^ ell *
        (((Nat.log 2 (m + (ell + H) + 1) : ℝ) + 1) / (2 : ℝ) ^ (ell + H)) :=
      mul_le_mul_of_nonneg_left (omega_tail_le m (ell + H)) (by positivity)
    _ = ((Nat.log 2 (m + (ell + H) + 1) : ℝ) + 1) / (2 : ℝ) ^ H := by
      rw [pow_add]
      field_simp
    _ < 1 := (div_lt_one (by positivity)).mpr hH

#print axioms omega_number_prefix_and_orbit
#print axioms omega_word_actual
#print axioms omega_orbit_truncated
#print axioms omega_tail_small_as_cell

end LambertDigits.Foundations.Entropy
end
end ExampleArithmetic_007

section ExampleArithmetic_008

/-!
# The tail in the example at the actual paper parameters

For omega, a deterministic bound suffices: the paper's boundary H0
is eventually larger than the logarithmic digit-loss bound,
uniformly for every position arising from an original source.
This is asserted only for the linear example.
-/

noncomputable section
open Finset Real Filter
open scoped Classical Topology

namespace LambertDigits.Foundations.Entropy

theorem nat_log_two_le_real {n : ℕ} (hn : n ≠ 0) :
    (Nat.log 2 n : ℝ) ≤ log (n : ℝ) / log 2 := by
  have hp : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hn
  have hlog := log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 n) hp
  rw [log_pow] at hlog
  exact (le_div_iff₀ (log_pos one_lt_two)).mpr hlog

namespace ExampleParameters

theorem log_fourth_power_le_h0 {Y : ℝ} (hY : 1 < Y) :
    log Y ^ 4 ≤ (2 : ℝ) ^ H0 Y := by
  have hlog2 : 0 < log (2 : ℝ) := log_pos one_lt_two
  have hceil : 4 * lambda Y / log 2 ≤ (H0 Y : ℝ) := Nat.le_ceil _
  have hm : 4 * lambda Y ≤ (H0 Y : ℝ) * log 2 := (div_le_iff₀ hlog2).mp hceil
  have hexp := exp_le_exp.mpr hm
  have hlogPow : log ((2 : ℝ) ^ H0 Y) = (H0 Y : ℝ) * log 2 := log_pow _ _
  rw [← hlogPow, exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ H0 Y)] at hexp
  have he : exp (4 * lambda Y) = log Y ^ 4 := by
    have hpow : exp (4 * lambda Y) = exp (lambda Y) ^ 4 := by
      simpa only [Nat.cast_ofNat] using exp_nat_mul (lambda Y) 4
    rw [hpow]
    simp only [lambda, LambertDigits.Arithmetic.Model.PaperParameter.lambda, exp_log (log_pos hY)]
  rw [he] at hexp
  exact hexp

private theorem logarithm_small_fourth_power {x : ℝ} (hx : 8 ≤ x) :
    (log 6 + x) / log 2 + 1 < x ^ 4 := by
  have hlog2 : 0 < log (2 : ℝ) := log_pos one_lt_two
  have hhalf : (1 / 2 : ℝ) ≤ log 2 := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have h6 : log (6 : ℝ) ≤ 5 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
    norm_num at h
    exact h
  have h6n : 0 ≤ log (6 : ℝ) := log_nonneg (by norm_num)
  have hA : 0 ≤ log 6 + x := by linarith
  have hdiv : (log 6 + x) / log 2 ≤ 2 * (log 6 + x) := by
    apply (div_le_iff₀ hlog2).mpr
    nlinarith [mul_le_mul_of_nonneg_left hhalf hA]
  have hquad : 2 * x + 11 < x ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ x) (by linarith : 0 ≤ x - 8)]
  have hpow : x ^ 2 ≤ x ^ 4 := by
    have hx2 : 1 ≤ x ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx2)]
  linarith

theorem H0_div_Y_tendsto :
    Tendsto (fun Y => (H0 Y : ℝ) / Y) atTop (𝓝 0) := by
  have h := H0_div_ell_tendsto.mul ell_div_Y_tendsto
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [ell_tendsto.eventually_ge_atTop 1] with Y he
  have he0 : (ell Y : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt he)
  field_simp

theorem truncation_length_small :
    ∀ᶠ Y : ℝ in atTop, ((ell Y + H0 Y + 1 : ℕ) : ℝ) < Y := by
  have hrate : Tendsto (fun Y : ℝ => ((ell Y + H0 Y + 1 : ℕ) : ℝ) / Y)
      atTop (𝓝 0) := by
    have h := (ell_div_Y_tendsto.add H0_div_Y_tendsto).add tendsto_inv_atTop_zero
    simpa only [Nat.cast_add, Nat.cast_one, add_div, one_div, add_zero] using h
  filter_upwards [hrate.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop (0 : ℝ)] with Y hr hY
  exact (div_lt_one hY).mp hr

/-- Uniform deterministic tail control over the entire range containing
the actual dilated starting positions. -/
theorem omega_tail_uniform :
    ∀ᶠ Y : ℝ in atTop, ∀ m : ℕ, (m : ℝ) ≤ 5 * Y →
      (2 : ℝ) ^ ell Y * |omegaTail m (ell Y + H0 Y)| < 1 := by
  filter_upwards [truncation_length_small,
    Real.tendsto_log_atTop.eventually_ge_atTop 8,
    eventually_gt_atTop (1 : ℝ)] with Y hL hlog hY m hm
  apply omega_tail_small_as_cell
  let n := m + (ell Y + H0 Y) + 1
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hnY : (n : ℝ) ≤ 6 * Y := by
    dsimp only [n]
    push_cast
    push_cast at hL
    linarith
  have hln : log (n : ℝ) ≤ log 6 + log Y := by
    have h := log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn) hnY
    rwa [log_mul (by norm_num : (6 : ℝ) ≠ 0) (by linarith : Y ≠ 0)] at h
  calc
    (Nat.log 2 n : ℝ) + 1 ≤ log (n : ℝ) / log 2 + 1 := by
      linarith [nat_log_two_le_real hn]
    _ ≤ (log 6 + log Y) / log 2 + 1 := by
      linarith [div_le_div_of_nonneg_right hln (log_pos one_lt_two).le]
    _ < log Y ^ 4 := logarithm_small_fourth_power hlog
    _ ≤ (2 : ℝ) ^ H0 Y := log_fourth_power_le_h0 hY

end ExampleParameters

/-- Every actual starting position of the two-stage sample is at most 5Y.
The estimate explicitly includes rounding the quotient upwards. -/
theorem actual_start_le_five {D d n : ℕ} {Y : ℝ}
    (hd : d ∈ dilations D) (hY : 1 ≤ Y)
    (hn : (n : ℝ) ≤ 2 * (D : ℝ) * Y) :
    (⌈(n : ℝ) / d⌉₊ : ℝ) ≤ 5 * Y := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast dilatation_pos hd
  have hDd : (D : ℝ) ≤ 2 * d := by
    have hh := mem_Ioc.mp hd
    have hnat : D ≤ 2 * d := by omega
    exact_mod_cast hnat
  have hratio : (n : ℝ) / d ≤ 4 * Y := by
    apply (div_le_iff₀ hd0).mpr
    have hmul := mul_le_mul_of_nonneg_right hDd (by linarith : 0 ≤ Y)
    nlinarith
  have hceil := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg n) hd0.le)
  linarith

/-- The concrete tail step, without exceptional sources.
-/
theorem example_tail_at_source :
    ∀ᶠ Y : ℝ in atTop, ∀ d ∈ dilations (ExampleParameters.D Y), ∀ n : ℕ,
      (n : ℝ) ≤ 2 * ExampleParameters.N Y →
      (2 : ℝ) ^ ExampleParameters.ell Y *
        |omegaTail ⌈(n : ℝ) / d⌉₊
          (ExampleParameters.ell Y + ExampleParameters.H0 Y)| < 1 := by
  filter_upwards [ExampleParameters.omega_tail_uniform,
    eventually_ge_atTop (1 : ℝ)] with Y htail hY d hd n hn
  apply htail _ (actual_start_le_five hd hY _)
  simpa only [ExampleParameters.N, LambertDigits.Arithmetic.Model.PaperParameter.N, mul_assoc] using hn

#print axioms ExampleParameters.omega_tail_uniform
#print axioms example_tail_at_source

end LambertDigits.Foundations.Entropy
end
end ExampleArithmetic_008

section ExampleArithmetic_009

/-!
# The actual model-word codes as canonical digit tuples

The model name is read directly from the real model row:
j is mapped to digitAt B U j. Two arbitrary real inputs give the
same tuple exactly when their floor/fract word codes agree.
The established reference-atom bounds can therefore be transferred
losslessly to the names of the general framework.
The source and its arbitrarily coupled record remain unchanged.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace LambertDigits.Foundations.Entropy

/-- The actual canonical digits of a real model row, not an arbitrary
enumeration of the output alphabet. -/
def modelDigitsName (B r : ℕ) (U : ℝ) : Fin r → ℕ :=
  fun j => LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B U j.val

/-- Exactly the floor/fract code used by the local interval estimate. -/
def modelWordCode (B r : ℕ) (U : ℝ) : ℕ :=
  ⌊(B : ℝ) ^ r * Int.fract U⌋₊

theorem model_digits_name_mem_alphabet {B : ℕ} (hB : 0 < B) (r : ℕ) (U : ℝ) :
    modelDigitsName B r U ∈ digitsAlphabet B r := by
  apply Fintype.mem_piFinset.mpr
  intro j
  exact mem_range.mpr (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt_lt hB U j.val)

/-- The equivalence is for two different real inputs and includes zero
word length. It uses the canonical digits on both sides. -/
theorem model_digits_name_eq_iff_code {B : ℕ} (hB : 0 < B)
    (r : ℕ) (U V : ℝ) :
    modelDigitsName B r U = modelDigitsName B r V ↔
      modelWordCode B r U = modelWordCode B r V := by
  change _ ↔ LambertDigits.Averages.wordCode B r U = LambertDigits.Averages.wordCode B r V
  rw [LambertDigits.Averages.wordCode_eq_iff_digit_eq hB]
  constructor
  · intro h j hj
    have hh := congrFun h ⟨j, hj⟩
    simpa only [modelDigitsName, LambertDigits.Digits.Foundation.BinaryObstruction.digitAt,
      LambertDigits.Averages.digit] using hh
  · intro h
    funext j
    have hh := h j.val j.isLt
    simpa only [modelDigitsName, LambertDigits.Digits.Foundation.BinaryObstruction.digitAt,
      LambertDigits.Averages.digit] using hh

/-- All rows are recoded at once; the equivalence imposes no relation
between the real rows. -/
theorem model_digits_rows_eq_iff_code {D : Type*} {B : ℕ} (hB : 0 < B)
    (r : ℕ) (U V : D → ℝ) :
    (fun d => modelDigitsName B r (U d)) = (fun d => modelDigitsName B r (V d)) ↔
      (fun d => modelWordCode B r (U d)) = (fun d => modelWordCode B r (V d)) := by
  constructor
  · intro h
    funext d
    exact (model_digits_name_eq_iff_code hB r (U d) (V d)).mp (congrFun h d)
  · intro h
    funext d
    exact (model_digits_name_eq_iff_code hB r (U d) (V d)).mpr (congrFun h d)

/-- Exact joint atom identity, with an arbitrary additional record on
the same source. No probability or independence assumption is needed. -/
theorem model_digits_atom_mass_eq {Ω D E : Type*} {B : ℕ} (hB : 0 < B)
    (r : ℕ) (p : Ω → ℝ) (U : Ω → D → ℝ) (η : Ω → E) (V : D → ℝ) (e : E) :
    imageMass p (fun ω => ((fun d => modelDigitsName B r (U ω d)), η ω))
      ((fun d => modelDigitsName B r (V d)), e) =
    imageMass p (fun ω => ((fun d => modelWordCode B r (U ω d)), η ω))
      ((fun d => modelWordCode B r (V d)), e) := by
  unfold imageMass
  apply tsum_congr
  intro ω
  simp only [Prod.mk.injEq, model_digits_rows_eq_iff_code hB r (U ω) V]

/-- A bound for every code atom gives the same bound for every tuple
atom, including tuples which never occur. The arbitrary record and the
original source weights are retained exactly. -/
theorem model_digits_atom_from_code {Ω D E : Type*} {B : ℕ} (hB : 0 < B)
    (r : ℕ) (p : Ω → ℝ) (U : Ω → D → ℝ) (η : Ω → E)
    (bound : E → ℝ) (hbound : ∀ e, 0 ≤ bound e)
    (hcode : ∀ (c : D → ℕ) (e : E),
      imageMass p (fun ω => ((fun d => modelWordCode B r (U ω d)), η ω)) (c, e) ≤
        bound e) :
    ∀ (c : D → Fin r → ℕ) (e : E),
      imageMass p (fun ω => ((fun d => modelDigitsName B r (U ω d)), η ω)) (c, e) ≤
        bound e := by
  intro c e
  by_cases hex : ∃ ω, (fun d => modelDigitsName B r (U ω d)) = c
  · obtain ⟨ω, hω⟩ := hex
    have heq := model_digits_atom_mass_eq hB r p U η (U ω) e
    rw [hω] at heq
    rw [heq]
    exact hcode _ e
  · have hz : imageMass p
        (fun ω => ((fun d => modelDigitsName B r (U ω d)), η ω)) (c, e) = 0 := by
      unfold imageMass
      calc
        _ = ∑' _ω : Ω, (0 : ℝ) := by
          apply tsum_congr
          intro ω
          apply if_neg
          intro he
          exact hex ⟨ω, congrArg Prod.fst he⟩
        _ = 0 := tsum_zero
    rw [hz]
    exact hbound e

/-- Entropy on a finite weighted source is unchanged by the exact
wordcode recoding. This is useful before transporting a finite sample
to the common countable coupling. -/
theorem model_digits_sample_entropy {Ω D : Type*} [Fintype D] {B : ℕ}
    (hB : 0 < B) (r : ℕ) (S : LambertDigits.Averages.Sample Ω) (U : Ω → D → ℝ) :
    S.H (fun ω d => modelDigitsName B r (U ω d)) =
      S.H (fun ω d => modelWordCode B r (U ω d)) := by
  apply le_antisymm
  · apply S.H_le_of_determined
    intro a _ b _ hab
    exact (model_digits_rows_eq_iff_code hB r (U b) (U a)).mpr hab
  · apply S.H_le_of_determined
    intro a _ b _ hab
    exact (model_digits_rows_eq_iff_code hB r (U b) (U a)).mp hab

/-- The complete finite-source recovery cost is also invariant. Both
observations are recoded, under exactly the same weighted source. -/
theorem model_digits_sample_conditional_entropy {Ω D : Type*} [Fintype D] {B : ℕ}
    (hB : 0 < B) (r : ℕ) (S : LambertDigits.Averages.Sample Ω) (U V : Ω → D → ℝ) :
    S.H (fun ω => ((fun d => modelDigitsName B r (U ω d)),
        (fun d => modelDigitsName B r (V ω d)))) -
      S.H (fun ω d => modelDigitsName B r (V ω d)) =
    S.H (fun ω => ((fun d => modelWordCode B r (U ω d)),
        (fun d => modelWordCode B r (V ω d)))) -
      S.H (fun ω d => modelWordCode B r (V ω d)) := by
  have hpair : S.H (fun ω => ((fun d => modelDigitsName B r (U ω d)),
        (fun d => modelDigitsName B r (V ω d)))) =
      S.H (fun ω => ((fun d => modelWordCode B r (U ω d)),
        (fun d => modelWordCode B r (V ω d)))) := by
    apply le_antisymm
    · apply S.H_le_of_determined
      intro a _ b _ hab
      exact Prod.ext
        ((model_digits_rows_eq_iff_code hB r (U b) (U a)).mpr (congrArg Prod.fst hab))
        ((model_digits_rows_eq_iff_code hB r (V b) (V a)).mpr (congrArg Prod.snd hab))
    · apply S.H_le_of_determined
      intro a _ b _ hab
      exact Prod.ext
        ((model_digits_rows_eq_iff_code hB r (U b) (U a)).mp (congrArg Prod.fst hab))
        ((model_digits_rows_eq_iff_code hB r (V b) (V a)).mp (congrArg Prod.snd hab))
  rw [hpair, model_digits_sample_entropy hB r S V]

end LambertDigits.Foundations.Entropy

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.model_digits_name_eq_iff_code
#print axioms LambertDigits.Foundations.Entropy.model_digits_name_eq_iff_code
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.model_digits_atom_mass_eq
#print axioms LambertDigits.Foundations.Entropy.model_digits_atom_mass_eq
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.model_digits_atom_from_code
#print axioms LambertDigits.Foundations.Entropy.model_digits_atom_from_code
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.model_digits_sample_entropy
#print axioms LambertDigits.Foundations.Entropy.model_digits_sample_entropy
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.model_digits_sample_conditional_entropy
#print axioms LambertDigits.Foundations.Entropy.model_digits_sample_conditional_entropy
end
end ExampleArithmetic_009

section ExampleArithmetic_010

/-!
# Reconstruction of the actual binary words in the example

The truncated arithmetic rows are reconstructed from the actual
digit words of the real omega series. The common finite source
may be arbitrarily weighted. In particular, no independence between
the tail, truncated sum and source is required.
For the concrete paper parameters, the cost constant is eventually 2M.
-/

noncomputable section
open Finset Real Filter
open scoped Classical Topology

namespace LambertDigits.Foundations.Entropy

/-- Coordinatewise, the orbit reads exactly the canonical digits. -/
theorem omega_orbit_digits_name (r m : ℕ) :
    modelDigitsName 2 r (omegaOrbit m) =
      name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt 2 omegaNumber) r m := by
  calc
    _ = modelDigitsName 2 r ((2 : ℝ) ^ m * omegaNumber) := by
      apply (model_digits_name_eq_iff_code (by decide : 0 < (2 : ℕ)) r _ _).mpr
      change ⌊(2 : ℝ) ^ r * Int.fract (omegaOrbit m)⌋₊ =
        LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 2 r omegaNumber m
      exact (omega_word_actual r m).symm
    _ = _ := by
      funext j
      change ⌊(2 : ℝ) * Int.fract
        ((2 : ℝ) ^ j.val * ((2 : ℝ) ^ m * omegaNumber))⌋₊ =
          ⌊(2 : ℝ) * Int.fract ((2 : ℝ) ^ (m + j.val) * omegaNumber)⌋₊
      have hp : (2 : ℝ) ^ j.val * ((2 : ℝ) ^ m * omegaNumber) =
          (2 : ℝ) ^ (m + j.val) * omegaNumber := by
        rw [pow_add]
        ring
      rw [hp]

/-- Finite-source reconstruction from the actual digits. The hypothesis
is the concrete tail inequality, not a model entropy assumption. -/
theorem omega_reconstruction_le_two {ι : Type*}
    (S : LambertDigits.Averages.Sample ι) {T r L : ℕ} (start : ι → Fin T → ℕ)
    (hklein : ∀ i ∈ S.s, ∀ j,
      (2 : ℝ) ^ r * |omegaTail (start i j) L| < 1) :
    conditionalEntropyBit (samplesMass S)
      (fun i j => modelDigitsName 2 r (omegaTruncated (start i j) L))
      (fun i j => name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt 2 omegaNumber) r (start i j)) ≤
        2 * T := by
  let U : ι → Fin T → ℝ := fun i j => omegaTruncated (start i j) L
  let V : ι → Fin T → ℝ := fun i j => omegaOrbit (start i j)
  let Δ : ι → Fin T → ℝ := fun i j => -omegaTail (start i j) L
  have hΔ : ∀ i ∈ S.s, ∀ j, ((2 ^ r : ℕ) : ℝ) * |Δ i j| < 1 := by
    intro i hi j
    simpa only [Δ, Nat.cast_pow, Nat.cast_ofNat, abs_neg] using hklein i hi j
  have hcodes := truncation_conditional_entropy_le_two S
    (pow_pos (by decide : 0 < (2 : ℕ)) r) V Δ hΔ
  have hsum (i : ι) (j : Fin T) : V i j + Δ i j = U i j := by
    dsimp only [U, V, Δ]
    linarith [omega_orbit_truncated (start i j) L]
  simp_rw [hsum] at hcodes
  have hgrid (X : ι → Fin T → ℝ) :
      (fun i => LambertDigits.Averages.gridCode (2 ^ r) (X i)) =
        (fun i j => modelWordCode 2 r (X i j)) := by
    funext i j
    simp only [LambertDigits.Averages.gridCode, LambertDigits.Averages.digit,
      modelWordCode, Nat.cast_pow, Nat.cast_ofNat]
  rw [hgrid U, hgrid V] at hcodes
  have htrue :
      (fun i j => name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt 2 omegaNumber) r (start i j)) =
        (fun i j => modelDigitsName 2 r (V i j)) := by
    funext i j
    exact (omega_orbit_digits_name r (start i j)).symm
  rw [htrue]
  change conditionalEntropyBit (samplesMass S)
    (fun i j => modelDigitsName 2 r (U i j))
    (fun i j => modelDigitsName 2 r (V i j)) ≤ 2 * T
  simp only [conditionalEntropyBit, discrete_entropy_bit_sample]
  rw [model_digits_sample_conditional_entropy (by decide : 0 < (2 : ℕ)) r S U V]
  simpa only [conditionalEntropyBit, discrete_entropy_bit_sample] using hcodes

/-- The exact ceiling starts, enumerated over all dilations in the paper. -/
def exampleSourceStart (Y : ℝ) (n : ℕ)
    (j : Fin (dilations (ExampleParameters.D Y)).card) : ℕ :=
  ⌈(n : ℝ) / (((dilations (ExampleParameters.D Y)).equivFin.symm j).val : ℝ)⌉₊

def exampleTruncatedNames (Y : ℝ) (n : ℕ) :
    Fin (dilations (ExampleParameters.D Y)).card → Fin (ExampleParameters.ell Y) → ℕ :=
  fun j => modelDigitsName 2 (ExampleParameters.ell Y)
    (omegaTruncated (exampleSourceStart Y n j)
      (ExampleParameters.ell Y + ExampleParameters.H0 Y))

def exampleTrueNames (Y : ℝ) (n : ℕ) :
    Fin (dilations (ExampleParameters.D Y)).card → Fin (ExampleParameters.ell Y) → ℕ :=
  fun j => name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt 2 omegaNumber)
    (ExampleParameters.ell Y) (exampleSourceStart Y n j)

/-- Uniformly over every finite weighted source in the actual source range,
the entire tuple of truncated true arithmetic words costs at most 2M bits
to recover from the actual digits of the real omega series. -/
theorem example_reconstruction_cost_le_two {ι : Type*} :
    ∀ᶠ Y : ℝ in atTop, ∀ (S : LambertDigits.Averages.Sample ι) (source : ι → ℕ),
      (∀ i ∈ S.s, (source i : ℝ) ≤ 2 * ExampleParameters.N Y) →
      conditionalEntropyBit (samplesMass S)
        (fun i => exampleTruncatedNames Y (source i))
        (fun i => exampleTrueNames Y (source i)) ≤
          2 * (dilations (ExampleParameters.D Y)).card := by
  filter_upwards [example_tail_at_source] with Y htail
  intro S source hquelle
  change conditionalEntropyBit (samplesMass S)
    (fun i j => modelDigitsName 2 (ExampleParameters.ell Y)
      (omegaTruncated (exampleSourceStart Y (source i) j)
        (ExampleParameters.ell Y + ExampleParameters.H0 Y)))
    (fun i j => name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt 2 omegaNumber)
      (ExampleParameters.ell Y) (exampleSourceStart Y (source i) j)) ≤
        2 * (dilations (ExampleParameters.D Y)).card
  apply omega_reconstruction_le_two S
    (T := (dilations (ExampleParameters.D Y)).card)
    (r := ExampleParameters.ell Y)
    (L := ExampleParameters.ell Y + ExampleParameters.H0 Y)
    (fun i j => exampleSourceStart Y (source i) j)
  intro i hi j
  simpa only [exampleSourceStart] using
    htail _ ((dilations (ExampleParameters.D Y)).equivFin.symm j).property
      (source i) (hquelle i hi)

/-- Conditional entropy depends only on the exact common source law. -/
theorem conditional_entropy_bit_source_law {Ω ι α β : Type*} {p : Ω → ℝ}
    (hs : Summable p) (source : Ω → ι) (S : LambertDigits.Averages.Sample ι)
    (hquelle : imageMass p source = samplesMass S) (U : ι → α) (V : ι → β) :
    conditionalEntropyBit p (fun ω => U (source ω)) (fun ω => V (source ω)) =
      conditionalEntropyBit (samplesMass S) U V := by
  unfold conditionalEntropyBit discreteEntropyBit
  simp_rw [image_mass_concatenation hs source (fun i => (U i, V i)),
    image_mass_concatenation hs source V, hquelle]

/-- The same 2M bound under an arbitrary coupling with the correct source marginal. -/
theorem example_reconstruction_cost_coupled {Ω : Type*} :
    ∀ᶠ Y : ℝ in atTop, ∀ (S : LambertDigits.Averages.Sample ℕ) (p : Ω → ℝ) (source : Ω → ℕ),
      Summable p → imageMass p source = samplesMass S →
      (∀ n ∈ S.s, (n : ℝ) ≤ 2 * ExampleParameters.N Y) →
      conditionalEntropyBit p
        (fun ω => exampleTruncatedNames Y (source ω))
        (fun ω => exampleTrueNames Y (source ω)) ≤
          2 * (dilations (ExampleParameters.D Y)).card := by
  filter_upwards [example_reconstruction_cost_le_two (ι := ℕ)] with Y hY
  intro S p source hs hquelle hS
  rw [conditional_entropy_bit_source_law hs source S hquelle]
  exact hY S id hS

end LambertDigits.Foundations.Entropy

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.omega_orbit_digits_name
#print axioms LambertDigits.Foundations.Entropy.omega_orbit_digits_name
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.omega_reconstruction_le_two
#print axioms LambertDigits.Foundations.Entropy.omega_reconstruction_le_two
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.example_reconstruction_cost_le_two
#print axioms LambertDigits.Foundations.Entropy.example_reconstruction_cost_le_two

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.conditional_entropy_bit_source_law
#print axioms LambertDigits.Foundations.Entropy.conditional_entropy_bit_source_law
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.example_reconstruction_cost_coupled
#print axioms LambertDigits.Foundations.Entropy.example_reconstruction_cost_coupled
end
end ExampleArithmetic_010

section ExampleArithmetic_011

/-! # Exact average of the literal read mask

Paper equation read:average for an arbitrary finite set of nonnegative offsets,
including the full standard window [0,D*(L'+1)]. The shift-density theorem uses LambertDigits.Arithmetic.Model
on the common residue period. Each
read offset is counted once, regardless of how many rows read it.
-/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Foundations.Entropy

namespace ReadField
open LambertDigits.Arithmetic.Model

def residueAverage (Q : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ s ∈ range Q, f s) / (Q : ℝ)

theorem sum_periodic_block (Q : ℕ) (f : ℕ → ℝ)
    (hperiod : ∀ n, f (n + Q) = f n) (t : ℕ) :
    (∑ s ∈ range Q, f (s + t)) = ∑ s ∈ range Q, f s := by
  induction t with
  | zero => simp
  | succ t ih =>
      have h0 := sum_range_succ (fun s => f (s + t)) Q
      have h1 := sum_range_succ' (fun s => f (s + t)) Q
      have he : (fun s => f ((s + 1) + t)) = fun s => f (s + (t + 1)) := by
        funext s
        congr 1
        omega
      rw [he] at h1
      have hp : f (Q + t) = f t := by simpa only [Nat.add_comm] using hperiod t
      simp only [Nat.zero_add, hp] at h0 h1
      linarith

theorem sum_periodic_multiple (R : ℕ) (f : ℕ → ℝ)
    (hperiod : ∀ n, f (n + R) = f n) (k : ℕ) :
    (∑ s ∈ range (R * k), f s) = (k : ℝ) * ∑ s ∈ range R, f s := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.mul_succ, sum_range_add, ih]
      have hs : (∑ s ∈ range R, f (R * k + s)) = ∑ s ∈ range R, f s := by
        simpa only [Nat.add_comm] using sum_periodic_block R f hperiod (R * k)
      rw [hs, Nat.cast_add, Nat.cast_one]
      ring

/-- A mean over any positive multiple of a period is the same mean. -/
theorem residueAverage_period_dvd {R Q : ℕ} (hR : 0 < R) (hQ : 0 < Q)
    (hRQ : R ∣ Q) (f : ℕ → ℝ) (hperiod : ∀ n, f (n + R) = f n) (t : ℕ) :
    residueAverage Q (fun s => f (s + t)) = residueAverage R f := by
  rcases hRQ with ⟨k, rfl⟩
  have hk : 0 < k := by
    by_contra hk
    have hk0 : k = 0 := by omega
    simp [hk0] at hQ
  have hp (n : ℕ) : f (n + R + t) = f (n + t) := by
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hperiod (n + t)
  unfold residueAverage
  rw [sum_periodic_multiple R (fun n => f (n + t)) hp,
    sum_periodic_block R f hperiod, Nat.cast_mul]
  have hRr : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

/-- Exact support density on the original class space, with every shift retained. -/
theorem residueAverage_divisor_support {D Q : ℕ} (hQ : 0 < Q)
    (hDQ : divisorModulus D ∣ Q) (t : ℕ) :
    residueAverage Q (fun s =>
      if ∃ d ∈ Ioc (D / 2) D, d ∣ s + t then (1 : ℝ) else 0) =
      divisorDensity D := by
  let f : ℕ → ℝ := fun s => if ∃ d ∈ Ioc (D / 2) D, d ∣ s then 1 else 0
  have hp (s : ℕ) : f (s + divisorModulus D) = f s := by
    have he : (∃ d ∈ Ioc (D / 2) D, d ∣ s + divisorModulus D) ↔
        ∃ d ∈ Ioc (D / 2) D, d ∣ s := by
      constructor
      · rintro ⟨d, hd, hdvd⟩
        have hdR : d ∣ divisorModulus D := dvd_divisor_modulus
          (mem_Icc.mpr ⟨by have := (mem_Ioc.mp hd).1; omega, (mem_Ioc.mp hd).2⟩)
        exact ⟨d, hd, (Nat.dvd_add_iff_left hdR).mpr hdvd⟩
      · rintro ⟨d, hd, hdvd⟩
        have hdR : d ∣ divisorModulus D := dvd_divisor_modulus
          (mem_Icc.mpr ⟨by have := (mem_Ioc.mp hd).1; omega, (mem_Ioc.mp hd).2⟩)
        exact ⟨d, hd, dvd_add hdvd hdR⟩
    dsimp only [f]
    by_cases hs : ∃ d ∈ Ioc (D / 2) D, d ∣ s
    · rw [if_pos (he.mpr hs), if_pos hs]
    · rw [if_neg (fun h => hs (he.mp h)), if_neg hs]
  have hf : (fun s => if ∃ d ∈ Ioc (D / 2) D, d ∣ s + t then (1 : ℝ) else 0) =
      (fun s => f (s + t)) := by
    funext s
    dsimp only [f]
    split_ifs <;> rfl
  rw [hf, residueAverage_period_dvd (divisor_modulus_pos D) hQ hDQ f hp t]
  simp only [residueAverage, divisorDensity, f, card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  congr 1
  apply sum_congr rfl
  intro s hs
  split_ifs <;> rfl

theorem fin_mean_divisor_support {D Q : ℕ} (hQ : 0 < Q)
    (hDQ : divisorModulus D ∣ Q) (t : ℕ) :
    (∑ s : Fin Q, (Q : ℝ)⁻¹ *
      if ∃ d ∈ Ioc (D / 2) D, d ∣ s.val + t then (1 : ℝ) else 0) =
      divisorDensity D := by
  rw [← mul_sum, Fin.sum_univ_eq_sum_range
    (fun s => if ∃ d ∈ Ioc (D / 2) D, d ∣ s + t then (1 : ℝ) else 0)]
  simpa only [residueAverage, div_eq_mul_inv, mul_comm] using
    residueAverage_divisor_support hQ hDQ t

end ReadField

def readMask (D : ℕ) (T : Finset ℕ) (s : ℕ) : Finset ℕ :=
  T.filter fun t => ∃ d ∈ Ioc (D / 2) D, d ∣ s+t

/-- The exact read:average identity for the standard nonnegative offset domain. -/
theorem read_mask_mean (D : ℕ) (T : Finset ℕ) :
    (∑ s : Fin (frameworkModulus D), ((readMask D T s.val).card : ℝ))/(frameworkModulus D : ℝ) =
      (T.card : ℝ)*LambertDigits.Arithmetic.Model.divisorDensity D := by
  have hDQ : LambertDigits.Arithmetic.Model.divisorModulus D ∣ frameworkModulus D := dvd_mul_right _ _
  have hw : (∑ s : Fin (frameworkModulus D), (frameworkModulus D : ℝ)⁻¹ *
      ((readMask D T s.val).card : ℝ)) = (T.card : ℝ)*LambertDigits.Arithmetic.Model.divisorDensity D := by
    simp only [readMask, card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, mul_sum]
    rw [sum_comm]
    simp_rw [ReadField.fin_mean_divisor_support (framework_modulus_pos D) hDQ]
    simp only [sum_const, nsmul_eq_mul]
  rw [← mul_sum] at hw
  rw [div_eq_mul_inv, mul_comm]
  exact hw

/-- A uniform single-offset entropy cost is paid only on the actual read mask.
The statement requires no independence between any of the variables. -/
theorem read_mask_entropy_budget (D : ℕ) (T : Finset ℕ)
    (H : Fin (frameworkModulus D) → ℕ → ℝ) (c : ℝ)
    (hH : ∀ s, ∀ t ∈ readMask D T s.val, H s t ≤ c) :
    (∑ s : Fin (frameworkModulus D), ∑ t ∈ readMask D T s.val, H s t)/(frameworkModulus D : ℝ) ≤
      (T.card : ℝ)*LambertDigits.Arithmetic.Model.divisorDensity D*c := by
  calc
    _ ≤ (∑ s : Fin (frameworkModulus D), ((readMask D T s.val).card : ℝ)*c)/
        (frameworkModulus D : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro s _
      calc
        _ ≤ ∑ _t ∈ readMask D T s.val, c := sum_le_sum fun t ht => hH s t ht
        _ = _ := by simp only [sum_const, nsmul_eq_mul]
    _ = ((∑ s : Fin (frameworkModulus D), ((readMask D T s.val).card : ℝ))/
        (frameworkModulus D : ℝ))*c := by rw [← sum_mul]; ring
    _ = _ := by rw [read_mask_mean]

#print axioms read_mask_mean
#print axioms read_mask_entropy_budget

end LambertDigits.Foundations.Entropy
end
end ExampleArithmetic_011

section ExampleArithmetic_012

/-!
# Entropy of the remainder stored once per read offset

The variables may be arbitrarily dependent. The vector contains every
read offset exactly once. E1 and subadditivity give the costs;
the exact read-mask average then gives the factor rho_div.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace LambertDigits.Foundations.Entropy

def readRemainder {ι : Type*} (T : Finset ℕ) (V : ℕ → ι → ℤ)
    (i : ι) (j : Fin T.card) : ℤ := V (T.equivFin.symm j).val i

/-- Quantitative remainder bound on every finite weighted sample. -/
theorem read_remainder_entropy {ι : Type*} (S : LambertDigits.Averages.Sample ι)
    (T : Finset ℕ) (V : ℕ → ι → ℤ) {m : ℝ}
    (hm : ∀ t ∈ T, S.mean (fun i => |(V t i : ℝ)|) ≤ m) :
    S.H (readRemainder T V) ≤ (T.card : ℝ) * (logb 2 (1 + m) + 3) := by
  have hsub := S.H_pi_le_sum_bits (readRemainder T V)
  have hcoords (j : Fin T.card) :
      S.H (fun i => readRemainder T V i j) ≤ logb 2 (1 + m) + 3 := by
    apply entropy_E1_finite S (V (T.equivFin.symm j).val) 0
    simpa only [Int.cast_zero, sub_zero] using
      hm (T.equivFin.symm j).val (T.equivFin.symm j).property
  have hsum := sum_le_sum (s := (univ : Finset (Fin T.card))) (fun j _ => hcoords j)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact hsub.trans hsum

/-- The costs of the actual single-reading record, averaged over all
residue classes. No independence is assumed. -/
theorem averaged_remainder_record {ι : Type*} (D : ℕ) (T : Finset ℕ)
    (S : Fin (frameworkModulus D) → LambertDigits.Averages.Sample ι)
    (V : Fin (frameworkModulus D) → ℕ → ι → ℤ) {m : ℝ}
    (hm : ∀ s, ∀ t ∈ readMask D T s.val,
      (S s).mean (fun i => |(V s t i : ℝ)|) ≤ m) :
    (∑ s : Fin (frameworkModulus D),
      (S s).H (readRemainder (readMask D T s.val) (V s))) / (frameworkModulus D : ℝ) ≤
        (T.card : ℝ) * LambertDigits.Arithmetic.Model.divisorDensity D * (logb 2 (1 + m) + 3) := by
  calc
    _ ≤ (∑ s : Fin (frameworkModulus D),
        ((readMask D T s.val).card : ℝ) * (logb 2 (1 + m) + 3)) /
          (frameworkModulus D : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact sum_le_sum fun s _ => read_remainder_entropy (S s) _ (V s) (hm s)
    _ = _ := by
      rw [← sum_mul]
      calc
        _ = ((∑ s : Fin (frameworkModulus D), ((readMask D T s.val).card : ℝ)) /
            (frameworkModulus D : ℝ)) * (logb 2 (1 + m) + 3) := by ring
        _ = _ := by rw [read_mask_mean]

#print axioms read_remainder_entropy
#print axioms averaged_remainder_record

end LambertDigits.Foundations.Entropy
end
end ExampleArithmetic_012

section ExampleArithmetic_013

/-!
# Actual omitted-prime entropy on the actual thin read mask

The source is the uniform original arithmetic progression. The coordinates
are the literal omitted-prime counts, recorded once for each read offset.
Only finite-sample subadditivity and E1 are used; there is no independence
assumption between counts, remainder, or model. The later Mertens evaluation
of the finite first-moment bound is a separate arithmetic step.
-/

noncomputable section
open Finset Real
open scoped Classical BigOperators

namespace LambertDigits.Foundations.Entropy.Remainder

/-- Uniform law on the genuine dyadic arithmetic progression. -/
def apSample {N Q : ℕ} (hQ : 0 < Q) (hN : 2*Q ≤ N) (a : ℕ) :
    LambertDigits.Averages.Sample ℕ :=
  LambertDigits.Averages.Sample.uniformOn (apClass N Q a) (apClass_nonempty hQ hN)

theorem apSample_mean {N Q : ℕ} (hQ : 0 < Q) (hN : 2*Q ≤ N)
    (a : ℕ) (f : ℕ → ℝ) :
    (apSample hQ hN a).mean f = apMean N Q a f := by
  unfold apSample LambertDigits.Averages.Sample.mean LambertDigits.Averages.Sample.uniformOn apMean
  rw [← mul_sum]
  ring

/-- E1 applied to the literal omitted count, with its actual AP first moment. -/
theorem remainder_coordinate_entropy {N Q D : ℕ} (hQ : 0 < Q) (hN : 2*Q ≤ N)
    (a offset : ℕ) (inside : Finset ℕ) {m : ℝ}
    (hmean : apMean N Q a (fun n => (remainderCount D inside (n+offset) : ℝ)) ≤ m) :
    (apSample hQ hN a).H (fun n => (remainderCount D inside (n+offset) : ℤ)) ≤
      logb 2 (1+m)+3 := by
  apply entropy_E1_finite (apSample hQ hN a)
    (fun n => (remainderCount D inside (n+offset) : ℤ)) 0
  have he (n : ℕ) : |((remainderCount D inside (n+offset) : ℤ) : ℝ)-(0 : ℤ)| =
      (remainderCount D inside (n+offset) : ℝ) := by
    simp only [Int.cast_natCast, Int.cast_zero, sub_zero]
    exact abs_of_nonneg (by positivity)
  simpa only [he, apSample_mean] using hmean

/-- The explicit finite E1 bound supplied by the arithmetic counting theorem. -/
theorem remainder_coordinate_entropy_finite {N Q D : ℕ} (hQ : 0 < Q) (hN : 2*Q ≤ N)
    (a offset X : ℕ) (inside : Finset ℕ)
    (hcop : ∀ p : ℕ, p.Prime → D < p → p ∉ inside → p ≤ X → Nat.Coprime Q p)
    (hX : ∀ n ∈ apClass N Q a, n+offset ≤ X) :
    (apSample hQ hN a).H (fun n => (remainderCount D inside (n+offset) : ℤ)) ≤
      logb 2 (1+((∑ p ∈ (outsideTo D inside X).filter
        (fun p => p ≤ Nat.sqrt X), 1/(p : ℝ))+
        2*(Nat.sqrt X : ℝ)/(apClass N Q a).card+1))+3 :=
  remainder_coordinate_entropy hQ hN a offset inside
    (remainder_mean_finite hQ hN a offset X inside hcop hX)

/-- The actual remainder in the generic record API: once per read offset. -/
def remainderVector (D : ℕ) (inside T : Finset ℕ) (s : ℕ) :
    ℕ → Fin (readMask D T s).card → ℤ :=
  readRemainder (readMask D T s) (fun t n => remainderCount D inside (n+t))

/-- The finite form of the example's thin-mask entropy budget.
The only remaining input is a uniform bound on actual coordinate means. -/
theorem remainder_vector_mean_entropy_le {N D : ℕ}
    (hN : 2*frameworkModulus D ≤ N) (inside T : Finset ℕ) {m : ℝ}
    (hmean : ∀ s : Fin (frameworkModulus D), ∀ t ∈ readMask D T s.val,
      apMean N (frameworkModulus D) s.val
        (fun n => (remainderCount D inside (n+t) : ℝ)) ≤ m) :
    (∑ s : Fin (frameworkModulus D),
      (apSample (framework_modulus_pos D) hN s.val).H (remainderVector D inside T s.val))/
        (frameworkModulus D : ℝ) ≤
      (T.card : ℝ)*LambertDigits.Arithmetic.Model.divisorDensity D*(logb 2 (1+m)+3) := by
  unfold remainderVector
  apply averaged_remainder_record D T
    (fun s => apSample (framework_modulus_pos D) hN s.val)
    (fun _s t n => (remainderCount D inside (n+t) : ℤ))
  intro s t ht
  have he (n : ℕ) : |((remainderCount D inside (n+t) : ℤ) : ℝ)| =
      (remainderCount D inside (n+t) : ℝ) := by
    simp only [Int.cast_natCast]
    exact abs_of_nonneg (by positivity)
  simpa only [he, apSample_mean] using hmean s t ht

#print axioms remainder_coordinate_entropy_finite
#print axioms remainder_vector_mean_entropy_le

end LambertDigits.Foundations.Entropy.Remainder
end
end ExampleArithmetic_013

section ExampleArithmetic_014

/-!
# Quantitative Mertens evaluation of the actual omitted-prime first moment

The absolute Mertens constant is supplied by a prime-sum theorem. The full prime window is an explicit inclusion hypothesis, retaining
both cutoffs. The conclusion still shows the finite progression boundary term;
no asymptotic smallness of that term is silently assumed.
-/

noncomputable section
open Finset Real
open scoped Classical BigOperators

namespace LambertDigits.Foundations.Entropy.Remainder

def mertensRemainderConstant : ℝ :=
  Classical.choose LambertDigits.Averages.exists_abs_primeReciprocalMass_error_le

theorem mertens_remainder_constant_ge_one : 1 ≤ mertensRemainderConstant :=
  (Classical.choose_spec LambertDigits.Averages.exists_abs_primeReciprocalMass_error_le).1

theorem mertens_remainder_constant_bound (x : ℝ) (hx : 2 ≤ x) :
    |LambertDigits.Averages.primeReciprocalMass x - log (log x)| ≤ mertensRemainderConstant :=
  (Classical.choose_spec LambertDigits.Averages.exists_abs_primeReciprocalMass_error_le).2 x hx

/-- All omitted primes up to sqrt(X) lie either below the lower cutoff or above
R^(1/u). The bound is uniform in the actual omitted-prime set and in D. -/
theorem remainder_reciprocal_mass_bound (D X : ℕ) (inside : Finset ℕ)
    {R u lower : ℝ} (hR : 1 < R) (hu : 0 < u) (hlower : 2 ≤ lower)
    (hcut : 2 ≤ R^(1/u)) (hcutroot : R^(1/u) ≤ (Nat.sqrt X : ℝ))
    (hrootR : (Nat.sqrt X : ℝ) ≤ R)
    (hwindow : ∀ p : ℕ, p.Prime → p ≤ X → lower < (p : ℝ) →
      (p : ℝ) ≤ R^(1/u) → p ∈ inside) :
    (∑ p ∈ (outsideTo D inside X).filter (fun p => p ≤ Nat.sqrt X),
      1/(p : ℝ)) ≤ log (log lower)+log u+3*mertensRemainderConstant := by
  let P := (outsideTo D inside X).filter (fun p => p ≤ Nat.sqrt X)
  have hprime (p : ℕ) (hp : p ∈ P) : p.Prime :=
    (mem_filter.mp (mem_filter.mp hp).1).2.1
  have hpX (p : ℕ) (hp : p ∈ P) : p ≤ X := by
    have h := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
    omega
  have hnot (p : ℕ) (hp : p ∈ P) : p ∉ inside :=
    (mem_filter.mp (mem_filter.mp hp).1).2.2.2
  have hupper (p : ℕ) (hp : p ∈ P) : (p : ℝ) ≤ Nat.sqrt X := by
    exact_mod_cast (mem_filter.mp hp).2
  have hlo : (∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ lower), 1/(p : ℝ)) ≤
      log (log lower)+mertensRemainderConstant := by
    have hsub : P.filter (fun p : ℕ => (p : ℝ) ≤ lower) ⊆ (⌊lower⌋₊).primesLE := by
      intro p hp
      exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (mem_filter.mp hp).2,
        hprime p (mem_filter.mp hp).1⟩
    calc
      _ ≤ ∑ p ∈ (⌊lower⌋₊).primesLE, 1/(p : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = LambertDigits.Averages.primeReciprocalMass lower :=
        (LambertDigits.Averages.primeReciprocalMass_eq_sum lower).symm
      _ ≤ _ := by
        have h := (abs_le.mp (mertens_remainder_constant_bound lower hlower)).2
        linarith
  have hhi : (∑ p ∈ P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ lower), 1/(p : ℝ)) ≤
      log u+2*mertensRemainderConstant := by
    have hl (p : ℕ) (hp : p ∈ P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ lower)) :
        R^(1/u) < (p : ℝ) := by
      apply lt_of_not_ge
      intro hpU
      exact hnot p (mem_filter.mp hp).1
        (hwindow p (hprime p (mem_filter.mp hp).1) (hpX p (mem_filter.mp hp).1)
          (lt_of_not_ge (mem_filter.mp hp).2) hpU)
    have hmass := LambertDigits.Averages.sum_prime_reciprocal_le_mass_sub
      (P := P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ lower))
      (x := (Nat.sqrt X : ℝ)) (y := R^(1/u))
      (by linarith : 0 ≤ R^(1/u)) hcutroot
      (fun p hp => hprime p (mem_filter.mp hp).1) hl
      (fun p hp => hupper p (mem_filter.mp hp).1)
    exact hmass.trans (LambertDigits.Averages.primeReciprocalMass_sub_rpow_le
      mertens_remainder_constant_bound hR hu (hcut.trans hcutroot) hrootR hcut)
  have he := sum_filter_add_sum_filter_not P (fun p : ℕ => (p : ℝ) ≤ lower)
    (fun p => 1/(p : ℝ))
  change (∑ p ∈ P, 1/(p : ℝ)) ≤ _
  linarith

/-- The actual AP mean now has an explicit logarithmic window budget. -/
theorem remainder_mean_logarithmic {N Q D : ℕ} (hQ : 0 < Q) (hN : 2*Q ≤ N)
    (a offset X : ℕ) (inside : Finset ℕ)
    (hcop : ∀ p : ℕ, p.Prime → D < p → p ∉ inside → p ≤ X → Nat.Coprime Q p)
    (hX : ∀ n ∈ apClass N Q a, n+offset ≤ X)
    {R u lower : ℝ} (hR : 1 < R) (hu : 0 < u) (hlower : 2 ≤ lower)
    (hcut : 2 ≤ R^(1/u)) (hcutroot : R^(1/u) ≤ (Nat.sqrt X : ℝ))
    (hrootR : (Nat.sqrt X : ℝ) ≤ R)
    (hwindow : ∀ p : ℕ, p.Prime → p ≤ X → lower < (p : ℝ) →
      (p : ℝ) ≤ R^(1/u) → p ∈ inside) :
    apMean N Q a (fun n => (remainderCount D inside (n+offset) : ℝ)) ≤
      log (log lower)+log u+3*mertensRemainderConstant+
        2*(Nat.sqrt X : ℝ)/(apClass N Q a).card+1 := by
  have hcount := remainder_mean_finite hQ hN a offset X inside hcop hX
  have hmass := remainder_reciprocal_mass_bound D X inside hR hu hlower
    hcut hcutroot hrootR hwindow
  linarith

/-- E1 applied after the quantitative Mertens evaluation. -/
theorem remainder_entropy_logarithmic {N Q D : ℕ} (hQ : 0 < Q) (hN : 2*Q ≤ N)
    (a offset X : ℕ) (inside : Finset ℕ)
    (hcop : ∀ p : ℕ, p.Prime → D < p → p ∉ inside → p ≤ X → Nat.Coprime Q p)
    (hX : ∀ n ∈ apClass N Q a, n+offset ≤ X)
    {R u lower : ℝ} (hR : 1 < R) (hu : 0 < u) (hlower : 2 ≤ lower)
    (hcut : 2 ≤ R^(1/u)) (hcutroot : R^(1/u) ≤ (Nat.sqrt X : ℝ))
    (hrootR : (Nat.sqrt X : ℝ) ≤ R)
    (hwindow : ∀ p : ℕ, p.Prime → p ≤ X → lower < (p : ℝ) →
      (p : ℝ) ≤ R^(1/u) → p ∈ inside) :
    (apSample hQ hN a).H (fun n => (remainderCount D inside (n+offset) : ℤ)) ≤
      logb 2 (1+(log (log lower)+log u+3*mertensRemainderConstant+
        2*(Nat.sqrt X : ℝ)/(apClass N Q a).card+1))+3 :=
  remainder_coordinate_entropy hQ hN a offset inside
    (remainder_mean_logarithmic hQ hN a offset X inside hcop hX hR hu hlower
      hcut hcutroot hrootR hwindow)

#print axioms mertens_remainder_constant_bound
#print axioms remainder_reciprocal_mass_bound
#print axioms remainder_mean_logarithmic
#print axioms remainder_entropy_logarithmic

end LambertDigits.Foundations.Entropy.Remainder
end
end ExampleArithmetic_014

section ExampleArithmetic_015

/-!
# The actual divisor density and logarithmic remainder budget

The arithmetic preparation contains the required asymptotic
multiplication-table theorem. The two exactly defined periodic densities
are identified here. The sufficient limiting statement is asserted;
this does not claim that the paper's quantitative exponent constant
has been proved again here.
-/

noncomputable section
open Finset Real Filter
open scoped Classical Topology

namespace LambertDigits.Foundations.Entropy

theorem divisor_modulus_eq_lcm_upto (D : ℕ) : LambertDigits.Arithmetic.Model.divisorModulus D = Nat.lcmUpto D := rfl

/-- Both densities count the same union of divisibility classes. -/
theorem divisor_density_eq_octave_density (D : ℕ) :
    LambertDigits.Arithmetic.Model.divisorDensity D = LambertDigits.Averages.octaveDensity D := by
  simp only [LambertDigits.Arithmetic.Model.divisorDensity, LambertDigits.Averages.octaveDensity,
    divisor_modulus_eq_lcm_upto, mem_Ioc, and_assoc]

theorem divisor_density_nonneg (D : ℕ) : 0 ≤ LambertDigits.Arithmetic.Model.divisorDensity D := by
  rw [divisor_density_eq_octave_density]
  exact LambertDigits.Averages.octaveDensity_nonneg D

theorem divisor_density_loglog_tendsto :
    Tendsto (fun D : ℕ => LambertDigits.Arithmetic.Model.divisorDensity D * log (log D)) atTop (𝓝 0) := by
  simpa only [divisor_density_eq_octave_density] using
    LambertDigits.Averages.tendsto_octaveDensity_mul_loglog

theorem divisor_density_tendsto : Tendsto LambertDigits.Arithmetic.Model.divisorDensity atTop (𝓝 0) := by
  have hf : LambertDigits.Arithmetic.Model.divisorDensity = LambertDigits.Averages.octaveDensity :=
    funext divisor_density_eq_octave_density
  rw [hf]
  exact LambertDigits.Averages.tendsto_octaveDensity

/-- Exactly the limit needed for a logarithmic single-remainder budget. -/
theorem divisor_density_remainder_budget_tendsto :
    Tendsto (fun D : ℕ => LambertDigits.Arithmetic.Model.divisorDensity D * (1 + log (log D)))
      atTop (𝓝 0) := by
  simpa only [mul_add, mul_one, add_zero] using
    divisor_density_tendsto.add divisor_density_loglog_tendsto

#print axioms divisor_density_eq_octave_density
#print axioms divisor_density_remainder_budget_tendsto

end LambertDigits.Foundations.Entropy
end
end ExampleArithmetic_015
