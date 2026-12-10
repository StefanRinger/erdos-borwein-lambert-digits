import LambertDigits.Binary.Foundations
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Packaging the literal pure local data of Definition

The paper assumes polynomial growth of the unit marks and linear growth
of the extracted exponents. The existing GeneralLocalData additionally
stores an exponential local bound. This file constructs that bound from
the literal pure assumptions; it introduces no additional growth hypothesis.
All ordinary and exceptional local factors, including H_p(0), are preserved.
-/

noncomputable section
open scoped BigOperators Classical

namespace LambertDigits.Resonance.Natural
open LambertDigits.Binary

/-- Paper: def:res-pure (Definition 3.1), before exponential packaging. -/
structure PureLocalFactors (c t : ℕ) where
  two_le_c : 2 ≤ c
  one_le_t : 1 ≤ t
  S₀ : Finset ℕ
  S₀_prime : ∀ p ∈ S₀, Nat.Prime p
  G : ℕ → ℕ → ℤ
  H : ℕ → ℕ → ℤ
  G_zero : ∀ p : ℕ, Nat.Prime p → p ∉ S₀ → G p 0 = 1
  G_one : ∀ p : ℕ, Nat.Prime p → p ∉ S₀ → G p 1 = (c ^ t : ℕ)
  H_zero : ∀ p ∈ S₀, H p 0 ≠ 0
  e : ℕ → ℕ → ℕ
  u : ℕ → ℕ → ℤ
  factor : ∀ p : ℕ, Nat.Prime p → ∀ v : ℕ,
    (if p ∈ S₀ then H p v else G p v) = (c : ℤ) ^ e p v * u p v
  zero : ∀ p : ℕ, Nat.Prime p → ∀ v : ℕ,
    (if p ∈ S₀ then H p v else G p v) = 0 → e p v = 0 ∧ u p v = 0
  unit : ∀ p : ℕ, Nat.Prime p → ∀ v : ℕ,
    (if p ∈ S₀ then H p v else G p v) ≠ 0 → Nat.Coprime (u p v).natAbs c
  ordinary_zero : ∀ p : ℕ, Nat.Prime p → p ∉ S₀ → e p 0 = 0 ∧ u p 0 = 1
  ordinary_one : ∀ p : ℕ, Nat.Prime p → p ∉ S₀ → e p 1 = t ∧ u p 1 = 1
  C : ℝ
  one_le_C : 1 ≤ C
  exponent_ordinary : ∀ p : ℕ, Nat.Prime p → p ∉ S₀ → ∀ v : ℕ,
    (e p v : ℝ) ≤ C * v
  exponent_exceptional : ∀ p ∈ S₀, ∀ v : ℕ,
    (e p v : ℝ) ≤ e p 0 + C * v
  unit_growth : ∀ p : ℕ, Nat.Prime p → ∀ v : ℕ,
    |(u p v : ℝ)| ≤ C * (1 + (v : ℝ)) ^ C

namespace PureLocalFactors

/-- Paper: def:res-pure (Definition 3.1), the literal coefficient product. -/
def coeff {c t : ℕ} (d : PureLocalFactors c t) (n : ℕ) : ℤ :=
  (∏ p ∈ d.S₀, d.H p (n.factorization p)) *
    ∏ p ∈ n.factorization.support \ d.S₀, d.G p (n.factorization p)

/-- Paper: def:res-pure (Definition 3.1), an integer exponent for the packaging bound. -/
def growthDegree {c t : ℕ} (d : PureLocalFactors c t) : ℕ := max 1 ⌈d.C⌉₊

/-- Paper: def:res-pure (Definition 3.1), a common exponential packaging base. -/
def growthBase {c t : ℕ} (d : PureLocalFactors c t) : ℕ :=
  max 2 (((c * 2) ^ d.growthDegree) * d.growthDegree)

/-- Paper: def:res-pure (Definition 3.1), an integer growth exponent. -/
theorem growthDegree_one_le {c t : ℕ} (d : PureLocalFactors c t) :
    1 ≤ d.growthDegree := le_max_left _ _

/-- Paper: def:res-pure (Definition 3.1), rounding the polynomial exponent upward. -/
theorem coefficient_le_growthDegree {c t : ℕ} (d : PureLocalFactors c t) :
    d.C ≤ (d.growthDegree : ℝ) := by
  exact (Nat.le_ceil d.C).trans (by exact_mod_cast (le_max_right 1 ⌈d.C⌉₊))

/-- Paper: def:res-pure (Definition 3.1), polynomial marks admit a uniform exponential bound. -/
theorem unit_growth_exponential {c t : ℕ} (d : PureLocalFactors c t)
    (p : ℕ) (hp : p.Prime) (v : ℕ) :
    |(d.u p v : ℝ)| ≤ (d.growthDegree : ℝ) * ((2 : ℝ) ^ d.growthDegree) ^ v := by
  have hbase : 1 ≤ 1 + (v : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) v]
  have hpow : (1 + (v : ℝ)) ^ d.C ≤ (1 + (v : ℝ)) ^ d.growthDegree := by
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le hbase d.coefficient_le_growthDegree
  have hv : 1 + (v : ℝ) ≤ (2 : ℝ) ^ v := by
    have hvNat : 1 + v ≤ 2 ^ v := by
      have h := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := v))
      omega
    exact_mod_cast hvNat
  calc
    |(d.u p v : ℝ)| ≤ d.C * (1 + (v : ℝ)) ^ d.C := d.unit_growth p hp v
    _ ≤ (d.growthDegree : ℝ) * (1 + (v : ℝ)) ^ d.growthDegree :=
      mul_le_mul d.coefficient_le_growthDegree hpow
        (Real.rpow_nonneg (by positivity) _) (by positivity)
    _ ≤ (d.growthDegree : ℝ) * ((2 : ℝ) ^ v) ^ d.growthDegree := by gcongr
    _ = (d.growthDegree : ℝ) * ((2 : ℝ) ^ d.growthDegree) ^ v := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm v d.growthDegree]

/-- Paper: def:res-pure (Definition 3.1), the ordinary exponential local bound. -/
theorem ordinary_growth {c t : ℕ} (d : PureLocalFactors c t)
    (p : ℕ) (hp : p.Prime) (hn : p ∉ d.S₀) (v : ℕ) :
    |(d.G p v : ℝ)| ≤ (d.growthBase : ℝ) ^ v := by
  by_cases hv : v = 0
  · subst v
    simp only [d.G_zero p hp hn, Int.cast_one, abs_one, pow_zero, le_refl]
  have hvpos : 0 < v := Nat.pos_of_ne_zero hv
  have hc : (1 : ℝ) ≤ c := by
    exact_mod_cast (by have := d.two_le_c; omega : 1 ≤ c)
  have hM : (1 : ℝ) ≤ d.growthDegree := by exact_mod_cast d.growthDegree_one_le
  have he : d.e p v ≤ d.growthDegree * v := by
    have h := (d.exponent_ordinary p hp hn v).trans
      (mul_le_mul_of_nonneg_right d.coefficient_le_growthDegree (Nat.cast_nonneg v))
    exact_mod_cast h
  have hf : (d.G p v : ℝ) = (c : ℝ) ^ d.e p v * (d.u p v : ℝ) := by
    have h := d.factor p hp v
    rw [if_neg hn] at h
    exact_mod_cast h
  have hcp : (c : ℝ) ^ d.e p v ≤ ((c : ℝ) ^ d.growthDegree) ^ v := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hc he
  have hMp : (d.growthDegree : ℝ) ≤ (d.growthDegree : ℝ) ^ v :=
    le_self_pow₀ hM hv
  have hK : ((c : ℝ) * 2) ^ d.growthDegree * (d.growthDegree : ℝ) ≤
      (d.growthBase : ℝ) := by
    exact_mod_cast (le_max_right 2 (((c * 2) ^ d.growthDegree) * d.growthDegree))
  rw [hf, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (c : ℝ) ^ d.e p v)]
  calc
    (c : ℝ) ^ d.e p v * |(d.u p v : ℝ)| ≤
        ((c : ℝ) ^ d.growthDegree) ^ v *
          ((d.growthDegree : ℝ) * ((2 : ℝ) ^ d.growthDegree) ^ v) :=
      mul_le_mul hcp (d.unit_growth_exponential p hp v) (abs_nonneg _) (by positivity)
    _ ≤ ((c : ℝ) ^ d.growthDegree) ^ v *
          ((d.growthDegree : ℝ) ^ v * ((2 : ℝ) ^ d.growthDegree) ^ v) := by gcongr
    _ = (((c : ℝ) * 2) ^ d.growthDegree * (d.growthDegree : ℝ)) ^ v := by
      simp only [mul_pow]
      ring
    _ ≤ (d.growthBase : ℝ) ^ v := by gcongr

/-- Paper: def:res-pure (Definition 3.1), exceptional factors retain their initial exponent. -/
theorem exceptional_growth {c t : ℕ} (d : PureLocalFactors c t)
    (p : ℕ) (hp : p ∈ d.S₀) (v : ℕ) :
    |(d.H p v : ℝ)| ≤ ((c : ℝ) ^ d.e p 0 * (d.growthDegree : ℝ)) *
      (d.growthBase : ℝ) ^ v := by
  have hc : (1 : ℝ) ≤ c := by
    exact_mod_cast (by have := d.two_le_c; omega : 1 ≤ c)
  have hM : (1 : ℝ) ≤ d.growthDegree := by exact_mod_cast d.growthDegree_one_le
  have he : d.e p v ≤ d.e p 0 + d.growthDegree * v := by
    have hExp := d.exponent_exceptional p hp v
    have hMul :=
      mul_le_mul_of_nonneg_right d.coefficient_le_growthDegree (Nat.cast_nonneg v)
    have h : (d.e p v : ℝ) ≤ (d.e p 0 : ℝ) + (d.growthDegree : ℝ) * v := by
      linarith
    exact_mod_cast h
  have hf : (d.H p v : ℝ) = (c : ℝ) ^ d.e p v * (d.u p v : ℝ) := by
    have h := d.factor p (d.S₀_prime p hp) v
    rw [if_pos hp] at h
    exact_mod_cast h
  have hcp : (c : ℝ) ^ d.e p v ≤
      (c : ℝ) ^ d.e p 0 * ((c : ℝ) ^ d.growthDegree) ^ v := by
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ hc he
  have hK : ((c : ℝ) * 2) ^ d.growthDegree ≤ (d.growthBase : ℝ) := by
    calc
      ((c : ℝ) * 2) ^ d.growthDegree ≤
          ((c : ℝ) * 2) ^ d.growthDegree * (d.growthDegree : ℝ) := by
        nlinarith [pow_nonneg (by positivity : 0 ≤ (c : ℝ) * 2) d.growthDegree]
      _ ≤ (d.growthBase : ℝ) := by
        exact_mod_cast (le_max_right 2 (((c * 2) ^ d.growthDegree) * d.growthDegree))
  rw [hf, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (c : ℝ) ^ d.e p v)]
  calc
    (c : ℝ) ^ d.e p v * |(d.u p v : ℝ)| ≤
        ((c : ℝ) ^ d.e p 0 * ((c : ℝ) ^ d.growthDegree) ^ v) *
          ((d.growthDegree : ℝ) * ((2 : ℝ) ^ d.growthDegree) ^ v) :=
      mul_le_mul hcp (d.unit_growth_exponential p (d.S₀_prime p hp) v)
        (abs_nonneg _) (by positivity)
    _ = ((c : ℝ) ^ d.e p 0 * (d.growthDegree : ℝ)) *
        (((c : ℝ) * 2) ^ d.growthDegree) ^ v := by
      simp only [mul_pow]
      ring
    _ ≤ ((c : ℝ) ^ d.e p 0 * (d.growthDegree : ℝ)) *
        (d.growthBase : ℝ) ^ v := by gcongr

/-- Paper: def:res-pure (Definition 3.1), packaging introduces no growth assumption. -/
def toGeneralLocalData {c t : ℕ} (d : PureLocalFactors c t) :
    GeneralLocalData (c ^ t) where
  two_le_a := d.two_le_c.trans (Nat.le_self_pow (by have := d.one_le_t; omega) c)
  S₀ := d.S₀
  S₀_prime := d.S₀_prime
  G := d.G
  H := d.H
  G_zero := d.G_zero
  G_one := d.G_one
  H_zero := d.H_zero
  K := d.growthBase
  two_le_K := by exact_mod_cast (le_max_left 2 (((c * 2) ^ d.growthDegree) * d.growthDegree))
  C := fun p => (c : ℝ) ^ d.e p 0 * (d.growthDegree : ℝ)
  one_le_C := by
    intro p hp
    have hc : (1 : ℝ) ≤ c := by exact_mod_cast (by have := d.two_le_c; omega : 1 ≤ c)
    have hcp : (1 : ℝ) ≤ (c : ℝ) ^ d.e p 0 := one_le_pow₀ hc
    have hM : (1 : ℝ) ≤ d.growthDegree := by exact_mod_cast d.growthDegree_one_le
    nlinarith
  G_growth := d.ordinary_growth
  H_growth := d.exceptional_growth

/-- Paper: def:res-pure (Definition 3.1), every pure witness is retained. -/
def toPureLocalData {c t : ℕ} (d : PureLocalFactors c t) :
    PureLocalData d.toGeneralLocalData where
  e := d.e
  u := d.u
  factor := d.factor
  zero := d.zero
  unit := d.unit
  ordinary_zero := d.ordinary_zero
  ordinary_one := d.ordinary_one
  C := d.C
  one_le_C := d.one_le_C
  exponent_ordinary := d.exponent_ordinary
  exponent_exceptional := d.exponent_exceptional
  unit_growth := d.unit_growth

/-- Paper: def:res-pure (Definition 3.1), the original coefficients are unchanged. -/
theorem toGeneral_coeff {c t : ℕ} (d : PureLocalFactors c t) (n : ℕ) :
    d.toGeneralLocalData.coeff n = d.coeff n := rfl

/-- Paper: def:res-pure (Definition 3.1), existing packaged witnesses supply raw data. -/
def ofGeneralLocalData {c t : ℕ} (d : GeneralLocalData (c ^ t))
    (s : PureLocalData d) (hc : 2 ≤ c) (ht : 1 ≤ t) : PureLocalFactors c t where
  two_le_c := hc
  one_le_t := ht
  S₀ := d.S₀
  S₀_prime := d.S₀_prime
  G := d.G
  H := d.H
  G_zero := d.G_zero
  G_one := d.G_one
  H_zero := d.H_zero
  e := s.e
  u := s.u
  factor := s.factor
  zero := s.zero
  unit := s.unit
  ordinary_zero := s.ordinary_zero
  ordinary_one := s.ordinary_one
  C := s.C
  one_le_C := s.one_le_C
  exponent_ordinary := s.exponent_ordinary
  exponent_exceptional := s.exponent_exceptional
  unit_growth := s.unit_growth

/-- Paper: def:res-pure (Definition 3.1), reverse packaging retains the series. -/
theorem ofGeneral_coeff {c t : ℕ} (d : GeneralLocalData (c ^ t))
    (s : PureLocalData d) (hc : 2 ≤ c) (ht : 1 ≤ t) (n : ℕ) :
    (ofGeneralLocalData d s hc ht).coeff n = d.coeff n := rfl

#print axioms unit_growth_exponential
#print axioms ordinary_growth
#print axioms exceptional_growth
#print axioms toGeneral_coeff
#print axioms ofGeneral_coeff

end PureLocalFactors
end LambertDigits.Resonance.Natural
