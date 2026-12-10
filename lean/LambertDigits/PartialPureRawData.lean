import LambertDigits.ResonanceVocabulary
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Partially active pure data without exponential growth fields

Paper  `def:res-pure` and `eq:partial-data`.
The records below retain exactly the pure data and the active prime set.
The polynomial bound on unit marks and the linear bound on exponents
supply the exponential witnesses required by the existing implementation.
The construction uses no full-activity assumption and preserves every
local value, exponent, mark, coefficient and active density.
-/

noncomputable section
open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical BigOperators Topology NNReal ENNReal

namespace LambertDigits

/-- Paper  def:res-pure and eq:partial-data. The local factors and
active prime set, before adding the derived exponential growth witnesses.
-/
structure PartialLocalRawFactors (a : ℕ) where
  two_le_a : 2 ≤ a
  S₀ : Finset ℕ
  S₀_prime : ∀ p ∈ S₀, Nat.Prime p
  P₀ : Set ℕ
  P₀_prime : ∀ p ∈ P₀, Nat.Prime p
  P₀_disjoint : ∀ p ∈ P₀, p ∉ S₀
  G : ℕ → ℕ → ℤ
  H : ℕ → ℕ → ℤ
  G_zero : ∀ p : ℕ, Nat.Prime p → p ∉ S₀ → G p 0 = 1
  G_one_active : ∀ p ∈ P₀, G p 1 = a
  G_one_inactive : ∀ p : ℕ, Nat.Prime p → p ∉ S₀ → p ∉ P₀ → G p 1 = 1
  H_zero : ∀ p ∈ S₀, H p 0 ≠ 0
  κ₀ : ℝ
  κ₀_pos : 0 < κ₀
  active_mertens : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P₀ κ₀

/-- Paper  def:res-pure and eq:partial-data. Forget the six
exponential fields while retaining every local factor and activity datum.
-/
def PartialLocalRawFactors.ofPackaged {a : ℕ} (f : PartialLocalFactors a) :
    PartialLocalRawFactors a where
  two_le_a := f.two_le_a
  S₀ := f.S₀
  S₀_prime := f.S₀_prime
  P₀ := f.P₀
  P₀_prime := f.P₀_prime
  P₀_disjoint := f.P₀_disjoint
  G := f.G
  H := f.H
  G_zero := f.G_zero
  G_one_active := f.G_one_active
  G_one_inactive := f.G_one_inactive
  H_zero := f.H_zero
  κ₀ := f.κ₀
  κ₀_pos := f.κ₀_pos
  active_mertens := f.active_mertens

/-- Paper  def:res-pure and eq:partial-data. The actual local factor.
-/
def PartialLocalRawFactors.localFactor {a : ℕ} (d : PartialLocalRawFactors a)
    (p v : ℕ) : ℤ := if p ∈ d.S₀ then d.H p v else d.G p v

/-- Paper  def:res-pure and eq:partial-data. The actual coefficient product.
-/
def PartialLocalRawFactors.coeff {a : ℕ} (d : PartialLocalRawFactors a) (n : ℕ) : ℤ :=
  (∏ p ∈ d.S₀, d.H p (n.factorization p)) *
    ∏ p ∈ n.factorization.support \ d.S₀, d.G p (n.factorization p)

/-- Paper  def:res-pure and eq:partial-data. The literal partially
active pure assumptions, retaining the polynomial purity constant.
-/
structure PartialPureRawData (c t : ℕ) where
  two_le_c : 2 ≤ c
  one_le_t : 1 ≤ t
  factors : PartialLocalRawFactors (c ^ t)
  e : ℕ → ℕ → ℕ
  u : ℕ → ℕ → ℤ
  factor : ∀ p : ℕ, Nat.Prime p → ∀ v : ℕ,
    factors.localFactor p v = (c : ℤ) ^ e p v * u p v
  zero : ∀ p : ℕ, Nat.Prime p → ∀ v : ℕ,
    factors.localFactor p v = 0 → e p v = 0 ∧ u p v = 0
  unit : ∀ p : ℕ, Nat.Prime p → ∀ v : ℕ,
    factors.localFactor p v ≠ 0 → Nat.Coprime (u p v).natAbs c
  ordinary_zero : ∀ p : ℕ, Nat.Prime p → p ∉ factors.S₀ → e p 0 = 0 ∧ u p 0 = 1
  ordinary_one_active : ∀ p ∈ factors.P₀, e p 1 = t ∧ u p 1 = 1
  ordinary_one_inactive : ∀ p : ℕ, Nat.Prime p → p ∉ factors.S₀ →
    p ∉ factors.P₀ → e p 1 = 0 ∧ u p 1 = 1
  C : ℝ
  one_le_C : 1 ≤ C
  exponent_ordinary : ∀ p : ℕ, Nat.Prime p → p ∉ factors.S₀ → ∀ v : ℕ,
    (e p v : ℝ) ≤ C * v
  exponent_exceptional : ∀ p ∈ factors.S₀, ∀ v : ℕ,
    (e p v : ℝ) ≤ e p 0 + C * v
  unit_growth : ∀ p : ℕ, Nat.Prime p → ∀ v : ℕ,
    |(u p v : ℝ)| ≤ C * (1 + (v : ℝ)) ^ C

/-- Paper  def:res-pure and eq:partial-data. The complete original exponent.
-/
def PartialPureRawData.exponent {c t : ℕ} (d : PartialPureRawData c t) (n : ℕ) : ℕ :=
  (∑ p ∈ d.factors.S₀, d.e p (n.factorization p)) +
    ∑ p ∈ n.factorization.support \ d.factors.S₀, d.e p (n.factorization p)

/-- Paper  def:res-pure and eq:partial-data. The complete signed unit mark.
-/
def PartialPureRawData.unitMark {c t : ℕ} (d : PartialPureRawData c t) (n : ℕ) : ℤ :=
  (∏ p ∈ d.factors.S₀, d.u p (n.factorization p)) *
    ∏ p ∈ n.factorization.support \ d.factors.S₀, d.u p (n.factorization p)

namespace PartialPureRawData

/-- Paper  def:res-pure and eq:partial-data. The original coefficient product.
-/
def coeff {c t : ℕ} (d : PartialPureRawData c t) : ℕ → ℤ := d.factors.coeff

/-- Paper  def:res-pure and eq:partial-data, an integer exponent for the packaging bound.
-/
def growthDegree {c t : ℕ} (d : PartialPureRawData c t) : ℕ := max 1 ⌈d.C⌉₊

/-- Paper  def:res-pure and eq:partial-data, a common exponential packaging base.
-/
def growthBase {c t : ℕ} (d : PartialPureRawData c t) : ℕ :=
  max 2 (((c * 2) ^ d.growthDegree) * d.growthDegree)

/-- Paper  def:res-pure and eq:partial-data, an integer growth exponent.
-/
theorem growthDegree_one_le {c t : ℕ} (d : PartialPureRawData c t) :
    1 ≤ d.growthDegree := le_max_left _ _

/-- Paper  def:res-pure and eq:partial-data, rounding the polynomial exponent upward.
-/
theorem coefficient_le_growthDegree {c t : ℕ} (d : PartialPureRawData c t) :
    d.C ≤ (d.growthDegree : ℝ) := by
  exact (Nat.le_ceil d.C).trans (by exact_mod_cast (le_max_right 1 ⌈d.C⌉₊))

/-- Paper  def:res-pure and eq:partial-data, polynomial marks have a uniform exponential bound.
-/
theorem unit_growth_exponential {c t : ℕ} (d : PartialPureRawData c t)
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

/-- Paper  def:res-pure and eq:partial-data, the ordinary exponential local bound.
-/
theorem ordinary_growth {c t : ℕ} (d : PartialPureRawData c t)
    (p : ℕ) (hp : p.Prime) (hn : p ∉ d.factors.S₀) (v : ℕ) :
    |(d.factors.G p v : ℝ)| ≤ (d.growthBase : ℝ) ^ v := by
  by_cases hv : v = 0
  · subst v
    simp only [d.factors.G_zero p hp hn, Int.cast_one, abs_one, pow_zero, le_refl]
  have hvpos : 0 < v := Nat.pos_of_ne_zero hv
  have hc : (1 : ℝ) ≤ c := by
    exact_mod_cast (by have := d.two_le_c; omega : 1 ≤ c)
  have hM : (1 : ℝ) ≤ d.growthDegree := by exact_mod_cast d.growthDegree_one_le
  have he : d.e p v ≤ d.growthDegree * v := by
    have h := (d.exponent_ordinary p hp hn v).trans
      (mul_le_mul_of_nonneg_right d.coefficient_le_growthDegree (Nat.cast_nonneg v))
    exact_mod_cast h
  have hf : (d.factors.G p v : ℝ) = (c : ℝ) ^ d.e p v * (d.u p v : ℝ) := by
    have h := d.factor p hp v
    rw [PartialLocalRawFactors.localFactor, if_neg hn] at h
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

/-- Paper  def:res-pure and eq:partial-data, exceptional factors retain their initial exponent.
-/
theorem exceptional_growth {c t : ℕ} (d : PartialPureRawData c t)
    (p : ℕ) (hp : p ∈ d.factors.S₀) (v : ℕ) :
    |(d.factors.H p v : ℝ)| ≤ ((c : ℝ) ^ d.e p 0 * (d.growthDegree : ℝ)) *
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
  have hf : (d.factors.H p v : ℝ) = (c : ℝ) ^ d.e p v * (d.u p v : ℝ) := by
    have h := d.factor p (d.factors.S₀_prime p hp) v
    rw [PartialLocalRawFactors.localFactor, if_pos hp] at h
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
      mul_le_mul hcp (d.unit_growth_exponential p (d.factors.S₀_prime p hp) v)
        (abs_nonneg _) (by positivity)
    _ = ((c : ℝ) ^ d.e p 0 * (d.growthDegree : ℝ)) *
        (((c : ℝ) * 2) ^ d.growthDegree) ^ v := by
      simp only [mul_pow]
      ring
    _ ≤ ((c : ℝ) ^ d.e p 0 * (d.growthDegree : ℝ)) *
        (d.growthBase : ℝ) ^ v := by gcongr

/-- Paper  def:res-pure and eq:partial-data. Construct the derived
exponential witnesses without changing any of the supplied pure data.
-/
def toPartialPureData {c t : ℕ} (d : PartialPureRawData c t) :
    PartialPureData c t where
  two_le_c := d.two_le_c
  one_le_t := d.one_le_t
  factors := {
    two_le_a := d.factors.two_le_a
    S₀ := d.factors.S₀
    S₀_prime := d.factors.S₀_prime
    P₀ := d.factors.P₀
    P₀_prime := d.factors.P₀_prime
    P₀_disjoint := d.factors.P₀_disjoint
    G := d.factors.G
    H := d.factors.H
    G_zero := d.factors.G_zero
    G_one_active := d.factors.G_one_active
    G_one_inactive := d.factors.G_one_inactive
    H_zero := d.factors.H_zero
    K := d.growthBase
    two_le_K := by
      exact_mod_cast (le_max_left 2 (((c * 2) ^ d.growthDegree) * d.growthDegree))
    C := fun p => (c : ℝ) ^ d.e p 0 * (d.growthDegree : ℝ)
    one_le_C := by
      intro p hp
      have hc : (1 : ℝ) ≤ c := by
        exact_mod_cast (by have := d.two_le_c; omega : 1 ≤ c)
      have hcp : (1 : ℝ) ≤ (c : ℝ) ^ d.e p 0 := one_le_pow₀ hc
      have hM : (1 : ℝ) ≤ d.growthDegree := by exact_mod_cast d.growthDegree_one_le
      nlinarith
    G_growth := d.ordinary_growth
    H_growth := d.exceptional_growth
    κ₀ := d.factors.κ₀
    κ₀_pos := d.factors.κ₀_pos
    active_mertens := d.factors.active_mertens }
  e := d.e
  u := d.u
  factor := d.factor
  zero := d.zero
  unit := d.unit
  ordinary_zero := d.ordinary_zero
  ordinary_one_active := d.ordinary_one_active
  ordinary_one_inactive := d.ordinary_one_inactive
  C := d.C
  one_le_C := d.one_le_C
  exponent_ordinary := d.exponent_ordinary
  exponent_exceptional := d.exponent_exceptional
  unit_growth := d.unit_growth

/-- Paper  def:res-pure and eq:partial-data. Forget only the six
derived exponential fields of an existing packaged dataset.
-/
def ofPartialPureData {c t : ℕ} (d : PartialPureData c t) :
    PartialPureRawData c t where
  two_le_c := d.two_le_c
  one_le_t := d.one_le_t
  factors := PartialLocalRawFactors.ofPackaged d.factors
  e := d.e
  u := d.u
  factor := d.factor
  zero := d.zero
  unit := d.unit
  ordinary_zero := d.ordinary_zero
  ordinary_one_active := d.ordinary_one_active
  ordinary_one_inactive := d.ordinary_one_inactive
  C := d.C
  one_le_C := d.one_le_C
  exponent_ordinary := d.exponent_ordinary
  exponent_exceptional := d.exponent_exceptional
  unit_growth := d.unit_growth

/-- Paper  def:res-pure and eq:partial-data. Use a prescribed
exponential package for exactly the same raw factors, as needed for the
canonical Galois factors; the pure data are retained unchanged.
-/
def toPartialPureDataWithFactors {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    PartialPureData c t := by
  have hS : f.S₀ = d.factors.S₀ :=
    congrArg (fun x : PartialLocalRawFactors (c ^ t) => x.S₀) h
  have hP : f.P₀ = d.factors.P₀ :=
    congrArg (fun x : PartialLocalRawFactors (c ^ t) => x.P₀) h
  have hlocal : f.localFactor = d.factors.localFactor := by
    change (PartialLocalRawFactors.ofPackaged f).localFactor = d.factors.localFactor
    rw [h]
  exact {
    two_le_c := d.two_le_c
    one_le_t := d.one_le_t
    factors := f
    e := d.e
    u := d.u
    factor := by simpa only [hlocal] using d.factor
    zero := by simpa only [hlocal] using d.zero
    unit := by simpa only [hlocal] using d.unit
    ordinary_zero := by simpa only [hS] using d.ordinary_zero
    ordinary_one_active := by simpa only [hP] using d.ordinary_one_active
    ordinary_one_inactive := by simpa only [hS, hP] using d.ordinary_one_inactive
    C := d.C
    one_le_C := d.one_le_C
    exponent_ordinary := by simpa only [hS] using d.exponent_ordinary
    exponent_exceptional := by simpa only [hS] using d.exponent_exceptional
    unit_growth := d.unit_growth }

/-- Paper  def:res-pure and eq:partial-data. The prescribed
factor package is retained literally, including its derived witnesses.
-/
theorem toPartialPureDataWithFactors_factors {c t : ℕ}
    (d : PartialPureRawData c t) (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    (d.toPartialPureDataWithFactors f h).factors = f := rfl

/-- Paper  def:res-pure and eq:partial-data. Any exponential
packaging of the same raw factors recovers the complete original raw data.
-/
theorem of_toPartialPureDataWithFactors {c t : ℕ}
    (d : PartialPureRawData c t) (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    ofPartialPureData (d.toPartialPureDataWithFactors f h) = d := by
  cases d
  cases h
  rfl

/-- Paper  def:res-pure and eq:partial-data. The complete raw
record is recovered after constructing and forgetting growth witnesses.
-/
theorem of_toPartialPureData {c t : ℕ} (d : PartialPureRawData c t) :
    ofPartialPureData d.toPartialPureData = d := rfl

/-- Paper  def:res-pure and eq:partial-data. Forgetting the derived
fields of the packaged factors recovers all original factor data.
-/
theorem toPartialPureData_rawFactors {c t : ℕ} (d : PartialPureRawData c t) :
    PartialLocalRawFactors.ofPackaged (partialFactors d.toPartialPureData) =
      d.factors := rfl

/-- Paper  def:res-pure and eq:partial-data. Packaging preserves localFactor.
-/
theorem toPartialPureData_localFactor {c t : ℕ} (d : PartialPureRawData c t) :
    d.toPartialPureData.factors.localFactor = d.factors.localFactor := rfl

/-- Paper  def:res-pure and eq:partial-data. Packaging preserves ordinaryFactors.
-/
theorem toPartialPureData_ordinaryFactors {c t : ℕ} (d : PartialPureRawData c t) :
    d.toPartialPureData.factors.G = d.factors.G := rfl

/-- Paper  def:res-pure and eq:partial-data. Packaging preserves exceptionalFactors.
-/
theorem toPartialPureData_exceptionalFactors {c t : ℕ} (d : PartialPureRawData c t) :
    d.toPartialPureData.factors.H = d.factors.H := rfl

/-- Paper  def:res-pure and eq:partial-data. Packaging preserves exceptionalSet.
-/
theorem toPartialPureData_exceptionalSet {c t : ℕ} (d : PartialPureRawData c t) :
    d.toPartialPureData.factors.S₀ = d.factors.S₀ := rfl

/-- Paper  def:res-pure and eq:partial-data. Packaging preserves activePrimeSet.
-/
theorem toPartialPureData_activePrimeSet {c t : ℕ} (d : PartialPureRawData c t) :
    activePrimeSet d.toPartialPureData = d.factors.P₀ := rfl

/-- Paper  def:res-pure and eq:partial-data. Packaging preserves activeDensity.
-/
theorem toPartialPureData_activeDensity {c t : ℕ} (d : PartialPureRawData c t) :
    activeDensity d.toPartialPureData = d.factors.κ₀ := rfl

/-- Paper  def:res-pure and eq:partial-data. Packaging preserves localExponents.
-/
theorem toPartialPureData_localExponents {c t : ℕ} (d : PartialPureRawData c t) :
    d.toPartialPureData.e = d.e := rfl

/-- Paper  def:res-pure and eq:partial-data. Packaging preserves localUnitMarks.
-/
theorem toPartialPureData_localUnitMarks {c t : ℕ} (d : PartialPureRawData c t) :
    d.toPartialPureData.u = d.u := rfl

/-- Paper  def:res-pure and eq:partial-data. Packaging preserves purityConstant.
-/
theorem toPartialPureData_purityConstant {c t : ℕ} (d : PartialPureRawData c t) :
    d.toPartialPureData.C = d.C := rfl

/-- Paper  def:res-pure and eq:partial-data. Packaging preserves coefficients.
-/
theorem toPartialPureData_coefficients {c t : ℕ} (d : PartialPureRawData c t) :
    partialCoefficients d.toPartialPureData = d.coeff := rfl

/-- Paper  def:res-pure and eq:partial-data. Packaging preserves exponent.
-/
theorem toPartialPureData_exponent {c t : ℕ} (d : PartialPureRawData c t) :
    partialExponent d.toPartialPureData = d.exponent := rfl

/-- Paper  def:res-pure and eq:partial-data. Packaging preserves unitMark.
-/
theorem toPartialPureData_unitMark {c t : ℕ} (d : PartialPureRawData c t) :
    partialUnitMark d.toPartialPureData = d.unitMark := rfl

/-- Paper  def:res-pure and eq:partial-data. `partialCoefficients` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_partialCoefficients {c t : ℕ} (d : PartialPureData c t) :
    partialCoefficients (ofPartialPureData d).toPartialPureData = partialCoefficients d := rfl

/-- Paper  def:res-pure and eq:partial-data. `activePrimeSet` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_activePrimeSet {c t : ℕ} (d : PartialPureData c t) :
    activePrimeSet (ofPartialPureData d).toPartialPureData = activePrimeSet d := rfl

/-- Paper  def:res-pure and eq:partial-data. `activeDensity` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_activeDensity {c t : ℕ} (d : PartialPureData c t) :
    activeDensity (ofPartialPureData d).toPartialPureData = activeDensity d := rfl

/-- Paper  def:res-pure and eq:partial-data. `partialExponent` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_partialExponent {c t : ℕ} (d : PartialPureData c t) :
    partialExponent (ofPartialPureData d).toPartialPureData = partialExponent d := rfl

/-- Paper  def:res-pure and eq:partial-data. `partialUnitMark` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_partialUnitMark {c t : ℕ} (d : PartialPureData c t) :
    partialUnitMark (ofPartialPureData d).toPartialPureData = partialUnitMark d := rfl

/-- Paper  def:res-pure and eq:partial-data. `partialMarkDensity` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_partialMarkDensity {c t : ℕ} (d : PartialPureData c t) :
    partialMarkDensity (ofPartialPureData d).toPartialPureData = partialMarkDensity d := rfl

/-- Paper  def:res-pure and eq:partial-data. `partialClassDensity` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_partialClassDensity {c t : ℕ} (d : PartialPureData c t) :
    partialClassDensity (ofPartialPureData d).toPartialPureData = partialClassDensity d := rfl

/-- Paper  def:res-pure and eq:partial-data. `partialSupportDensity` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_partialSupportDensity {c t : ℕ} (d : PartialPureData c t) :
    partialSupportDensity (ofPartialPureData d).toPartialPureData = partialSupportDensity d := rfl

/-- Paper  def:res-pure and eq:partial-data. `partialRate` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_partialRate {c t : ℕ} (d : PartialPureData c t) :
    partialRate (ofPartialPureData d).toPartialPureData = partialRate d := rfl

/-- Paper  def:res-pure and eq:partial-data. `partialCircleMeasure` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_partialCircleMeasure {c t : ℕ} (d : PartialPureData c t) :
    partialCircleMeasure (ofPartialPureData d).toPartialPureData = partialCircleMeasure d := rfl

/-- Paper  def:res-pure and eq:partial-data. `partialCircleLaw` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_partialCircleLaw {c t : ℕ} (d : PartialPureData c t) :
    partialCircleLaw (ofPartialPureData d).toPartialPureData = partialCircleLaw d := rfl

/-- Paper  def:res-pure and eq:partial-data. `partialWordMass` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_partialWordMass {c t : ℕ} (d : PartialPureData c t) :
    partialWordMass (ofPartialPureData d).toPartialPureData = partialWordMass d := rfl

/-- Paper  def:res-pure and eq:partial-data. `partialAllScaleLaw` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_partialAllScaleLaw {c t : ℕ} (d : PartialPureData c t) :
    partialAllScaleLaw (ofPartialPureData d).toPartialPureData = partialAllScaleLaw d := rfl

/-- Paper  def:res-pure and eq:partial-data. `partialPhaseWordLaw` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_partialPhaseWordLaw {c t : ℕ} (d : PartialPureData c t) :
    partialPhaseWordLaw (ofPartialPureData d).toPartialPureData = partialPhaseWordLaw d := rfl

/-- Paper  def:res-pure and eq:partial-data. `partialWordLaw` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_partialWordLaw {c t : ℕ} (d : PartialPureData c t) :
    partialWordLaw (ofPartialPureData d).toPartialPureData = partialWordLaw d := rfl

/-- Paper  def:res-pure and eq:partial-data. `JointCountingLaw` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_JointCountingLaw {c t : ℕ} (d : PartialPureData c t) :
    JointCountingLaw (ofPartialPureData d).toPartialPureData = JointCountingLaw d := rfl

/-- Paper  def:res-pure and eq:partial-data. `arithmeticCountingConclusion` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_arithmeticCountingConclusion {c t : ℕ} (d : PartialPureData c t) :
    arithmeticCountingConclusion (ofPartialPureData d).toPartialPureData = arithmeticCountingConclusion d := rfl

/-- Paper  def:res-pure and eq:partial-data. `partialPaperExcess` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_partialPaperExcess {c t : ℕ} (d : PartialPureData c t) :
    partialPaperExcess (ofPartialPureData d).toPartialPureData = partialPaperExcess d := rfl

/-- Paper  def:res-pure and eq:partial-data. `partialUnitClasses` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_partialUnitClasses {c t : ℕ} (d : PartialPureData c t) :
    partialUnitClasses (ofPartialPureData d).toPartialPureData = partialUnitClasses d := rfl

/-- Paper  def:res-pure and eq:partial-data. `partialCollision` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_partialCollision {c t : ℕ} (d : PartialPureData c t) :
    partialCollision (ofPartialPureData d).toPartialPureData = partialCollision d := rfl

/-- Paper  def:res-pure and eq:partial-data. `partialCollisionConstant` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_partialCollisionConstant {c t : ℕ} (d : PartialPureData c t) :
    partialCollisionConstant (ofPartialPureData d).toPartialPureData = partialCollisionConstant d := rfl

/-- Paper  def:res-pure and eq:partial-data. `partialCumulativePairs` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_partialCumulativePairs {c t : ℕ} (d : PartialPureData c t) :
    partialCumulativePairs (ofPartialPureData d).toPartialPureData = partialCumulativePairs d := rfl

/-- Paper  def:res-pure and eq:partial-data. `partialTotalCollisionConstant` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_partialTotalCollisionConstant {c t : ℕ} (d : PartialPureData c t) :
    partialTotalCollisionConstant (ofPartialPureData d).toPartialPureData = partialTotalCollisionConstant d := rfl

/-- Paper  def:res-pure and eq:partial-data. `partialClassCumulativeLimits` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_partialClassCumulativeLimits {c t : ℕ} (d : PartialPureData c t) :
    partialClassCumulativeLimits (ofPartialPureData d).toPartialPureData = partialClassCumulativeLimits d := rfl

/-- Paper  def:res-pure and eq:partial-data. `partialClassDyadicLimits` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_partialClassDyadicLimits {c t : ℕ} (d : PartialPureData c t) :
    partialClassDyadicLimits (ofPartialPureData d).toPartialPureData = partialClassDyadicLimits d := rfl

/-- Paper  def:res-pure and eq:partial-data. `partialResiduePredicate` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_partialResiduePredicate {c t : ℕ} (d : PartialPureData c t) :
    partialResiduePredicate (ofPartialPureData d).toPartialPureData = partialResiduePredicate d := rfl

/-- Paper  def:res-pure and eq:partial-data. `partialMarkLabel` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_partialMarkLabel {c t : ℕ} (d : PartialPureData c t) :
    partialMarkLabel (ofPartialPureData d).toPartialPureData = partialMarkLabel d := rfl

/-- Paper  def:res-pure and eq:partial-data. `partialNaturalConclusion` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_partialNaturalConclusion {c t : ℕ} (d : PartialPureData c t) :
    partialNaturalConclusion (ofPartialPureData d).toPartialPureData = partialNaturalConclusion d := rfl

/-- Paper  def:res-pure and eq:partial-data. `sourcePairLimits` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_sourcePairLimits {c t : ℕ} (d : PartialPureData c t) :
    sourcePairLimits (ofPartialPureData d).toPartialPureData = sourcePairLimits d := rfl

/-- Paper  def:res-pure and eq:partial-data. `localDensityConclusion` depends only
on the raw data, independently of the stored exponential growth witnesses.
-/
theorem repackage_localDensityConclusion {c t : ℕ} (d : PartialPureData c t) :
    localDensityConclusion (ofPartialPureData d).toPartialPureData = localDensityConclusion d := rfl

/-- Paper  def:res-pure and eq:partial-data. The activity condition
is independent of the stored exponential growth witnesses.
-/
theorem repackage_admissibleActivity {c t : ℕ} (d : PartialPureData c t)
    (C_AS : ℝ) :
    admissibleActivity C_AS (ofPartialPureData d).toPartialPureData =
      admissibleActivity C_AS d := rfl

/-- Paper  def:res-pure and eq:partial-data. All original natural
laws have the same meaning after replacing only exponential witnesses.
-/
theorem repackage_OriginalNaturalLaws {c t : ℕ} (d : PartialPureData c t)
    (r : ℕ) :
    OriginalNaturalLaws (ofPartialPureData d).toPartialPureData r ↔
      OriginalNaturalLaws d r := by
  constructor <;> intro h
  · exact ⟨h.jointCounting, h.allScale, h.phaseWords, h.words,
      h.positivePhaseMass, h.positiveMeanMass, h.modelProperties, h.notNormal⟩
  · exact ⟨h.jointCounting, h.allScale, h.phaseWords, h.words,
      h.positivePhaseMass, h.positiveMeanMass, h.modelProperties, h.notNormal⟩

/-- Paper  def:res-pure and eq:partial-data. `partialCoefficients` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_partialCoefficients {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    partialCoefficients (d.toPartialPureDataWithFactors f h) =
      partialCoefficients d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_partialCoefficients (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `activePrimeSet` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_activePrimeSet {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    activePrimeSet (d.toPartialPureDataWithFactors f h) =
      activePrimeSet d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_activePrimeSet (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `activeDensity` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_activeDensity {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    activeDensity (d.toPartialPureDataWithFactors f h) =
      activeDensity d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_activeDensity (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `partialExponent` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_partialExponent {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    partialExponent (d.toPartialPureDataWithFactors f h) =
      partialExponent d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_partialExponent (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `partialUnitMark` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_partialUnitMark {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    partialUnitMark (d.toPartialPureDataWithFactors f h) =
      partialUnitMark d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_partialUnitMark (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `partialMarkDensity` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_partialMarkDensity {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    partialMarkDensity (d.toPartialPureDataWithFactors f h) =
      partialMarkDensity d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_partialMarkDensity (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `partialClassDensity` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_partialClassDensity {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    partialClassDensity (d.toPartialPureDataWithFactors f h) =
      partialClassDensity d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_partialClassDensity (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `partialSupportDensity` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_partialSupportDensity {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    partialSupportDensity (d.toPartialPureDataWithFactors f h) =
      partialSupportDensity d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_partialSupportDensity (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `partialRate` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_partialRate {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    partialRate (d.toPartialPureDataWithFactors f h) =
      partialRate d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_partialRate (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `partialCircleMeasure` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_partialCircleMeasure {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    partialCircleMeasure (d.toPartialPureDataWithFactors f h) =
      partialCircleMeasure d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_partialCircleMeasure (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `partialCircleLaw` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_partialCircleLaw {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    partialCircleLaw (d.toPartialPureDataWithFactors f h) =
      partialCircleLaw d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_partialCircleLaw (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `partialWordMass` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_partialWordMass {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    partialWordMass (d.toPartialPureDataWithFactors f h) =
      partialWordMass d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_partialWordMass (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `partialAllScaleLaw` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_partialAllScaleLaw {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    partialAllScaleLaw (d.toPartialPureDataWithFactors f h) =
      partialAllScaleLaw d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_partialAllScaleLaw (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `partialPhaseWordLaw` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_partialPhaseWordLaw {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    partialPhaseWordLaw (d.toPartialPureDataWithFactors f h) =
      partialPhaseWordLaw d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_partialPhaseWordLaw (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `partialWordLaw` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_partialWordLaw {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    partialWordLaw (d.toPartialPureDataWithFactors f h) =
      partialWordLaw d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_partialWordLaw (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `JointCountingLaw` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_JointCountingLaw {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    JointCountingLaw (d.toPartialPureDataWithFactors f h) =
      JointCountingLaw d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_JointCountingLaw (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `arithmeticCountingConclusion` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_arithmeticCountingConclusion {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    arithmeticCountingConclusion (d.toPartialPureDataWithFactors f h) =
      arithmeticCountingConclusion d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_arithmeticCountingConclusion (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `partialPaperExcess` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_partialPaperExcess {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    partialPaperExcess (d.toPartialPureDataWithFactors f h) =
      partialPaperExcess d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_partialPaperExcess (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `partialUnitClasses` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_partialUnitClasses {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    partialUnitClasses (d.toPartialPureDataWithFactors f h) =
      partialUnitClasses d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_partialUnitClasses (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `partialCollision` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_partialCollision {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    partialCollision (d.toPartialPureDataWithFactors f h) =
      partialCollision d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_partialCollision (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `partialCollisionConstant` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_partialCollisionConstant {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    partialCollisionConstant (d.toPartialPureDataWithFactors f h) =
      partialCollisionConstant d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_partialCollisionConstant (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `partialCumulativePairs` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_partialCumulativePairs {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    partialCumulativePairs (d.toPartialPureDataWithFactors f h) =
      partialCumulativePairs d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_partialCumulativePairs (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `partialTotalCollisionConstant` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_partialTotalCollisionConstant {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    partialTotalCollisionConstant (d.toPartialPureDataWithFactors f h) =
      partialTotalCollisionConstant d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_partialTotalCollisionConstant (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `partialClassCumulativeLimits` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_partialClassCumulativeLimits {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    partialClassCumulativeLimits (d.toPartialPureDataWithFactors f h) =
      partialClassCumulativeLimits d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_partialClassCumulativeLimits (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `partialClassDyadicLimits` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_partialClassDyadicLimits {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    partialClassDyadicLimits (d.toPartialPureDataWithFactors f h) =
      partialClassDyadicLimits d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_partialClassDyadicLimits (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `partialResiduePredicate` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_partialResiduePredicate {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    partialResiduePredicate (d.toPartialPureDataWithFactors f h) =
      partialResiduePredicate d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_partialResiduePredicate (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `partialMarkLabel` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_partialMarkLabel {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    partialMarkLabel (d.toPartialPureDataWithFactors f h) =
      partialMarkLabel d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_partialMarkLabel (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `partialNaturalConclusion` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_partialNaturalConclusion {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    partialNaturalConclusion (d.toPartialPureDataWithFactors f h) =
      partialNaturalConclusion d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_partialNaturalConclusion (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `sourcePairLimits` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_sourcePairLimits {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    sourcePairLimits (d.toPartialPureDataWithFactors f h) =
      sourcePairLimits d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_sourcePairLimits (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. `localDensityConclusion` is unchanged
when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_localDensityConclusion {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) :
    localDensityConclusion (d.toPartialPureDataWithFactors f h) =
      localDensityConclusion d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_localDensityConclusion (d.toPartialPureDataWithFactors f h)).symm

/-- Paper  def:res-pure and eq:partial-data. Admissible activity
is unchanged when the same raw factors use a prescribed exponential package.
-/
theorem withFactors_admissibleActivity {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) (C_AS : ℝ) :
    admissibleActivity C_AS (d.toPartialPureDataWithFactors f h) =
      admissibleActivity C_AS d.toPartialPureData := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_admissibleActivity (d.toPartialPureDataWithFactors f h) C_AS).symm

/-- Paper  def:res-pure and eq:partial-data. The complete natural
law conclusion is independent of the chosen exponential package.
-/
theorem withFactors_OriginalNaturalLaws {c t : ℕ} (d : PartialPureRawData c t)
    (f : PartialLocalFactors (c ^ t))
    (h : PartialLocalRawFactors.ofPackaged f = d.factors) (r : ℕ) :
    OriginalNaturalLaws (d.toPartialPureDataWithFactors f h) r ↔
      OriginalNaturalLaws d.toPartialPureData r := by
  simpa only [of_toPartialPureDataWithFactors] using
    (repackage_OriginalNaturalLaws (d.toPartialPureDataWithFactors f h) r).symm

end PartialPureRawData
end LambertDigits
