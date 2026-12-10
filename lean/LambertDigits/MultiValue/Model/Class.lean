import LambertDigits.Normality.Divergence.Class
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Multiplicative coefficients with finitely many active values

The active prime classes are
pairwise disjoint; their union has divergent reciprocal sum. Exceptional
factors are retained at valuation zero. No density condition is part of
the class itself.
-/

noncomputable section
open Filter Finset
open scoped Classical Topology BigOperators

namespace LambertDigits.MultiValue.Model

/-- the union of the finitely many active prime classes.
-/
def activePrimes {r : ℕ} (P : Fin r → Set ℕ) : Set ℕ :=
  {p | ∃ b, p ∈ P b}

/-- local factors, their uniform exponential bounds, and
divergence of the union of all active classes. The bound also dominates
the listed values, including values whose prime class is empty.
-/
structure MultiValueData {r : ℕ} (a : Fin r → ℕ) where
  rank_pos : 0 < r
  two_le_value : ∀ b, 2 ≤ a b
  S₀ : Finset ℕ
  S₀_prime : ∀ p ∈ S₀, Nat.Prime p
  P : Fin r → Set ℕ
  P_prime : ∀ b, ∀ p ∈ P b, Nat.Prime p
  P_disjoint : ∀ b, ∀ p ∈ P b, p ∉ S₀
  P_pairwise : Pairwise (fun b c => Disjoint (P b) (P c))
  G : ℕ → ℕ → ℕ
  H : ℕ → ℕ → ℤ
  G_zero : ∀ p, Nat.Prime p → p ∉ S₀ → G p 0 = 1
  G_one_active : ∀ b, ∀ p ∈ P b, G p 1 = a b
  G_one_inactive : ∀ p, Nat.Prime p → p ∉ S₀ →
    p ∉ activePrimes P → G p 1 = 1
  H_zero : ∀ p ∈ S₀, H p 0 ≠ 0
  K : ℝ
  two_le_K : 2 ≤ K
  value_le_K : ∀ b, (a b : ℝ) ≤ K
  C : ℕ → ℝ
  one_le_C : ∀ p ∈ S₀, 1 ≤ C p
  G_growth : ∀ p, Nat.Prime p → p ∉ S₀ → ∀ v,
    (G p v : ℝ) ≤ K ^ v
  H_growth : ∀ p ∈ S₀, ∀ v, |(H p v : ℝ)| ≤ C p * K ^ v
  active_divergence : LambertDigits.Normality.Divergence.ActivePrimeDivergence (activePrimes P)

namespace MultiValueData
variable {r : ℕ} {a : Fin r → ℕ} (d : MultiValueData a)

/-- all active primes, without choosing a pivot class.
-/
abbrev P₀ : Set ℕ := activePrimes d.P

theorem P₀_prime : ∀ p ∈ d.P₀, Nat.Prime p := by
  rintro p ⟨b, hb⟩
  exact d.P_prime b p hb

theorem P₀_disjoint : ∀ p ∈ d.P₀, p ∉ d.S₀ := by
  rintro p ⟨b, hb⟩
  exact d.P_disjoint b p hb

/-- a prime belongs to at most one active class.
-/
theorem class_unique {p : ℕ} {b c : Fin r}
    (hb : p ∈ d.P b) (hc : p ∈ d.P c) : b = c := by
  by_contra hbc
  exact Set.disjoint_left.mp (d.P_pairwise hbc) hb hc

/-- the combined local factor.
-/
def localFactor (p v : ℕ) : ℤ :=
  if p ∈ d.S₀ then d.H p v else (d.G p v : ℤ)

/-- the unnormalized coefficient, including all exceptional
factors at valuation zero. The coefficient at zero remains unused.
-/
def coeff (n : ℕ) : ℤ :=
  (∏ p ∈ d.S₀, d.H p (n.factorization p)) *
    ∏ p ∈ n.factorization.support \ d.S₀, (d.G p (n.factorization p) : ℤ)

@[simp] theorem coeff_one : d.coeff 1 = ∏ p ∈ d.S₀, d.H p 0 := by
  simp [coeff]

theorem coeff_one_ne_zero : d.coeff 1 ≠ 0 := by
  rw [d.coeff_one]
  exact Finset.prod_ne_zero_iff.mpr d.H_zero

/-- the total active mass starts at two.
-/
def activeMass (x : ℝ) : ℝ := LambertDigits.Normality.Divergence.activeMass d.P₀ x

/-- the reciprocal mass of one class.
-/
def classMass (b : Fin r) (x : ℝ) : ℝ :=
  LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum (d.P b) x

theorem activeMass_ge_two (x : ℝ) : 2 ≤ d.activeMass x :=
  LambertDigits.Normality.Divergence.activeMass_ge_two d.P₀ x

theorem activeMass_tendsto_atTop : Tendsto d.activeMass atTop atTop :=
  LambertDigits.Normality.Divergence.activeMass_tendsto_atTop d.active_divergence

theorem active_not_summable :
    ¬ Summable (fun p : d.P₀ => (1 : ℝ) / (p.val : ℝ)) :=
  (LambertDigits.Normality.Divergence.activePrimeDivergence_iff_not_summable d.P₀_prime).mp
    d.active_divergence

/-- an eventual positive fraction of total active mass.
This is equivalent to the strictly positive lower limit of the ratio.
-/
def HasPositiveMassShare (b : Fin r) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, c * d.activeMass x ≤ d.classMass b x

/-- a positive combined share for a set of classes.
The selected pivot may vary with the scale.
-/
def HasPositiveCombinedMassShare (I : Finset (Fin r)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    c * d.activeMass x ≤ ∑ b ∈ I, d.classMass b x

/-- if all listed values coincide, merging the prime
classes gives exactly the existing one-value local datum.
-/
def toSingle {c : ℕ} (hc : 2 ≤ c) (hvalue : ∀ b, a b = c) :
    LambertDigits.Normality.Divergence.MStarDataDiv c where
  two_le_a := hc
  S₀ := d.S₀
  S₀_prime := d.S₀_prime
  P₀ := d.P₀
  P₀_prime := d.P₀_prime
  P₀_disjoint := d.P₀_disjoint
  G := d.G
  H := d.H
  G_zero := d.G_zero
  G_one_active := by
    rintro p ⟨b, hb⟩
    exact (d.G_one_active b p hb).trans (hvalue b)
  G_one_inactive := d.G_one_inactive
  H_zero := d.H_zero
  K := d.K
  two_le_K := d.two_le_K
  C := d.C
  one_le_C := d.one_le_C
  G_growth := d.G_growth
  H_growth := d.H_growth
  κ₀ := 1
  κ₀_pos := zero_lt_one
  active_divergence := d.active_divergence

@[simp] theorem toSingle_coeff {c : ℕ} (hc : 2 ≤ c)
    (hvalue : ∀ b, a b = c) (n : ℕ) :
    (d.toSingle hc hvalue).coeff n = d.coeff n := rfl

@[simp] theorem toSingle_localFactor {c : ℕ} (hc : 2 ≤ c)
    (hvalue : ∀ b, a b = c) (p v : ℕ) :
    (d.toSingle hc hvalue).localFactor p v = d.localFactor p v := rfl

end MultiValueData

/-- membership is equality on positive indices with the
local product of a multi-value datum.
-/
def IsMultiValue {r : ℕ} (a : Fin r → ℕ) (g : ℕ → ℤ) : Prop :=
  ∃ d : MultiValueData a, ∀ n : ℕ, 0 < n → g n = d.coeff n

/-- One-value specialization: enlarge only the harmless
growth witness to dominate the listed value. Local factors are unchanged.
-/
def MultiValueData.ofSingle {a : ℕ} (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    MultiValueData (fun _ : Fin 1 => a) where
  rank_pos := by decide
  two_le_value := fun _ => d.two_le_a
  S₀ := d.S₀
  S₀_prime := d.S₀_prime
  P := fun _ => d.P₀
  P_prime := fun _ => d.P₀_prime
  P_disjoint := fun _ => d.P₀_disjoint
  P_pairwise := by
    intro b c hbc
    exact (hbc (Subsingleton.elim b c)).elim
  G := d.G
  H := d.H
  G_zero := d.G_zero
  G_one_active := fun _ => d.G_one_active
  G_one_inactive := by
    intro p hp hS hP
    apply d.G_one_inactive p hp hS
    intro hp₀
    exact hP ⟨0, hp₀⟩
  H_zero := d.H_zero
  K := max d.K (a : ℝ)
  two_le_K := d.two_le_K.trans (le_max_left _ _)
  value_le_K := fun _ => le_max_right _ _
  C := d.C
  one_le_C := d.one_le_C
  G_growth := by
    intro p hp hS v
    exact (d.G_growth p hp hS v).trans
      (pow_le_pow_left₀ (by linarith [d.two_le_K]) (le_max_left _ _) v)
  H_growth := by
    intro p hp v
    apply (d.H_growth p hp v).trans
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith [d.two_le_K]) (le_max_left _ _) v)
      (by linarith [d.one_le_C p hp])
  active_divergence := by
    have hP : activePrimes (fun _ : Fin 1 => d.P₀) = d.P₀ := by
      ext p
      simp [activePrimes]
    simpa only [hP] using d.active_divergence

@[simp] theorem MultiValueData.ofSingle_coeff {a : ℕ}
    (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (n : ℕ) :
    (MultiValueData.ofSingle d).coeff n = d.coeff n := rfl

@[simp] theorem MultiValueData.ofSingle_localFactor {a : ℕ}
    (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (p v : ℕ) :
    (MultiValueData.ofSingle d).localFactor p v = d.localFactor p v := rfl

/-- for one value this is exactly `IsMStarDiv`, the
definition underlying `LambertDigits.isExtendedMultiplicative`.
-/
theorem isMultiValue_singleton_iff {a : ℕ} {g : ℕ → ℤ} :
    IsMultiValue (fun _ : Fin 1 => a) g ↔ LambertDigits.Normality.Divergence.IsMStarDiv a g := by
  constructor
  · rintro ⟨d, hg⟩
    exact ⟨d.toSingle (d.two_le_value 0) (fun _ => rfl), hg⟩
  · rintro ⟨d, hg⟩
    exact ⟨MultiValueData.ofSingle d, hg⟩

/-- any finite partition with a common value can be
merged without changing a single coefficient.
-/
theorem isMStarDiv_of_constant_values {r c : ℕ} {a : Fin r → ℕ}
    {g : ℕ → ℤ} (hc : 2 ≤ c) (hvalue : ∀ b, a b = c)
    (hg : IsMultiValue a g) : LambertDigits.Normality.Divergence.IsMStarDiv c g := by
  obtain ⟨d, hd⟩ := hg
  exact ⟨d.toSingle hc hvalue, hd⟩

end LambertDigits.MultiValue.Model
