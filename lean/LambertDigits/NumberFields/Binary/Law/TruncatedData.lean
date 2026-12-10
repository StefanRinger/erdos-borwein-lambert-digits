import LambertDigits.NumberFields.Binary.Law.Series
import LambertDigits.NumberFields.Binary.Law.ResonanceArithmetic

/-!
# Actual partially active local truncation

At retained and exceptional primes the valuation is capped at k;
at all other primes it is capped at one. The active set, its density,
and all growth parameters remain unchanged.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Binary.Law

def PartiallyActiveFactors.cut {a : ℕ} (d : PartiallyActiveFactors a)
    (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k) : PartiallyActiveFactors a where
  two_le_a := d.two_le_a
  S₀ := d.S₀
  S₀_prime := d.S₀_prime
  P₀ := d.P₀
  P₀_prime := d.P₀_prime
  P₀_disjoint := d.P₀_disjoint
  primeMultiplier := d.primeMultiplier
  primeMultiplier_pos := d.primeMultiplier_pos
  maxMultiplier := d.maxMultiplier
  primeMultiplier_le := d.primeMultiplier_le
  G := fun p v => d.G p (min v (if p ∈ sites then k else 1))
  H := fun p v => d.H p (min v k)
  G_zero := by intro p hp hS; simpa using d.G_zero p hp hS
  G_one_active := by
    intro p hp
    have hcap : min 1 (if p ∈ sites then k else 1) = 1 := by split_ifs <;> omega
    rw [hcap]
    exact d.G_one_active p hp
  G_one_inactive := by
    intro p hp hS hP
    have hcap : min 1 (if p ∈ sites then k else 1) = 1 := by split_ifs <;> omega
    rw [hcap]
    exact d.G_one_inactive p hp hS hP
  H_zero := by intro p hp; simpa using d.H_zero p hp
  K := d.K
  two_le_K := d.two_le_K
  C := d.C
  one_le_C := d.one_le_C
  G_growth := by
    intro p hp hS v
    exact (d.G_growth p hp hS _).trans
      (pow_le_pow_right₀ (by linarith [d.two_le_K]) (min_le_left _ _))
  H_growth := by
    intro p hp v
    apply (d.H_growth p hp _).trans
    apply mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith [d.two_le_K]) (min_le_left _ _))
    linarith [d.one_le_C p hp]
  κ₀ := d.κ₀
  κ₀_pos := d.κ₀_pos
  active_mertens := d.active_mertens

namespace PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

def cutValuation (sites : Finset ℕ) (k p v : ℕ) : ℕ :=
  min v (if p ∈ d.factors.S₀ ∨ p ∈ sites then k else 1)

theorem cutValuation_le (sites : Finset ℕ) (k p v : ℕ) :
    d.cutValuation sites k p v ≤ v := min_le_left _ _

@[simp] theorem cutValuation_zero (sites : Finset ℕ) (k p : ℕ) :
    d.cutValuation sites k p 0 = 0 := by simp [cutValuation]

theorem cutValuation_one (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k) (p : ℕ) :
    d.cutValuation sites k p 1 = 1 := by
  unfold cutValuation
  split_ifs <;> omega

theorem cut_localFactor (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k) (p v : ℕ) :
    (d.factors.cut sites k hk).localFactor p v =
      d.factors.localFactor p (d.cutValuation sites k p v) := by
  by_cases hS : p ∈ d.factors.S₀ <;> by_cases hs : p ∈ sites <;>
    simp [PartiallyActiveFactors.localFactor, PartiallyActiveFactors.cut,
      cutValuation, hS, hs]

def cut (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k) : PartiallyActiveData c t where
  two_le_c := d.two_le_c
  one_le_t := d.one_le_t
  factors := d.factors.cut sites k hk
  e := fun p v => d.e p (d.cutValuation sites k p v)
  u := fun p v => d.u p (d.cutValuation sites k p v)
  factor := by
    intro p hp v
    rw [d.cut_localFactor]
    exact d.factor p hp _
  zero := by
    intro p hp v hz
    rw [d.cut_localFactor] at hz
    exact d.zero p hp _ hz
  unit := by
    intro p hp v hn
    rw [d.cut_localFactor] at hn
    exact d.unit p hp _ hn
  ordinary_zero := by
    intro p hp hS
    simpa only [d.cutValuation_zero] using d.ordinary_zero p hp hS
  ordinary_one_active := by
    intro p hp
    simpa only [d.cutValuation_one sites k hk, PartiallyActiveFactors.cut] using d.ordinary_one_active p hp
  ordinary_one_inactive := by
    intro p hp hS hP
    simpa only [d.cutValuation_one sites k hk] using d.ordinary_one_inactive p hp hS hP
  C := d.C
  one_le_C := d.one_le_C
  exponent_ordinary := by
    intro p hp hS v
    apply (d.exponent_ordinary p hp hS _).trans
    apply mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (d.cutValuation_le sites k p v))
    linarith [d.one_le_C]
  exponent_exceptional := by
    intro p hp v
    rw [d.cutValuation_zero]
    apply (d.exponent_exceptional p hp _).trans
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (d.cutValuation_le sites k p v))
    linarith [d.one_le_C]
  unit_growth := by
    intro p hp v
    apply (d.unit_growth p hp _).trans
    apply mul_le_mul_of_nonneg_left _ (by linarith [d.one_le_C])
    exact Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast Nat.add_le_add_left (d.cutValuation_le sites k p v) 1)
      (by linarith [d.one_le_C])

@[simp] theorem cut_initialExponent (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k) :
    (d.cut sites k hk).initialExponent = d.initialExponent := by
  simp [initialExponent, cut, PartiallyActiveFactors.cut]

/-- The exact finite local condition; no prime-square exception is omitted. -/
def CutGood (sites : Finset ℕ) (k n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime →
    n.factorization p ≤ if p ∈ d.factors.S₀ ∨ p ∈ sites then k else 1

theorem cut_exponent_eq (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k)
    (n : ℕ) (hg : d.CutGood sites k n) :
    (d.cut sites k hk).exponent n = d.exponent n := by
  unfold exponent
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro p hp
    change d.e p (d.cutValuation sites k p (n.factorization p)) = d.e p (n.factorization p)
    rw [cutValuation, min_eq_left (hg p (d.factors.S₀_prime p hp))]
  · apply sum_congr rfl
    intro p hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors (by
      simpa only [Nat.support_factorization] using (Finset.mem_sdiff.mp hp).1)
    change d.e p (d.cutValuation sites k p (n.factorization p)) = d.e p (n.factorization p)
    rw [cutValuation, min_eq_left (hg p hp')]

theorem cut_unitMark_eq (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k)
    (n : ℕ) (hg : d.CutGood sites k n) :
    (d.cut sites k hk).unitMark n = d.unitMark n := by
  unfold unitMark
  apply congrArg₂ (· * ·)
  · apply prod_congr rfl
    intro p hp
    change d.u p (d.cutValuation sites k p (n.factorization p)) = d.u p (n.factorization p)
    rw [cutValuation, min_eq_left (hg p (d.factors.S₀_prime p hp))]
  · apply prod_congr rfl
    intro p hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors (by
      simpa only [Nat.support_factorization] using (Finset.mem_sdiff.mp hp).1)
    change d.u p (d.cutValuation sites k p (n.factorization p)) = d.u p (n.factorization p)
    rw [cutValuation, min_eq_left (hg p hp')]

theorem cut_coeff_eq (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k)
    (n : ℕ) (hg : d.CutGood sites k n) :
    (d.cut sites k hk).factors.coeff n = d.factors.coeff n := by
  rw [(d.cut sites k hk).coeff_factor, d.coeff_factor,
    d.cut_exponent_eq sites k hk n hg, d.cut_unitMark_eq sites k hk n hg]

#print axioms cut
#print axioms cut_coeff_eq
end PartiallyActiveData
end LambertDigits.NumberFields.Binary.Law
