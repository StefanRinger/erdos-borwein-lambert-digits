import LambertDigits.NumberFields.Galois.TypesBudget
import LambertDigits.NumberFields.Galois.TruncationError

/-! Exact source identity with the active prime-factor count. -/

noncomputable section
open Finset
open scoped BigOperators Classical
namespace LambertDigits.NumberFields.Galois.PartiallyActiveData
open LambertDigits.Binary
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem activeTypeWeight_eq_coeff_div (q n : ℕ) :
    d.activeTypeWeight q n = (d.factors.coeff n : ℝ) /
      (c : ℝ) ^ (t * d.activeOmega n) := by
  apply (eq_div_iff (pow_ne_zero _ (show (c : ℝ) ≠ 0 by
    exact_mod_cast (by have := d.two_le_c; omega : c ≠ 0)))).mpr
  exact d.compensated_typeWeight_identity q n

theorem activeType_identity (r q n : ℕ) :
    (d.factors.coeff n : ℝ) / ((c ^ r : ℕ) : ℝ) ^ n =
      (c : ℝ) ^ d.activeTypeSubcell r n * d.activeTypeWeight q n *
        ((c ^ r : ℕ) : ℝ) ^ (-d.activeTypeHeight r n) := by
  have hc : (c : ℝ) ≠ 0 := by exact_mod_cast (by have := d.two_le_c; omega : c ≠ 0)
  have hB : ((c ^ r : ℕ) : ℝ) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hc
  have he : (c : ℝ) ^ (t * d.activeOmega n) =
      (c : ℝ) ^ d.activeTypeSubcell r n *
        ((c ^ r : ℕ) : ℝ) ^ (t * d.activeOmega n / r) := by
    rw [activeTypeSubcell, Nat.cast_pow, ← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [← d.compensated_typeWeight_identity q n, he]
  unfold activeTypeHeight
  rw [neg_sub, zpow_sub₀ hB, zpow_natCast, zpow_natCast]
  dsimp only [activeTypeWeight]
  ring

def activeCutDifference (r q : ℕ) (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k)
    (n : ℕ) : ℝ := (c : ℝ) ^ d.activeTypeSubcell r n *
      (d.activeTypeWeight q n - (d.cut sites k hk).activeTypeWeight q n)

theorem activeCutDifference_eq_zero {P k n : ℕ} (r q : ℕ) (hk : 1 ≤ k)
    (hn : 0 < n) (hS : ∀ p ∈ d.factors.S₀, p ≤ P)
    (hgood : ¬ badType P k n) : d.activeCutDifference r q P.primesLE k hk n = 0 := by
  rw [activeCutDifference, d.activeTypeWeight_eq_coeff_div,
    (d.cut P.primesLE k hk).activeTypeWeight_eq_coeff_div,
    d.cut_coeff_eq_of_not_badType hk hn hS hgood]
  have hω : (d.cut P.primesLE k hk).activeOmega n = d.activeOmega n := rfl
  rw [hω, sub_self, mul_zero]

theorem activeType_difference_identity (r q : ℕ) (sites : Finset ℕ)
    (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    (d.factors.coeff n : ℝ) / ((c ^ r : ℕ) : ℝ) ^ n -
      ((d.cut sites k hk).factors.coeff n : ℝ) / ((c ^ r : ℕ) : ℝ) ^ n =
      ((c ^ r : ℕ) : ℝ) ^ (-d.activeTypeHeight r n) *
        d.activeCutDifference r q sites k hk n := by
  rw [d.activeType_identity r q n, (d.cut sites k hk).activeType_identity r q n]
  have hh : (d.cut sites k hk).activeTypeHeight r n = d.activeTypeHeight r n := rfl
  have hs : (d.cut sites k hk).activeTypeSubcell r n = d.activeTypeSubcell r n := rfl
  rw [hh, hs]
  unfold activeCutDifference
  ring

#print axioms activeType_identity
#print axioms activeCutDifference_eq_zero
#print axioms activeType_difference_identity
end LambertDigits.NumberFields.Galois.PartiallyActiveData
