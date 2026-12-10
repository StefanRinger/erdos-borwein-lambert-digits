

import LambertDigits.NumberFields.Galois.TruncatedPeriods
import LambertDigits.Partial.ActiveLowProxy
import LambertDigits.NumberFields.Galois.SeriesTerms

/-! # Actual CAP weights on the active physical proxy heights -/

noncomputable section
open Finset
open scoped BigOperators Classical
namespace LambertDigits.NumberFields.Galois.PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

def capSourceWeight (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k) (n : ℕ) : ℝ :=
  (c : ℝ) ^ d.periodicCutCorrection sites k hk n *
    (d.periodicCutUnit sites k hk n : ℝ)

theorem capSourceWeight_periodic (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k) :
    Function.Periodic (d.capSourceWeight sites k hk) (d.cutPeriod sites k) := by
  intro n
  simp only [capSourceWeight, d.periodicCutCorrection_periodic sites k hk n,
    d.periodicCutUnit_periodic sites k hk n]

theorem capSourceWeight_mod (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    d.capSourceWeight sites k hk (n % d.cutPeriod sites k) =
      d.capSourceWeight sites k hk n := by
  simp only [capSourceWeight, periodicCutCorrection, periodicCutUnit,
    cutRepresentative, Nat.mod_mod]

theorem exists_capSourceWeight_bound (sites : Finset ℕ)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (k : ℕ) (hk : 1 ≤ k) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, |d.capSourceWeight sites k hk n| ≤ A := by
  let A : ℝ := 1 + ∑ a ∈ range (d.cutPeriod sites k), |d.capSourceWeight sites k hk a|
  have hsum : 0 ≤ ∑ a ∈ range (d.cutPeriod sites k), |d.capSourceWeight sites k hk a| :=
    sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨A, by dsimp [A]; linarith, ?_⟩
  intro n
  have h := single_le_sum (fun a (_ : a ∈ range (d.cutPeriod sites k)) =>
    abs_nonneg (d.capSourceWeight sites k hk a))
    (mem_range.mpr (Nat.mod_lt n (d.cutPeriod_pos sites hprime k)))
  rw [d.capSourceWeight_mod] at h
  dsimp only [A]
  linarith

theorem exists_capSourceWeight_denominator (sites : Finset ℕ)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (k : ℕ) (hk : 1 ≤ k) :
    ∃ b : ℕ, ∀ n : ℕ, ∃ z : ℤ,
      (c : ℝ) ^ b * d.capSourceWeight sites k hk n = z := by
  let b := ∑ a ∈ range (d.cutPeriod sites k),
    (d.periodicCutCorrection sites k hk a).natAbs
  refine ⟨b, ?_⟩
  intro n
  let δ := d.periodicCutCorrection sites k hk n
  have hb : δ.natAbs ≤ b := by
    have h := single_le_sum (fun a (_ : a ∈ range (d.cutPeriod sites k)) =>
      Nat.zero_le (d.periodicCutCorrection sites k hk a).natAbs)
      (mem_range.mpr (Nat.mod_lt n (d.cutPeriod_pos sites hprime k)))
    simpa only [b, δ, periodicCutCorrection, cutRepresentative, Nat.mod_mod] using h
  have hδ : (0 : ℤ) ≤ (b : ℤ) + δ := by
    have hbI : (δ.natAbs : ℤ) ≤ b := by exact_mod_cast hb
    have hd : -(δ.natAbs : ℤ) ≤ δ := by
      simpa only [Int.natCast_natAbs] using neg_abs_le δ
    omega
  refine ⟨(c : ℤ) ^ ((b : ℤ) + δ).toNat * d.periodicCutUnit sites k hk n, ?_⟩
  have hc : (c : ℝ) ≠ 0 := by
    exact_mod_cast (by have := d.two_le_c; omega : c ≠ 0)
  change (c : ℝ) ^ b * ((c : ℝ) ^ δ * (d.periodicCutUnit sites k hk n : ℝ)) = _
  rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hc,
    ← Int.toNat_of_nonneg hδ, zpow_natCast]
  push_cast
  rfl

theorem cut_scaled_source_eq_active (sites : Finset ℕ)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (k : ℕ) (hk : 1 ≤ k)
    (r m n : ℕ) (hn : 0 < n) :
    ((c ^ r : ℕ) : ℝ) ^ m *
        (((d.cut sites k hk).factors.coeff n : ℝ) / ((c ^ r : ℕ) : ℝ) ^ n) =
      (c : ℝ) ^ (((r * m : ℕ) : ℤ) - d.activeProxyHeight r n) *
        d.capSourceWeight sites k hk n := by
  have hc : (c : ℝ) ≠ 0 := by
    exact_mod_cast (by have := d.two_le_c; omega : c ≠ 0)
  rw [(d.cut sites k hk).coeff_term_height]
  have he := d.periodicCut_marks_eq sites hprime k hk hn
  rw [capSourceWeight, he.1, he.2]
  unfold localHeightCorrection activeProxyHeight
  change _ = (c : ℝ) ^ (((r * m : ℕ) : ℤ) - ((r : ℤ) * n - (t : ℤ) * d.activeOmega n)) *
    ((c : ℝ) ^ ((d.cut sites k hk).exponent n - (t : ℤ) * d.activeOmega n) *
      ((d.cut sites k hk).unitMark n : ℝ))
  have hp : ((c ^ r : ℕ) : ℝ) ^ m = (c : ℝ) ^ ((r * m : ℕ) : ℤ) := by
    simp only [Nat.cast_pow, zpow_natCast, pow_mul]
  rw [hp]
  calc
    _ = ((c : ℝ) ^ ((r * m : ℕ) : ℤ) *
        (c : ℝ) ^ ((d.cut sites k hk).exponent n - ((r * n : ℕ) : ℤ))) *
          ((d.cut sites k hk).unitMark n : ℝ) := by ring
    _ = (c : ℝ) ^ (((r * m : ℕ) : ℤ) +
        ((d.cut sites k hk).exponent n - ((r * n : ℕ) : ℤ))) *
          ((d.cut sites k hk).unitMark n : ℝ) := by rw [← zpow_add₀ hc]
    _ = _ := by
      rw [← mul_assoc, ← zpow_add₀ hc]
      congr 2
      push_cast
      ring

#print axioms exists_capSourceWeight_bound
#print axioms exists_capSourceWeight_denominator
#print axioms cut_scaled_source_eq_active
end LambertDigits.NumberFields.Galois.PartiallyActiveData
