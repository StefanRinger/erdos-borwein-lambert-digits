import LambertDigits.Pairs.EqualValues.Summation
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Pointwise reduction to large sources

All size conditions are parameters. This file establishes no new sieve
statement: it separates out small sources and converts an explicitly
assumed Gaussian bound into the rational collision kernel.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

def largeGapSet (h : ℕ → ℕ) (x : ℝ) (k : ℕ) : Finset ℕ :=
  (gapSet h x k).filter fun n => 2 * Real.sqrt x < ((n + k : ℕ) : ℝ)

def largeGap (h : ℕ → ℕ) (x : ℝ) (k : ℕ) : ℕ := (largeGapSet h x k).card

/-- Small upper sources form a subset of the prefix up to `2 sqrt x`.
The estimate holds even without a sign condition on `x`. -/
theorem gap_card_le_small_add_large (h : ℕ → ℕ) (x : ℝ) (k : ℕ) :
    ((gapSet h x k).card : ℝ) ≤ 2 * Real.sqrt x + (largeGap h x k : ℝ) := by
  let S := (gapSet h x k).filter fun n => ¬ 2 * Real.sqrt x < ((n + k : ℕ) : ℝ)
  have hsub : S ⊆ Icc 1 ⌊2 * Real.sqrt x⌋₊ := by
    intro n hn
    simp only [S, gapSet, mem_filter, mem_Icc] at hn
    obtain ⟨⟨⟨hn1, _hnx⟩, _hgap⟩, hnsmall⟩ := hn
    have hnk : ((n + k : ℕ) : ℝ) ≤ 2 * Real.sqrt x := le_of_not_gt hnsmall
    have hnr : (n : ℝ) ≤ 2 * Real.sqrt x := by
      have hh : (n : ℝ) ≤ ((n + k : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_right n k
      exact hh.trans hnk
    exact mem_Icc.mpr ⟨hn1, Nat.le_floor hnr⟩
  have hsmallNat : S.card ≤ ⌊2 * Real.sqrt x⌋₊ := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hsub
  have hsmall : (S.card : ℝ) ≤ 2 * Real.sqrt x :=
    (Nat.cast_le.mpr hsmallNat).trans (Nat.floor_le (by positivity))
  have hsplit := card_filter_add_card_filter_not (s := gapSet h x k)
    (fun n => 2 * Real.sqrt x < ((n + k : ℕ) : ℝ))
  have hsplitR : (largeGap h x k : ℝ) + (S.card : ℝ) =
      ((gapSet h x k).card : ℝ) := by
    simpa only [largeGap, largeGapSet, S, Nat.cast_add] using
      congrArg (fun n : ℕ => (n : ℝ)) hsplit
  linarith

/-- A purely algebraic lower bound for the kernel over the full gap range. -/
theorem collisionKernel_lower_bound {L R : ℝ} (hL : 1 ≤ L) (hR : 1 ≤ R)
    (hRL : R ≤ L) (k : ℕ) (hk : (k : ℝ) ≤ 2 * L) :
    1 / (12 * L ^ 2) ≤ collisionKernel R k := by
  have hR0 : 0 < R := by linarith
  have hL0 : 0 < L := by linarith
  have ha : R + (k : ℝ) ≤ 3 * L := by linarith
  have hb : R + (k : ℝ) + 1 ≤ 4 * L := by linarith
  have hd : 0 < (R + (k : ℝ)) * (R + (k : ℝ) + 1) := by positivity
  have hden : (R + (k : ℝ)) * (R + (k : ℝ) + 1) ≤ 12 * L ^ 2 := by
    calc
      _ ≤ (3 * L) * (4 * L) := mul_le_mul ha hb (by positivity) (by positivity)
      _ = _ := by ring
  unfold collisionKernel
  exact (one_div_le_one_div_of_le hd hden).trans
    (div_le_div_of_nonneg_right hR hd.le)

theorem collisionKernel_epsScale_lower_bound {x : ℝ}
    (hlog : 1 ≤ Real.log x) (hR : 1 ≤ epsScale x)
    (hRlog : epsScale x ≤ Real.log x) (k : ℕ)
    (hk : (k : ℝ) ≤ 2 * Real.log x) :
    1 / (12 * (Real.log x) ^ 2) ≤ collisionKernel (epsScale x) k :=
  collisionKernel_lower_bound hlog hR hRlog k hk

theorem primeWeight_ge_one {B : ℝ} (hB : 0 ≤ B) (k : ℕ) :
    1 ≤ primeWeight B k := by
  unfold primeWeight
  apply one_le_prod₀
  intro p hp
  exact le_add_of_nonneg_right (div_nonneg hB (Nat.cast_nonneg p))

/-- The explicit comparison condition `24 log² x ≤ sqrt x` absorbs
the entire small-source gap fiber into one copy of the collision kernel. -/
theorem small_sources_absorb {x : ℝ} (hx : 0 ≤ x)
    (hlog : 1 ≤ Real.log x) (hR : 1 ≤ epsScale x)
    (hRlog : epsScale x ≤ Real.log x)
    (hsmall : 24 * (Real.log x) ^ 2 ≤ Real.sqrt x)
    (k : ℕ) (hk : (k : ℝ) ≤ 2 * Real.log x) :
    2 * Real.sqrt x ≤ x * collisionKernel (epsScale x) k := by
  have hd : 0 < 12 * (Real.log x) ^ 2 := by
    have hl : 0 < Real.log x := by linarith
    positivity
  have hm := mul_le_mul_of_nonneg_right hsmall (Real.sqrt_nonneg x)
  have hnum : (2 * Real.sqrt x) * (12 * (Real.log x) ^ 2) ≤ x := by
    nlinarith [Real.sq_sqrt hx]
  calc
    2 * Real.sqrt x ≤ x / (12 * (Real.log x) ^ 2) := (le_div_iff₀ hd).mpr hnum
    _ = x * (1 / (12 * (Real.log x) ^ 2)) := by ring
    _ ≤ x * collisionKernel (epsScale x) k :=
      mul_le_mul_of_nonneg_left
        (collisionKernel_epsScale_lower_bound hlog hR hRlog k hk) hx

/-- All arithmetic information is contained in the explicit Gaussian bound
for `largeGap`; the remaining parameters are size comparisons. -/
theorem gap_card_le_of_large_gauss (h : ℕ → ℕ) {x B C c : ℝ}
    (hx : 0 ≤ x) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hlam : 1 ≤ Real.log (Real.log x)) (hc : 0 < c) (hc1 : c ≤ 1)
    (k : ℕ)
    (hsmall : 2 * Real.sqrt x ≤ x * collisionKernel (epsScale x) k)
    (hlarge : (largeGap h x k : ℝ) ≤ C * x * primeWeight B k *
      (Real.exp (-(c * (k : ℝ) ^ 2 / Real.log (Real.log x))) /
        Real.sqrt (Real.log (Real.log x)))) :
    ((gapSet h x k).card : ℝ) ≤
      (1 + (8 / c) * C) * x * primeWeight B k * collisionKernel (epsScale x) k := by
  have hW : 1 ≤ primeWeight B k := primeWeight_ge_one hB k
  have hW0 : 0 ≤ primeWeight B k := zero_le_one.trans hW
  have hR0 : 0 < epsScale x := by
    unfold epsScale
    linarith [Real.sqrt_nonneg (Real.log (Real.log x))]
  have hq0 := collisionKernel_nonneg hR0 k
  have hsmallW : 2 * Real.sqrt x ≤ x * primeWeight B k * collisionKernel (epsScale x) k := by
    apply hsmall.trans
    have hh := mul_le_mul_of_nonneg_left hW (mul_nonneg hx hq0)
    convert hh using 1 <;> ring
  have hlargeK : (largeGap h x k : ℝ) ≤
      ((8 / c) * C) * x * primeWeight B k * collisionKernel (epsScale x) k := by
    have hg := mul_le_mul_of_nonneg_left
      (gaussian_le_collisionKernel_epsScale hlam hc hc1 k)
      (mul_nonneg (mul_nonneg hC hx) hW0)
    apply hlarge.trans
    convert hg using 1 <;> ring
  calc
    ((gapSet h x k).card : ℝ) ≤ 2 * Real.sqrt x + (largeGap h x k : ℝ) :=
      gap_card_le_small_add_large h x k
    _ ≤ x * primeWeight B k * collisionKernel (epsScale x) k +
        ((8 / c) * C) * x * primeWeight B k * collisionKernel (epsScale x) k :=
      add_le_add hsmallW hlargeK
    _ = _ := by ring

/-- Purely algebraic absorption of a remainder with a cubic logarithmic denominator. -/
theorem tail_absorb {M x L W q : ℝ} (hM : 0 ≤ M) (hx : 0 ≤ x)
    (hL : 1 ≤ L) (hW : 1 ≤ W) (hq : 1 / (12 * L ^ 2) ≤ q) :
    M * x / L ^ 3 ≤ 12 * M * x * W * q := by
  have hL0 : 0 < L := by linarith
  have hq0 : 0 ≤ q := (by positivity : 0 ≤ 1 / (12 * L ^ 2)).trans hq
  have hpow : L ^ 2 ≤ L ^ 3 := by
    have hh := mul_le_mul_of_nonneg_right hL (sq_nonneg L)
    nlinarith
  have hwq : q ≤ W * q := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hW hq0
  have hrecip : 1 / L ^ 3 ≤ 12 * (W * q) := by
    calc
      1 / L ^ 3 ≤ 1 / L ^ 2 := one_div_le_one_div_of_le (pow_pos hL0 2) hpow
      _ = 12 * (1 / (12 * L ^ 2)) := by field_simp
      _ ≤ 12 * q := mul_le_mul_of_nonneg_left hq (by norm_num)
      _ ≤ 12 * (W * q) := mul_le_mul_of_nonneg_left hwq (by norm_num)
  have hh := mul_le_mul_of_nonneg_left hrecip (mul_nonneg hM hx)
  calc
    M * x / L ^ 3 = (M * x) * (1 / L ^ 3) := by ring
    _ ≤ (M * x) * (12 * (W * q)) := hh
    _ = 12 * M * x * W * q := by ring

#check @LambertDigits.Pairs.EqualValues.gap_card_le_small_add_large
#check @LambertDigits.Pairs.EqualValues.small_sources_absorb
#check @LambertDigits.Pairs.EqualValues.gap_card_le_of_large_gauss
#check @LambertDigits.Pairs.EqualValues.tail_absorb
#print axioms gap_card_le_small_add_large
#print axioms gap_card_le_of_large_gauss

end LambertDigits.Pairs.EqualValues
