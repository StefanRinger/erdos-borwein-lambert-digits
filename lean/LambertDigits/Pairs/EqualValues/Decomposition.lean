import LambertDigits.Pairs.EqualValues.Assumptions
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Exact decomposition of unordered source pairs by their gap

Both sources lie in `[1, floor x]`; their common height is not truncated.
The gap is positive and at most `Nat.log 2 (floor x)`.
This holds for every real scale, including empty initial intervals.

The minus case uses the existing bound `2 * omega n ≤ n` to resolve
natural-number subtraction without truncation error.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

/-- An elementary prime-factor bound. The short proof from
`LambertDigits.Arithmetic.Model.Multiple` is repeated here under a separate name so that
the EPS library need not import the entire original main-theorem path.
-/
theorem two_pow_totalFactors_le {n : ℕ} (hn : n ≠ 0) :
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

/-- Every distinct prime contributes at least a factor of two. -/
theorem two_pow_omega_le {n : ℕ} (hn : n ≠ 0) : 2 ^ LambertDigits.Arithmetic.Model.omega n ≤ n := by
  have hcard : LambertDigits.Arithmetic.Model.omega n ≤ ArithmeticFunction.cardFactors n := by
    rw [LambertDigits.Arithmetic.Model.omega, ArithmeticFunction.cardDistinctFactors_apply,
      ArithmeticFunction.cardFactors_apply]
    exact (List.dedup_sublist _).length_le
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hcard).trans
    (two_pow_totalFactors_le hn)

/-- A binary logarithm bound, with no analytic input. -/
theorem omega_le_natLog {n : ℕ} (hn : n ≠ 0) : LambertDigits.Arithmetic.Model.omega n ≤ Nat.log 2 n :=
  Nat.le_log_of_pow_le (by decide) (two_pow_omega_le hn)

/-- In particular, natural-number subtraction in the minus case is never truncated. -/
theorem two_mul_omega_le (n : ℕ) : 2 * LambertDigits.Arithmetic.Model.omega n ≤ n := by
  by_cases hn : n = 0
  · subst n
    simp [LambertDigits.Arithmetic.Model.omega]
  · exact (Nat.mul_le_pow (by decide : 2 ≠ 1) (LambertDigits.Arithmetic.Model.omega n)).trans
      (two_pow_omega_le hn)

/-- The collision equation at a fixed gap, without natural-number subtraction. -/
theorem hPlus_gap_iff (n k : ℕ) :
    LambertDigits.Arithmetic.Model.hPlus n = LambertDigits.Arithmetic.Model.hPlus (n + k) ↔
      LambertDigits.Arithmetic.Model.omega n = LambertDigits.Arithmetic.Model.omega (n + k) + k := by
  unfold LambertDigits.Arithmetic.Model.hPlus
  omega

/-- The minus sign reverses the difference of the two omega values. -/
theorem hMinus_gap_iff (n k : ℕ) :
    LambertDigits.Arithmetic.Model.hMinus n = LambertDigits.Arithmetic.Model.hMinus (n + k) ↔
      LambertDigits.Arithmetic.Model.omega (n + k) = LambertDigits.Arithmetic.Model.omega n + k := by
  have hn := two_mul_omega_le n
  have hnk := two_mul_omega_le (n + k)
  unfold LambertDigits.Arithmetic.Model.hMinus
  omega

/-- A plus collision shifts the source by at most the binary logarithm. -/
theorem plus_collision_gap_le {n n' N : ℕ}
    (hn : 1 ≤ n) (hnN : n ≤ N)
    (heq : LambertDigits.Arithmetic.Model.hPlus n = LambertDigits.Arithmetic.Model.hPlus n') :
    n' - n ≤ Nat.log 2 N := by
  have hlog := (omega_le_natLog (by omega : n ≠ 0)).trans
    (Nat.log_mono_right hnN)
  unfold LambertDigits.Arithmetic.Model.hPlus at heq
  omega

/-- In the minus case, the logarithmic bound is used at the later source. -/
theorem minus_collision_gap_le {n n' N : ℕ}
    (hn' : 1 ≤ n') (hn'N : n' ≤ N)
    (heq : LambertDigits.Arithmetic.Model.hMinus n = LambertDigits.Arithmetic.Model.hMinus n') :
    n' - n ≤ Nat.log 2 N := by
  have hlog := (omega_le_natLog (by omega : n' ≠ 0)).trans
    (Nat.log_mono_right hn'N)
  have hn := two_mul_omega_le n
  have hn'omega := two_mul_omega_le n'
  unfold LambertDigits.Arithmetic.Model.hMinus at heq
  omega

/-- Every actual plus-gap fiber lies within the logarithmic bound. -/
theorem gapPlus_le_natLog {x : ℝ} {n k : ℕ}
    (hn : n ∈ gapSet LambertDigits.Arithmetic.Model.hPlus x k) : k ≤ Nat.log 2 ⌊x⌋₊ := by
  obtain ⟨hn, _hnk, heq⟩ := mem_filter.mp hn
  have hh := plus_collision_gap_le (mem_Icc.mp hn).1 (mem_Icc.mp hn).2 heq
  simpa only [Nat.add_sub_cancel_left] using hh

/-- The same gap-width restriction for the minus case. -/
theorem gapMinus_le_natLog {x : ℝ} {n k : ℕ}
    (hn : n ∈ gapSet LambertDigits.Arithmetic.Model.hMinus x k) : k ≤ Nat.log 2 ⌊x⌋₊ := by
  obtain ⟨hn, hnk, heq⟩ := mem_filter.mp hn
  have hpos : 1 ≤ n + k := (mem_Icc.mp hn).1.trans (Nat.le_add_right n k)
  have hh := minus_collision_gap_le hpos hnk heq
  simpa only [Nat.add_sub_cancel_left] using hh

/-- Unordered source pairs of an arbitrary natural-valued height map. -/
def sourcePairs (h : ℕ → ℕ) (x : ℝ) : Finset (ℕ × ℕ) :=
  (((Icc 1 ⌊x⌋₊) ×ˢ (Icc 1 ⌊x⌋₊)).filter
    fun p => p.1 < p.2 ∧ h p.1 = h p.2)

/-- At a positive gap, the first source gives a bijection onto the gap fiber. -/
theorem sourcePairs_gap_fiber_card (h : ℕ → ℕ) (x : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    ((sourcePairs h x).filter fun p => p.2 - p.1 = k).card =
      (gapSet h x k).card := by
  apply Finset.card_bij (fun p _ => p.1)
  · intro p hp
    obtain ⟨hp, hgap⟩ := mem_filter.mp hp
    obtain ⟨hpq, hpq_lt, heq⟩ := mem_filter.mp hp
    obtain ⟨hp, hq⟩ := mem_product.mp hpq
    have hp2 : p.2 = p.1 + k := by omega
    apply mem_filter.mpr
    refine ⟨hp, ?_, ?_⟩
    · simpa only [hp2] using (mem_Icc.mp hq).2
    · simpa only [hp2] using heq
  · intro p hp q hq heq
    obtain ⟨hp, hpgap⟩ := mem_filter.mp hp
    obtain ⟨hq, hqgap⟩ := mem_filter.mp hq
    have hp_lt := (mem_filter.mp hp).2.1
    have hq_lt := (mem_filter.mp hq).2.1
    apply Prod.ext heq
    omega
  · intro n hn
    obtain ⟨hn, hbound, heq⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnN⟩ := mem_Icc.mp hn
    refine ⟨(n, n + k), ?_, rfl⟩
    simp only [sourcePairs, mem_filter, mem_product, mem_Icc, Prod.fst, Prod.snd]
    exact ⟨⟨⟨⟨hn1, hnN⟩, ⟨by omega, hbound⟩⟩, by omega, heq⟩, by omega⟩

/-- Finite gap decomposition for every height map with a gap bound. -/
theorem sourcePairs_card_eq_sum_gapSet (h : ℕ → ℕ) (x : ℝ) (K : ℕ)
    (hK : ∀ p ∈ sourcePairs h x, p.2 - p.1 ≤ K) :
    (sourcePairs h x).card = ∑ k ∈ Icc 1 K, (gapSet h x k).card := by
  have hmap : (sourcePairs h x : Set (ℕ × ℕ)).MapsTo
      (fun p => p.2 - p.1) (Icc 1 K) := by
    intro p hp
    have hp_lt := (mem_filter.mp hp).2.1
    change p.2 - p.1 ∈ Icc 1 K
    exact mem_Icc.mpr ⟨by omega, hK p hp⟩
  calc
    (sourcePairs h x).card =
        ∑ k ∈ Icc 1 K, ((sourcePairs h x).filter fun p => p.2 - p.1 = k).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _ = ∑ k ∈ Icc 1 K, (gapSet h x k).card := by
      apply sum_congr rfl
      intro k hk
      exact sourcePairs_gap_fiber_card h x k (mem_Icc.mp hk).1

/-- Exact plus decomposition for every real output scale. -/
theorem F_eq_sum_gapPlus (x : ℝ) :
    LambertDigits.Arithmetic.Model.F x = ∑ k ∈ Icc 1 (Nat.log 2 ⌊x⌋₊), gapPlus x k := by
  change (sourcePairs LambertDigits.Arithmetic.Model.hPlus x).card =
    ∑ k ∈ Icc 1 (Nat.log 2 ⌊x⌋₊), (gapSet LambertDigits.Arithmetic.Model.hPlus x k).card
  apply sourcePairs_card_eq_sum_gapSet
  intro p hp
  obtain ⟨hpq, _hpq_lt, heq⟩ := mem_filter.mp hp
  have hp1 := mem_Icc.mp (mem_product.mp hpq).1
  exact plus_collision_gap_le hp1.1 hp1.2 heq

/-- Exact minus decomposition for every real output scale. -/
theorem Fminus_eq_sum_gapMinus (x : ℝ) :
    LambertDigits.Arithmetic.Model.Fminus x = ∑ k ∈ Icc 1 (Nat.log 2 ⌊x⌋₊), gapMinus x k := by
  change (sourcePairs LambertDigits.Arithmetic.Model.hMinus x).card =
    ∑ k ∈ Icc 1 (Nat.log 2 ⌊x⌋₊), (gapSet LambertDigits.Arithmetic.Model.hMinus x k).card
  apply sourcePairs_card_eq_sum_gapSet
  intro p hp
  obtain ⟨hpq, _hpq_lt, heq⟩ := mem_filter.mp hp
  have hp2 := mem_Icc.mp (mem_product.mp hpq).2
  exact minus_collision_gap_le hp2.1 hp2.2 heq

/-- Discharges the named plus contract without a mathematical input. -/
theorem distance_decomposition_plus : distanceDecompositionPlus := F_eq_sum_gapPlus

/-- Discharges the named minus contract without a mathematical input. -/
theorem distance_decomposition_minus : distanceDecompositionMinus := Fminus_eq_sum_gapMinus

/-- In the plus case, source 1 has no later collision partner. -/
theorem no_plus_collision_from_one {n : ℕ} (hn : 1 < n) :
    LambertDigits.Arithmetic.Model.hPlus 1 ≠ LambertDigits.Arithmetic.Model.hPlus n := by
  have h1 : LambertDigits.Arithmetic.Model.omega 1 = 0 := ArithmeticFunction.cardDistinctFactors_one
  have hsource := LambertDigits.Arithmetic.Model.source_le_height n
  unfold LambertDigits.Arithmetic.Model.hPlus at hsource ⊢
  rw [h1]
  omega

/-- In the minus case, 2 is the only later collision partner of source 1. -/
theorem minus_collision_from_one_iff {n : ℕ} (hn : 1 < n) :
    LambertDigits.Arithmetic.Model.hMinus 1 = LambertDigits.Arithmetic.Model.hMinus n ↔ n = 2 := by
  have h1 : LambertDigits.Arithmetic.Model.omega 1 = 0 := ArithmeticFunction.cardDistinctFactors_one
  have h2 : LambertDigits.Arithmetic.Model.omega 2 = 1 :=
    ArithmeticFunction.cardDistinctFactors_apply_prime (by decide : Nat.Prime 2)
  have hbound := two_mul_omega_le n
  constructor
  · intro heq
    unfold LambertDigits.Arithmetic.Model.hMinus at heq
    rw [h1] at heq
    omega
  · rintro rfl
    simp [LambertDigits.Arithmetic.Model.hMinus, h1, h2]

#check @LambertDigits.Pairs.EqualValues.distance_decomposition_plus
#check @LambertDigits.Pairs.EqualValues.distance_decomposition_minus

#print axioms distance_decomposition_plus
#print axioms distance_decomposition_minus

end LambertDigits.Pairs.EqualValues
