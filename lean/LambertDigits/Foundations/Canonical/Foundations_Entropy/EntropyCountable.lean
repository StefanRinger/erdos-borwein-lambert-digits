import LambertDigits.Foundations.Canonical.Foundations_Entropy.Entropy
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Countable E1 bound from the first absolute moment

Summability of the Shannon series is proved first. Only afterwards
is its real `tsum` used as entropy. The proof applies to the full
integer distribution, without a finite-support assumption.
-/

noncomputable section
open Finset Real
open scoped BigOperators

namespace LambertDigits.Foundations.Entropy

/-- Gibbs' inequality for a countable law against a positive subprobability.
Finiteness of entropy is a conclusion, not a hypothesis. -/
theorem countable_gibbs {α : Type*} (p q : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hpsum : HasSum p 1)
    (hq : ∀ a, 0 < q a) (hqsum : Summable q) (hqmass : ∑' a, q a ≤ 1)
    (hcross : Summable (fun a => p a * (-log (q a)))) :
    Summable (fun a => negMulLog (p a)) ∧
      (∑' a, negMulLog (p a)) ≤ ∑' a, p a * (-log (q a)) := by
  have hp1 (a : α) : p a ≤ 1 := by
    have hh := hpsum.summable.le_tsum a (fun b _ => hp b)
    simpa only [hpsum.tsum_eq] using hh
  have hn (a : α) : 0 ≤ negMulLog (p a) := negMulLog_nonneg (hp a) (hp1 a)
  have hpoint (a : α) :
      negMulLog (p a) ≤ p a * (-log (q a)) + q a - p a := by
    rcases (hp a).eq_or_lt with hzero | hpos
    · rw [← hzero]
      simp only [negMulLog_zero, zero_mul, zero_add, sub_zero]
      exact (hq a).le
    · have hl := log_le_sub_one_of_pos (div_pos (hq a) hpos)
      rw [log_div (hq a).ne' hpos.ne'] at hl
      have hm := mul_le_mul_of_nonneg_left hl hpos.le
      have hr : p a * (q a / p a - 1) = q a - p a := by field_simp
      rw [hr] at hm
      unfold negMulLog
      nlinarith
  have hs : Summable (fun a => negMulLog (p a)) :=
    Summable.of_nonneg_of_le hn
      (fun a => (hpoint a).trans (sub_le_self _ (hp a))) (hcross.add hqsum)
  refine ⟨hs, ?_⟩
  have hle := hs.tsum_le_tsum hpoint ((hcross.add hqsum).sub hpsum.summable)
  rw [((hcross.add hqsum).tsum_sub hpsum.summable), hcross.tsum_add hqsum,
    hpsum.tsum_eq] at hle
  linarith

/-- A geometric reference on the integers, with at most two atoms over each
absolute distance from the chosen center. -/
def intGeometricReference (m : ℝ) (c z : ℤ) : ℝ :=
  LambertDigits.Averages.geometricWeight m (z - c).natAbs / 2

theorem intGeometricReference_pos {m : ℝ} (hm : 0 < m) (c z : ℤ) :
    0 < intGeometricReference m c z :=
  div_pos (LambertDigits.Averages.geometricWeight_pos hm _) (by norm_num)

theorem intGeometricReference_summable_mass {m : ℝ} (hm : 0 < m) (c : ℤ) :
    Summable (intGeometricReference m c) ∧
      (∑' z : ℤ, intGeometricReference m c z) ≤ 1 := by
  let g := LambertDigits.Averages.geometricWeight m
  let q0 : ℤ → ℝ := fun z => g z.natAbs / 2
  have hg : Summable g := LambertDigits.Averages.summable_geometricWeight hm
  have hgn : ∀ n, 0 ≤ g n := fun n => (LambertDigits.Averages.geometricWeight_pos hm n).le
  have hg1 : ∑' n, g n = 1 := LambertDigits.Averages.tsum_geometricWeight hm
  have hgshift : Summable (fun n : ℕ => g (n + 1)) := (summable_nat_add_iff 1).mpr hg
  have hnatEq (n : ℕ) : q0 n = g n / 2 := by
    simp only [q0, Int.natAbs_natCast]
  have hnegEq (n : ℕ) : q0 (-(n + 1)) = g (n + 1) / 2 := by
    dsimp only [q0]
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by simp]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
  have hnat : Summable (fun n : ℕ => q0 n) := by
    simpa only [hnatEq] using hg.div_const 2
  have hneg : Summable (fun n : ℕ => q0 (-(n + 1))) := by
    simpa only [hnegEq] using hgshift.div_const 2
  have hq0 : Summable q0 := hnat.of_nat_of_neg_add_one hneg
  have hshift_le : (∑' n : ℕ, g (n + 1)) ≤ 1 := by
    have hh := tsum_comp_le_tsum_of_inj hg hgn (i := fun n : ℕ => n + 1)
      (fun a b hab => Nat.add_right_cancel hab)
    simpa only [Function.comp_def, hg1] using hh
  have hmass0 : (∑' z : ℤ, q0 z) ≤ 1 := by
    rw [tsum_of_nat_of_neg_add_one hnat hneg]
    simp_rw [hnatEq, hnegEq]
    rw [tsum_div_const, tsum_div_const, hg1]
    linarith
  refine ⟨?_, ?_⟩
  · change Summable (q0 ∘ Equiv.subRight c)
    exact (Equiv.subRight c).summable_iff.mpr hq0
  · have heq : (∑' z : ℤ, intGeometricReference m c z) = ∑' z : ℤ, q0 z :=
      (Equiv.subRight c).tsum_eq q0
    rw [heq]
    exact hmass0

theorem intGeometricReference_neg_log {m : ℝ} (hm : 0 < m) (c z : ℤ) :
    -log (intGeometricReference m c z) =
      log (1 + m) + log 2 + ((z - c).natAbs : ℝ) * (log (1 + m) - log m) := by
  unfold intGeometricReference
  rw [log_div (LambertDigits.Averages.geometricWeight_pos hm _).ne' (by norm_num)]
  have hh := LambertDigits.Averages.neg_log_geometricWeight hm (z - c).natAbs
  linarith

/-- Lemma(E1), full countable integer-law formulation. The finite-moment
hypothesis explicitly includes summability. The conclusion gives summability
of the Shannon series and the paper's exact bound in bits.
-/
theorem entropy_E1_countable (p : ℤ → ℝ) (hp : ∀ z, 0 ≤ p z) (hpsum : HasSum p 1)
    (c : ℤ) {m : ℝ}
    (hmoment : Summable (fun z : ℤ => p z * |(z : ℝ) - (c : ℝ)|))
    (hmean : (∑' z : ℤ, p z * |(z : ℝ) - (c : ℝ)|) ≤ m) :
    Summable (fun z : ℤ => negMulLog (p z)) ∧
      (∑' z : ℤ, negMulLog (p z)) / log 2 ≤ logb 2 (1 + m) + 3 := by
  have hmoment0 (z : ℤ) : 0 ≤ p z * |(z : ℝ) - (c : ℝ)| :=
    mul_nonneg (hp z) (abs_nonneg _)
  have hm0 : 0 ≤ m := (tsum_nonneg hmoment0).trans hmean
  have hlog2pos : 0 < log (2 : ℝ) := log_pos one_lt_two
  rcases hm0.eq_or_lt with hmzero | hmpos
  · subst m
    have hpzero (z : ℤ) (hz : z ≠ c) : p z = 0 := by
      have hterm := hmoment.le_tsum z (fun w _ => hmoment0 w)
      have hcast : (z : ℝ) ≠ (c : ℝ) := by exact_mod_cast hz
      have habs : 0 < |(z : ℝ) - (c : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hcast)
      have hprod : p z * |(z : ℝ) - (c : ℝ)| = 0 :=
        le_antisymm (hterm.trans hmean) (hmoment0 z)
      exact (mul_eq_zero.mp hprod).resolve_right habs.ne'
    have hpc : p c = 1 := by
      have hh : (∑' z : ℤ, p z) = p c := tsum_eq_single c (fun z hz => hpzero z hz)
      rw [hpsum.tsum_eq] at hh
      exact hh.symm
    have hzero (z : ℤ) : negMulLog (p z) = 0 := by
      by_cases hz : z = c
      · simp [hz, hpc]
      · simp [hpzero z hz]
    constructor
    · simpa only [hzero] using (summable_zero : Summable (fun _ : ℤ => (0 : ℝ)))
    · simp only [hzero, tsum_zero, zero_div, add_zero, logb_one]
      norm_num
  · let q := intGeometricReference m c
    let slope := log (1 + m) - log m
    let C := log (1 + m) + log 2
    have hqs := intGeometricReference_summable_mass hmpos c
    have hmabs : Summable (fun z : ℤ => p z * ((z - c).natAbs : ℝ)) := by
      simpa only [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub] using hmoment
    have hqslope (z : ℤ) : -log (q z) = C + ((z - c).natAbs : ℝ) * slope :=
      intGeometricReference_neg_log hmpos c z
    have hcross : Summable (fun z : ℤ => p z * (-log (q z))) := by
      simpa only [hqslope, mul_add, ← mul_assoc] using
        (hpsum.summable.mul_right C).add (hmabs.mul_right slope)
    obtain ⟨hs, hgibbs⟩ := countable_gibbs p q hp hpsum
      (intGeometricReference_pos hmpos c) hqs.1 hqs.2 hcross
    refine ⟨hs, ?_⟩
    have hexpect : (∑' z : ℤ, p z * (-log (q z))) =
        C + (∑' z : ℤ, p z * |(z : ℝ) - (c : ℝ)|) * slope := by
      simp_rw [hqslope, mul_add, ← mul_assoc]
      rw [(hpsum.summable.mul_right C).tsum_add (hmabs.mul_right slope),
        tsum_mul_right, tsum_mul_right, hpsum.tsum_eq, one_mul]
      simp only [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
    have hslope : 0 ≤ slope := sub_nonneg.mpr (log_le_log hmpos (by linarith))
    have hmslope : m * slope ≤ 1 := by
      have hh := mul_le_mul_of_nonneg_left
        (log_le_sub_one_of_pos (div_pos (by positivity : 0 < 1 + m) hmpos)) hmpos.le
      rw [log_div (by positivity) hmpos.ne'] at hh
      have heq : m * ((1 + m) / m - 1) = 1 := by field_simp; ring
      rwa [heq] at hh
    rw [hexpect] at hgibbs
    have hnat : (∑' z : ℤ, negMulLog (p z)) ≤ log (1 + m) + log 2 + 1 := by
      have hh := mul_le_mul_of_nonneg_right hmean hslope
      dsimp only [C] at hgibbs
      linarith
    have hlog2 : (1 / 2 : ℝ) ≤ log 2 := by
      have hh := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at hh
      exact hh
    calc
      _ ≤ (log (1 + m) + log 2 + 1) / log 2 := div_le_div_of_nonneg_right hnat hlog2pos.le
      _ ≤ logb 2 (1 + m) + 3 := by
        rw [add_div, add_div, div_self hlog2pos.ne', logb]
        have hi : (1 : ℝ) / log 2 ≤ 2 := (div_le_iff₀ hlog2pos).mpr (by linarith)
        linarith

end LambertDigits.Foundations.Entropy

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.countable_gibbs
#print axioms LambertDigits.Foundations.Entropy.countable_gibbs
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.entropy_E1_countable
#print axioms LambertDigits.Foundations.Entropy.entropy_E1_countable
