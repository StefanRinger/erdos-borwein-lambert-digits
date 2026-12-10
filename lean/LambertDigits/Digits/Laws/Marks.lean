import LambertDigits.Digits.Laws.Assumptions
import LambertDigits.Digits.Laws.MarksMoment
import LambertDigits.Digits.Laws.Products
import Mathlib.Algebra.BigOperators.Field

/-!
# Finite residue marks and their density moment

Every positive source has one odd residue modulo `2^R`.  The finite partition
identities count all sources in each fibre, including repeated heights.
The natural-density assumption is used only after an unconditional finite
moment bound has been proved.  No distribution of height fibres is used in
that density argument.
-/

open Finset Filter
open scoped Topology

namespace LambertDigits.Digits.Laws

noncomputable section

/-- Reduction modulo an even binary modulus preserves the odd mark. -/
theorem markU_mod_odd {R n : ℕ} (hR : 1 ≤ R) (hn : n ≠ 0) :
    Odd (markU n % 2 ^ R) := by
  apply Nat.odd_iff.mpr
  have htwo : 2 ∣ 2 ^ R := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hR
    simp [pow_add]
  exact (Nat.mod_mod_of_dvd (markU n) htwo).trans (Nat.odd_iff.mp (markU_odd hn))

/-- Finite partition into all odd residue classes, for an arbitrary observable. -/
theorem sum_residue_function {A : Type*} [AddCommMonoid A]
    (R : ℕ) (hR : 1 ≤ R) (s : Finset ℕ) (hs : ∀ n ∈ s, n ≠ 0) (f : ℕ → A) :
    (∑ γ : OddResidue R,
      ∑ _n ∈ s.filter (fun n => markU n % 2 ^ R = γ.val.val), f γ.val.val) =
      ∑ n ∈ s, f (markU n % 2 ^ R) := by
  classical
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  let γ₀ : OddResidue R :=
    ⟨⟨markU n % 2 ^ R, Nat.mod_lt _ (pow_pos (by decide) _)⟩,
      markU_mod_odd hR (hs n hn)⟩
  rw [sum_eq_single γ₀]
  · simp [γ₀]
  · intro γ hγ hne
    have hnot : ¬ markU n % 2 ^ R = γ.val.val := by
      intro heq
      apply hne
      apply Subtype.ext
      apply Fin.ext
      exact heq.symm
    simp [hnot]
  · simp

/-- The weighted residue count equals the complete sum of reduced marks. -/
theorem sum_residue_counts_nat (R : ℕ) (hR : 1 ≤ R)
    (s : Finset ℕ) (hs : ∀ n ∈ s, n ≠ 0) :
    (∑ γ : OddResidue R, γ.val.val *
      (s.filter (fun n => markU n % 2 ^ R = γ.val.val)).card) =
      ∑ n ∈ s, markU n % 2 ^ R := by
  simpa only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm] using
    (sum_residue_function R hR s hs (fun n : ℕ => n))

/-- Unweighted residue counts cover a positive-source finite set exactly. -/
theorem sum_residue_cards (R : ℕ) (hR : 1 ≤ R)
    (s : Finset ℕ) (hs : ∀ n ∈ s, n ≠ 0) :
    (∑ γ : OddResidue R,
      (s.filter (fun n => markU n % 2 ^ R = γ.val.val)).card) = s.card := by
  simpa only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] using
    (sum_residue_function R hR s hs (fun _ : ℕ => (1 : ℕ)))

/-- The finite residue first moment inherits the unconditional bound four. -/
theorem residue_prefix_moment_le (R : ℕ) (hR : 1 ≤ R) (N : ℕ) :
    (∑ γ : OddResidue R,
      (((Icc 1 N).filter (fun n => markU n % 2 ^ R = γ.val.val)).card : ℝ) *
        (γ.val.val : ℝ)) ≤ 4 * (N : ℝ) := by
  have hs : ∀ n ∈ Icc 1 N, n ≠ 0 := by intro n hn; exact Nat.ne_of_gt (mem_Icc.mp hn).1
  have hp := sum_residue_function R hR (Icc 1 N) hs (fun n => (n : ℝ))
  simp only [sum_const, nsmul_eq_mul] at hp
  rw [hp]
  have hinterval : Icc 1 N = Ioc 0 N := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  calc
    _ ≤ ∑ n ∈ Icc 1 N, (markU n : ℝ) := by
      apply sum_le_sum
      intro n hn
      exact_mod_cast Nat.mod_le (markU n) (2 ^ R)
    _ ≤ 4 * (N : ℝ) := by simpa only [hinterval] using sum_markU_le_four_mul N

/-- Nonnegativity follows from the actual natural-density definition. -/
theorem marksDensities.nonneg {π : MarkDensity} (hπ : marksDensities π)
    (R : ℕ) (hR : 1 ≤ R) (γ : OddResidue R) : 0 ≤ π R γ := by
  exact ge_of_tendsto' (hπ R hR γ) (fun N =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- All odd classes have total density one. -/
theorem marksDensities.sum_eq_one {π : MarkDensity} (hπ : marksDensities π)
    (R : ℕ) (hR : 1 ≤ R) : (∑ γ : OddResidue R, π R γ) = 1 := by
  have hlim := tendsto_finsetSum (univ : Finset (OddResidue R))
    (fun γ _ => hπ R hR γ)
  apply tendsto_nhds_unique hlim
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hs : ∀ n ∈ Icc 1 N, n ≠ 0 := by intro n hn; exact Nat.ne_of_gt (mem_Icc.mp hn).1
  have hc := sum_residue_cards R hR (Icc 1 N) hs
  have hc' : (∑ γ : OddResidue R,
      (((Icc 1 N).filter (fun n => markU n % 2 ^ R = γ.val.val)).card : ℝ)) = N := by
    exact_mod_cast (show (∑ γ : OddResidue R,
      ((Icc 1 N).filter (fun n => markU n % 2 ^ R = γ.val.val)).card) = N by
        simpa using hc)
  rw [← sum_div, hc', div_self hN0]

/-- Lemma gives a uniform first moment for every finite residue partition.
-/
theorem marksDensities.moment_le_four {π : MarkDensity} (hπ : marksDensities π)
    (R : ℕ) (hR : 1 ≤ R) :
    (∑ γ : OddResidue R, π R γ * (γ.val.val : ℝ)) ≤ 4 := by
  have hlim := tendsto_finsetSum (univ : Finset (OddResidue R))
    (fun γ _ => (hπ R hR γ).mul_const (γ.val.val : ℝ))
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hb := residue_prefix_moment_le R hR N
  simp only [div_mul_eq_mul_div, ← sum_div]
  exact (div_le_iff₀ hNpos).mpr hb

/-- Exact mark decomposition for a whole height fibre, with multiplicities. -/
theorem fiber_mark_decomposition (R : ℕ) (hR : 1 ≤ R) (a : ℕ) :
    (∑ n ∈ sourcesTau a, markU n) =
      2 ^ R * (∑ n ∈ sourcesTau a, markU n / 2 ^ R) +
      ∑ γ : OddResidue R, γ.val.val *
        ((sourcesTau a).filter (fun n => markU n % 2 ^ R = γ.val.val)).card := by
  have hs : ∀ n ∈ sourcesTau a, n ≠ 0 := by
    intro n hn
    exact Nat.ne_of_gt (mem_sourcesTau.mp hn).1
  rw [sum_residue_counts_nat R hR _ hs, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro n hn
  exact (Nat.div_add_mod (markU n) (2 ^ R)).symm

/-- The integer discarded from a column is legitimate precisely when `j≤R`. -/
theorem column_mark_congruence (R : ℕ) (hR : 1 ≤ R) (j m : ℕ)
    (hj : j ≤ R) (k : ℤ) :
    ∃ z : ℤ,
      (k : ℝ) * ((∑ n ∈ sourcesTau (m + j), markU n : ℕ) : ℝ) / (2 : ℝ) ^ j =
        (k : ℝ) * ((∑ γ : OddResidue R,
          γ.val.val * hitTau R j γ m : ℕ) : ℝ) / (2 : ℝ) ^ j + (z : ℝ) := by
  let q : ℕ := ∑ n ∈ sourcesTau (m + j), markU n / 2 ^ R
  refine ⟨k * (2 ^ (R - j) : ℕ) * q, ?_⟩
  have hdec : ((∑ n ∈ sourcesTau (m + j), markU n : ℕ) : ℝ) =
      (2 : ℝ) ^ R * (q : ℝ) + ((∑ γ : OddResidue R,
        γ.val.val * hitTau R j γ m : ℕ) : ℝ) := by
    exact_mod_cast fiber_mark_decomposition R hR (m + j)
  have hpow : (2 : ℝ) ^ R = (2 : ℝ) ^ j * (2 : ℝ) ^ (R - j) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  rw [hdec, hpow]
  push_cast
  have hden : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  ring

/-- The Fourier character of one entire column uses only residue marks. -/
theorem phaseChar_column_mark (R : ℕ) (hR : 1 ≤ R) (j m : ℕ)
    (hj : j ≤ R) (k : ℤ) :
    phaseChar
      ((k : ℝ) * ((∑ n ∈ sourcesTau (m + j), markU n : ℕ) : ℝ) / (2 : ℝ) ^ j) =
    phaseChar
      ((k : ℝ) * ((∑ γ : OddResidue R,
        γ.val.val * hitTau R j γ m : ℕ) : ℝ) / (2 : ℝ) ^ j) := by
  obtain ⟨z, hz⟩ := column_mark_congruence R hR j m hj k
  rw [hz, phaseChar_add_intCast]

/-- Exact finite Fourier test, for every integer frequency, before any limit. -/
theorem phaseChar_marked_columns_eq_test (R : ℕ) (hR : 1 ≤ R) (m : ℕ) (k : ℤ) :
    phaseChar ((k : ℝ) *
      ∑ j : Fin R, ((∑ n ∈ sourcesTau (m + (j.val + 1)), markU n : ℕ) : ℝ) /
        (2 : ℝ) ^ (j.val + 1)) = testTau R (thetaTau R k) m := by
  rw [mul_sum, phaseChar_sum]
  have hcolumns : (∏ j : Fin R,
      phaseChar ((k : ℝ) *
        (((∑ n ∈ sourcesTau (m + (j.val + 1)), markU n : ℕ) : ℝ) /
          (2 : ℝ) ^ (j.val + 1)))) =
      ∏ j : Fin R,
      phaseChar ((k : ℝ) *
        ((∑ γ : OddResidue R, γ.val.val * hitTau R (j.val + 1) γ m : ℕ) : ℝ) /
          (2 : ℝ) ^ (j.val + 1)) := by
    apply prod_congr rfl
    intro j hj
    simpa only [mul_div_assoc] using
      phaseChar_column_mark R hR (j.val + 1) m (by omega) k
  rw [hcolumns, ← phaseChar_sum, ← expI_two_pi]
  unfold testTau thetaTau
  apply congrArg expI
  simp only [Nat.cast_sum, Nat.cast_mul, sum_div, mul_sum]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro γ hγ
  ring

end
end LambertDigits.Digits.Laws
