import LambertDigits.Resonance.ZeroBlocks.Definitions
import LambertDigits.Resonance.ZeroBlocks.SupportDensityLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Finite residue filters and the support-density threshold

This elementary part of `lem:zero:support` gives certified upper densities
from any finite residue cover. It also supplies the numerical support bound
used in Corollary without evaluating an infinite Euler product.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
namespace LambertDigits.Resonance.ZeroBlocks

/-- A support covered by R residue classes modulo q has lower density at most
|R|/q. Only actual integer counts enter the proof. -/
theorem supportDensity_le_residue_cover {g : ℕ → ℤ} {q : ℕ} (hq : 0 < q)
    (R : Finset ℕ) (hR : R ⊆ range q)
    (hcover : ∀ n : ℕ, 0 < n → g n ≠ 0 → n % q ∈ R) :
    supportDensity g ≤ (R.card : ℝ) / q := by
  let P : ℕ → Prop := fun n => n % q ∈ R
  letI : DecidablePred P := fun n => Classical.propDecidable (P n)
  have hper : ∀ n : ℕ, P (n + q) ↔ P n := by
    intro n
    simp [P, Nat.add_mod]
  have hlim := predicateProportion_tendsto_of_periodic P hq hper
  have hset : (range q).filter P = R := by
    ext n
    constructor
    · intro hn
      rcases mem_filter.mp hn with ⟨hnq, hnP⟩
      simpa only [P, Nat.mod_eq_of_lt (mem_range.mp hnq)] using hnP
    · intro hn
      have hnq := hR hn
      exact mem_filter.mpr ⟨hnq, by
        simpa only [P, Nat.mod_eq_of_lt (mem_range.mp hnq)] using hn⟩
  have hmean : predicateResidueDensity P q = (R.card : ℝ) / q := by
    unfold predicateResidueDensity
    rw [hset]
  have hcount (N : ℕ) : supportProportion g N ≤ predicateProportion P N := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    rcases mem_filter.mp hn with ⟨hnI, hgn⟩
    exact mem_filter.mpr ⟨hnI, hcover n (mem_Ioc.mp hnI).1 hgn⟩
  calc
    _ ≤ Filter.liminf (predicateProportion P) atTop := liminf_le_liminf
      (Eventually.of_forall hcount)
      (isBoundedUnder_of ⟨0, supportProportion_nonneg g⟩) hlim.isCoboundedUnder_ge
    _ = _ := hlim.liminf_eq.trans hmean

/-- Omitting all multiples of q gives the familiar density bound 1−1/q. -/
theorem supportDensity_le_of_avoids_multiples {g : ℕ → ℤ} {q : ℕ} (hq : 0 < q)
    (hg : ∀ n : ℕ, 0 < n → g n ≠ 0 → ¬q ∣ n) :
    supportDensity g ≤ ((q - 1 : ℕ) : ℝ) / q := by
  have hh := supportDensity_le_residue_cover hq ((range q).erase 0)
    (erase_subset 0 (range q)) (g := g) (by
      intro n hn hgn
      apply mem_erase.mpr
      exact ⟨by simpa only [Nat.dvd_iff_mod_eq_zero] using hg n hn hgn,
        mem_range.mpr (Nat.mod_lt n hq)⟩)
  simpa [card_erase_of_mem (mem_range.mpr hq), card_range] using hh

/-- The finite 4/9 square-divisibility filter already has density 2/3. -/
theorem supportDensity_le_two_thirds_of_square_filter {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n ≠ 0 → ¬4 ∣ n ∧ ¬9 ∣ n) :
    supportDensity g ≤ 2 / 3 := by
  let R : Finset ℕ := (range 36).filter (fun r => r % 4 ≠ 0 ∧ r % 9 ≠ 0)
  have hcard : R.card = 24 := by decide
  have hh := supportDensity_le_residue_cover (q := 36) (by decide) R
    (filter_subset _ _) (g := g) (by
      intro n hn hgn
      rcases hg n hn hgn with ⟨h4, h9⟩
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (Nat.mod_lt n (by decide)), ?_⟩
      rw [Nat.mod_mod_of_dvd n (by decide : 4 ∣ 36),
        Nat.mod_mod_of_dvd n (by decide : 9 ∣ 36)]
      exact ⟨by simpa only [Nat.dvd_iff_mod_eq_zero] using h4,
        by simpa only [Nat.dvd_iff_mod_eq_zero] using h9⟩)
  norm_num [hcard] at hh ⊢
  exact hh

end LambertDigits.Resonance.ZeroBlocks
