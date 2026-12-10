import LambertDigits.Foundations.Canonical.Binary.NaturalWordSequences

/-! # Actual one-based starting-position parities

. The existing resonance phase is the prefix length
m modulo two. The first digit of the following word is h=m+1. This
file keeps that shift explicit and proves the finite endpoint error.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Classical Topology
namespace LambertDigits.Applications.Extensions

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the actual first
digit h is positive and has parity a. Words may extend beyond X;
the normalization counts their starting positions. -/
def binaryStartingParityFrequency (a : ℕ) (α : ℝ) (L v : ℕ) (X : ℝ) : ℝ :=
  2 / X * (((Ioc 0 ⌊X⌋₊).filter (fun h => h % 2 = a ∧
    LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 2 L |α| (h - 1) = v)).card : ℝ)

theorem binaryStartParityCountEqRange (a : ℕ) (ha : a < 2)
    (α : ℝ) (L v N : ℕ) :
    ((Ioc 0 N).filter (fun h => h % 2 = a ∧
      LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 2 L |α| (h - 1) = v)).card =
    ((range N).filter (fun m => m % 2 = (a + 1) % 2 ∧
      LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 2 L |α| m = v)).card := by
  symm
  apply card_bij (fun m _ => m + 1)
  · intro m hm
    rcases mem_filter.mp hm with ⟨hmN, hmpar, hmword⟩
    have hmN' := mem_range.mp hmN
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · omega
    · simpa only [Nat.add_sub_cancel] using hmword
  · intro m hm n hn he
    omega
  · intro h hh
    rcases mem_filter.mp hh with ⟨hhN, hhpar, hhword⟩
    rcases mem_Ioc.mp hhN with ⟨hh0, hhN⟩
    refine ⟨h - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_, hhword⟩, by omega⟩
    omega

theorem rangeIocPredicateCountError (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    |(((range N).filter P).card : ℝ) - (((Ioc 0 N).filter P).card : ℝ)| ≤ 1 := by
  let A := (range N).filter P
  let B := (Ioc 0 N).filter P
  have hAB : A ⊆ insert 0 B := by
    intro m hm
    rcases mem_filter.mp hm with ⟨hmN, hmP⟩
    by_cases hm0 : m = 0
    · exact mem_insert.mpr (Or.inl hm0)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hm0, (mem_range.mp hmN).le⟩, hmP⟩))
  have hBA : B ⊆ insert N A := by
    intro m hm
    rcases mem_filter.mp hm with ⟨hmN, hmP⟩
    by_cases hmTop : m = N
    · exact mem_insert.mpr (Or.inl hmTop)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr
        ⟨mem_range.mpr (lt_of_le_of_ne (mem_Ioc.mp hmN).2 hmTop), hmP⟩))
  have hAc : A.card ≤ B.card + 1 := (card_le_card hAB).trans (card_insert_le 0 B)
  have hBc : B.card ≤ A.card + 1 := (card_le_card hBA).trans (card_insert_le N A)
  have hAr : (A.card : ℝ) ≤ (B.card : ℝ) + 1 := by exact_mod_cast hAc
  have hBr : (B.card : ℝ) ≤ (A.card : ℝ) + 1 := by exact_mod_cast hBc
  change |(A.card : ℝ) - (B.card : ℝ)| ≤ 1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the actual first-digit
parity a corresponds to prefix phase a+1 modulo two, with one endpoint
count and the literal real scale X. -/
theorem binaryStartingParityError (a : ℕ) (ha : a < 2)
    (α : ℝ) (L v : ℕ) {X : ℝ} (hX : 0 < X) :
    |binaryStartingParityFrequency a α L v X -
      LambertDigits.Binary.phaseWordNaturalFrequency 2 2 ((a + 1) % 2) α L v X| ≤ 2 / X := by
  let P : ℕ → Prop := fun m => m % 2 = (a + 1) % 2 ∧
    LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 2 L |α| m = v
  unfold binaryStartingParityFrequency LambertDigits.Binary.phaseWordNaturalFrequency
  rw [binaryStartParityCountEqRange a ha α L v ⌊X⌋₊]
  change |2 / X * (((range ⌊X⌋₊).filter P).card : ℝ) -
    2 / X * (((Ioc 0 ⌊X⌋₊).filter P).card : ℝ)| ≤ 2 / X
  rw [← mul_sub, abs_mul, abs_of_pos (div_pos (by norm_num) hX)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (rangeIocPredicateCountError P ⌊X⌋₊) (by positivity : 0 ≤ (2 : ℝ) / X)

theorem binaryStartingParityDifferenceTendsto (a : ℕ) (ha : a < 2)
    (α : ℝ) (L v : ℕ) :
    Tendsto (fun X : ℝ => binaryStartingParityFrequency a α L v X -
      LambertDigits.Binary.phaseWordNaturalFrequency 2 2 ((a + 1) % 2) α L v X)
      atTop (𝓝 0) := by
  have he : Tendsto (fun X : ℝ => 2 / X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), he.eventually (gt_mem_nhds hε)]
    with X hX hsmall
  rw [Real.dist_eq, sub_zero]
  exact (binaryStartingParityError a ha α L v hX).trans_lt hsmall

/-- Paper: prop:carry-phase-d4 (Proposition D.2), translation from the
original resonance phase to the actual parity of the first word digit. -/
theorem binaryStartingParityTendsto (a : ℕ) (ha : a < 2)
    (α : ℝ) (L v : ℕ) {p : ℝ}
    (hphase : Tendsto
      (LambertDigits.Binary.phaseWordNaturalFrequency 2 2 ((a + 1) % 2) α L v)
      atTop (𝓝 p)) :
    Tendsto (binaryStartingParityFrequency a α L v) atTop (𝓝 p) := by
  have he : (fun X : ℝ =>
      LambertDigits.Binary.phaseWordNaturalFrequency 2 2 ((a + 1) % 2) α L v X +
        (binaryStartingParityFrequency a α L v X -
          LambertDigits.Binary.phaseWordNaturalFrequency 2 2 ((a + 1) % 2) α L v X)) =
      binaryStartingParityFrequency a α L v := by
    funext X
    ring
  simpa only [he, add_zero] using
    hphase.add (binaryStartingParityDifferenceTendsto a ha α L v)

end LambertDigits.Applications.Extensions
