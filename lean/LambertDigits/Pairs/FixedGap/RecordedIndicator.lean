import LambertDigits.Pairs.FixedGap.CappedPeriod
import LambertDigits.Pairs.FixedGap.ClassFactor

/-! # The exact periodic recorded indicator and its class mass -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap

set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:sg-progressions (Lemma C.2), the recorded divisibility
event. It retains the original exponent t and signed target m. -/
def recordedPhase {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (u : ℝ) (b : ℕ) (m : ℤ) (n : ℕ) : Prop :=
  (t : ℤ) ∣ (recordedExponent d u (n+b) : ℤ) - recordedExponent d u n - m

/-- Paper: lem:sg-progressions (Lemma C.2), the complex indicator
used by the actual classwise Poisson comparison. -/
def recordedIndicator {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (u : ℝ) (b : ℕ) (m : ℤ) (n : ℕ) : ℂ :=
  if recordedPhase d u b m n then 1 else 0

/-- Paper: lem:sg-progressions (Lemma C.2), the actual recorded
phase is constant on each Q-class, at both shifted arguments. -/
theorem recordedPhaseModEq {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    {u : ℝ} (b : ℕ) (m : ℤ) {n k : ℕ}
    (hmod : Nat.ModEq (modelPeriod u) n k) :
    recordedPhase d u b m n ↔ recordedPhase d u b m k := by
  unfold recordedPhase
  rw [recordedExponentModEq d (hmod.add_right b), recordedExponentModEq d hmod]

/-- Paper: lem:sg-progressions (Lemma C.2), exact Q-periodicity
of the true recorded indicator, including the zero residue. -/
theorem recordedIndicatorPeriodic {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (u : ℝ) (b : ℕ) (m : ℤ) :
    Function.Periodic (recordedIndicator d u b m) (modelPeriod u) := by
  intro n
  have hm : Nat.ModEq (modelPeriod u) (n + modelPeriod u) n := by simp [Nat.ModEq]
  simp only [recordedIndicator, recordedPhaseModEq d b m hm]

/-- Paper: lem:sg-progressions (Lemma C.2), the recorded class
weight is one-bounded everywhere. -/
theorem recordedIndicatorNorm {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (u : ℝ) (b : ℕ) (m : ℤ) (n : ℕ) : ‖recordedIndicator d u b m n‖ ≤ 1 := by
  unfold recordedIndicator
  split_ifs <;> norm_num

/-- Paper: lem:sg-progressions (Lemma C.2), the model-class main
coefficient is exactly D(s,W), with the original signed residue s. -/
theorem recordedClassMass {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (u : ℝ) (b : ℕ) (m s : ℤ) {W : ℕ} (hW : 0 < W) :
    (((W : ℝ) / modelPeriod u : ℝ) : ℂ) *
        (∑ a ∈ progressionSubclasses (modelPeriod u) W (naturalResidue W s),
          recordedIndicator d u b m a.val) = (classFactor d b m s W u : ℂ) := by
  let A := (progressionSubclasses (modelPeriod u) W (naturalResidue W s)).filter
    (fun a => recordedPhase d u b m a.val)
  have hs : (∑ a ∈ progressionSubclasses (modelPeriod u) W (naturalResidue W s),
      recordedIndicator d u b m a.val) = (A.card : ℂ) := by
    simp only [A, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      recordedIndicator]
  have hc : A.card = ((range (modelPeriod u)).filter (fun n : ℕ =>
      (n : ℤ) % (W : ℤ) = s % (W : ℤ) ∧ recordedPhase d u b m n)).card := by
    symm
    apply card_bij (fun n hn =>
      (⟨n, mem_range.mp (mem_filter.mp hn).1⟩ : Fin (modelPeriod u)))
    · intro n hn
      obtain ⟨hnQ, hnW, hnPhase⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        (integerResidueIff hW s n).mp hnW⟩, hnPhase⟩
    · intro n hn k hk he
      exact congrArg Fin.val he
    · intro a ha
      obtain ⟨haClass, haPhase⟩ := mem_filter.mp ha
      refine ⟨a.val, mem_filter.mpr ⟨mem_range.mpr a.isLt,
        (integerResidueIff hW s a.val).mpr (mem_filter.mp haClass).2, haPhase⟩, ?_⟩
      rfl
  rw [hs, hc]
  simp only [classFactor, recordedPhase, Complex.ofReal_mul, Complex.ofReal_natCast]

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.recordedClassMass
