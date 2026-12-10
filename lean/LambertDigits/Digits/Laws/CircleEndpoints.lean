import LambertDigits.Digits.Laws.CircleCylinder
import LambertDigits.Digits.Laws.CompoundPoisson

/-! # Explicit parity constants and the unmarked binary circle law. -/

open MeasureTheory

namespace LambertDigits.Digits.Laws

noncomputable section

def binaryParityLower : ℝ := (1 - Real.exp (-2)) / 2
def binaryParityUpper : ℝ := (1 + Real.exp (-2)) / 2

theorem binaryParityLower_pos : 0 < binaryParityLower := by
  have h : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  dsimp [binaryParityLower]
  linarith

theorem binaryParityUpper_pos : 0 < binaryParityUpper := by
  dsimp [binaryParityUpper]
  linarith [Real.exp_pos (-2)]

theorem binaryParityUpper_lt_one : binaryParityUpper < 1 := by
  have h : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  dsimp [binaryParityUpper]
  linarith

theorem poissonOne_parityMass_bounds (a b : ℕ) (hb : b < 2) :
    binaryParityLower ≤ parityMass poissonOne a b ∧
    parityMass poissonOne a b ≤ binaryParityUpper :=
  integral_poissonOne_parity_bounds a b hb

def unmarkedCircleLaw : Measure ℝ := binaryCircleLaw poissonOne

instance unmarkedCircleLaw_probability : IsProbabilityMeasure unmarkedCircleLaw := by
  unfold unmarkedCircleLaw
  infer_instance

theorem unmarkedCircleLaw_word_bounds (R v : ℕ) (hv : v < 2 ^ R) :
    binaryParityLower ^ R ≤ binaryWordMass unmarkedCircleLaw R v ∧
    binaryWordMass unmarkedCircleLaw R v ≤ binaryParityUpper ^ R :=
  binaryCircleLaw_word_bounds poissonOne integrable_poissonOne_natCast
    binaryParityLower_pos.le binaryParityUpper_pos.le poissonOne_parityMass_bounds R v hv

instance unmarkedCircleLaw_nullSingletonClass : NullSingletonClass unmarkedCircleLaw :=
  binaryCircleLaw_nullSingletonClass poissonOne integrable_poissonOne_natCast
    binaryParityLower_pos.le binaryParityUpper_pos.le binaryParityUpper_lt_one
    poissonOne_parityMass_bounds

theorem unmarkedCircleLaw_Ico_bounds (R v : ℕ) (hv : v < 2 ^ R) :
    binaryParityLower ^ R ≤ unmarkedCircleLaw.real
      (Set.Ico ((v : ℝ) / (2 : ℝ) ^ R) (((v : ℝ) + 1) / (2 : ℝ) ^ R)) ∧
    unmarkedCircleLaw.real
      (Set.Ico ((v : ℝ) / (2 : ℝ) ^ R) (((v : ℝ) + 1) / (2 : ℝ) ^ R)) ≤
        binaryParityUpper ^ R := by
  change binaryParityLower ^ R ≤ (binaryCircleLaw poissonOne).real _ ∧
    (binaryCircleLaw poissonOne).real _ ≤ binaryParityUpper ^ R
  rw [← binaryCircleLaw_wordMass_eq_Ico]
  exact unmarkedCircleLaw_word_bounds R v hv

theorem tauColumnLaw_parityMass_bounds (π : MarkDensity) (hπ : marksDensities π)
    (a b : ℕ) (hb : b < 2) :
    binaryParityLower ≤ parityMass (tauColumnLaw π hπ) a b ∧
    parityMass (tauColumnLaw π hπ) a b ≤ binaryParityUpper :=
  tauColumnLaw_parity_bounds π hπ a b hb

theorem tauCircleLaw_word_bounds (π : MarkDensity) (hπ : marksDensities π)
    (R v : ℕ) (hv : v < 2 ^ R) :
    binaryParityLower ^ R ≤ binaryWordMass (tauCircleLaw π hπ) R v ∧
    binaryWordMass (tauCircleLaw π hπ) R v ≤ binaryParityUpper ^ R :=
  binaryCircleLaw_word_bounds (tauColumnLaw π hπ) (tauColumnLaw_integrable_natCast π hπ)
    binaryParityLower_pos.le binaryParityUpper_pos.le (tauColumnLaw_parityMass_bounds π hπ) R v hv

instance tauCircleLaw_nullSingletonClass (π : MarkDensity) (hπ : marksDensities π) :
    NullSingletonClass (tauCircleLaw π hπ) :=
  binaryCircleLaw_nullSingletonClass (tauColumnLaw π hπ) (tauColumnLaw_integrable_natCast π hπ)
    binaryParityLower_pos.le binaryParityUpper_pos.le binaryParityUpper_lt_one
    (tauColumnLaw_parityMass_bounds π hπ)

theorem tauCircleLaw_Ico_bounds (π : MarkDensity) (hπ : marksDensities π)
    (R v : ℕ) (hv : v < 2 ^ R) :
    binaryParityLower ^ R ≤ (tauCircleLaw π hπ).real
      (Set.Ico ((v : ℝ) / (2 : ℝ) ^ R) (((v : ℝ) + 1) / (2 : ℝ) ^ R)) ∧
    (tauCircleLaw π hπ).real
      (Set.Ico ((v : ℝ) / (2 : ℝ) ^ R) (((v : ℝ) + 1) / (2 : ℝ) ^ R)) ≤
        binaryParityUpper ^ R := by
  change binaryParityLower ^ R ≤ (binaryCircleLaw (tauColumnLaw π hπ)).real _ ∧
    (binaryCircleLaw (tauColumnLaw π hπ)).real _ ≤ binaryParityUpper ^ R
  rw [← binaryCircleLaw_wordMass_eq_Ico]
  exact tauCircleLaw_word_bounds π hπ R v hv

end
end LambertDigits.Digits.Laws

#print axioms LambertDigits.Digits.Laws.unmarkedCircleLaw_Ico_bounds
#print axioms LambertDigits.Digits.Laws.unmarkedCircleLaw_nullSingletonClass
#print axioms LambertDigits.Digits.Laws.tauCircleLaw_Ico_bounds
#print axioms LambertDigits.Digits.Laws.tauCircleLaw_nullSingletonClass
