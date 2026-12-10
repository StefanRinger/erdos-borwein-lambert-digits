import LambertDigits.Profiles.Adaptive.SharpnessStageChoice
import LambertDigits.Profiles.Adaptive.SharpnessStageCoding

/-! # The recorded finite stage history equals the true cell prefix -/
noncomputable section
open Filter Finset
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive

/-- Paper: rem:profile-window-sharpness (Remark F.34), cells in the
finite beginning receive the initial stage, with no artificial gap.
-/
theorem sharpnessStageIndexBeforeStart {starts : ℕ → ℕ} (hs : StrictMono starts)
    {n : ℕ} (hn : n<starts 0) : sharpnessStageIndex starts n=0 := by
  apply Nat.findGreatest_eq_zero_iff.mpr
  intro k _ _ hk
  have hmono := hs.monotone (Nat.zero_le k)
  omega

/-- Paper: rem:profile-window-sharpness (Remark F.34), the finite
initial prefix has exactly its recorded mass.
-/
theorem sharpnessStageMassInitial (mass : ℕ → ℕ) {starts : ℕ → ℕ}
    (hs : StrictMono starts) :
    (∑i∈range (starts 0),sharpnessStageValues starts mass i)=mass 0*starts 0 := by
  calc
    _ = ∑_i∈range (starts 0),mass 0 := by
      apply sum_congr rfl
      intro i hi
      unfold sharpnessStageValues
      rw [sharpnessStageIndexBeforeStart hs (mem_range.mp hi)]
    _ = _ := by simp [Nat.mul_comm]

/-- Paper: rem:profile-window-sharpness (Remark F.34), the true
integer prefix gains exactly the constant mass of the current stage.
-/
theorem sharpnessStageMassStep (mass : ℕ → ℕ) {starts : ℕ → ℕ}
    (hs : StrictMono starts) (k : ℕ) :
    (∑i∈range (starts (k+1)),sharpnessStageValues starts mass i)=
      (∑i∈range (starts k),sharpnessStageValues starts mass i)+
        mass k*(starts (k+1)-starts k) := by
  rw [←sum_range_add_sum_Ico _ (hs.monotone (Nat.le_succ k))]
  congr 1
  calc
    _ = ∑_i∈Ico (starts k) (starts (k+1)),mass k := by
      apply sum_congr rfl
      intro i hi
      exact sharpnessStageValuesOnStage mass hs (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
    _ = _ := by simp [Nat.mul_comm]

/-- Paper: rem:profile-window-sharpness (Remark F.34), the prefix
mass supplied to every exceptional-scale choice is the actual mass of
all previous cells in the final infinite construction.
-/
theorem sharpnessStageRecordsPrefixExact (mass lower : ℕ → ℕ) (afterSample : ℝ → ℕ)
    (good : ℕ → ℕ → ℕ → ℝ → Prop)
    (hex : ∀k s c : ℕ,∀X : ℝ,∃Y : ℝ,X≤Y ∧ good k s c Y) (k : ℕ) :
    let records := sharpnessStageRecords mass lower afterSample good hex
    let starts := fun j => (records j).start
    (∑i∈range (starts k),sharpnessStageValues starts mass i)=(records k).prefixMass := by
  let records := sharpnessStageRecords mass lower afterSample good hex
  let starts := fun j => (records j).start
  have hs : StrictMono starts := sharpnessStageRecordsStrictMono mass lower afterSample good hex
  change (∑i∈range (starts k),sharpnessStageValues starts mass i)=(records k).prefixMass
  induction k with
  | zero => exact sharpnessStageMassInitial mass hs
  | succ k ih =>
    rw [sharpnessStageMassStep mass hs k,ih]
    exact (sharpnessStageRecordsMassStep mass lower afterSample good hex k).symm

/-- Paper: rem:profile-window-sharpness (Remark F.34), every chosen
scale satisfies its prescribed condition with the genuine final coefficient
prefix, despite having been chosen before all subsequent stages.
-/
theorem sharpnessStageRecordsActualGood (mass lower : ℕ → ℕ) (afterSample : ℝ → ℕ)
    (good : ℕ → ℕ → ℕ → ℝ → Prop)
    (hex : ∀k s c : ℕ,∀X : ℝ,∃Y : ℝ,X≤Y ∧ good k s c Y) (k : ℕ) :
    let records := sharpnessStageRecords mass lower afterSample good hex
    let starts := fun j => (records j).start
    good k (starts k) (∑i∈range (starts k),sharpnessStageValues starts mass i)
      (records k).sample := by
  dsimp only
  rw [sharpnessStageRecordsPrefixExact]
  exact (sharpnessStageRecordsSampleSpec mass lower afterSample good hex k).2

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.sharpnessStageRecordsPrefixExact
#print axioms LambertDigits.Profiles.Adaptive.sharpnessStageRecordsActualGood
