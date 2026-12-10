import LambertDigits.Profiles.Adaptive.SharpnessStages

/-! # The actual recursive interleaving of stages and exceptional scales -/
noncomputable section
open Filter Finset
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive

/-- Paper: rem:profile-window-sharpness (Remark F.34), finite state
known before the next endpoint is chosen. The prefix mass records all
previous choices, so a scale condition can depend on the true centering.
-/
structure SharpnessStageRecord where
  start : ℕ
  prefixMass : ℕ
  sample : ℝ

/-- Paper: rem:profile-window-sharpness (Remark F.34), choose one true
exceptional scale only after its endpoint and complete previous mass are fixed.
-/
def sharpnessChooseSample (good : ℕ → ℕ → ℕ → ℝ → Prop)
    (hex : ∀k s c : ℕ,∀X : ℝ,∃Y : ℝ,X≤Y ∧ good k s c Y)
    (k s c : ℕ) : ℝ :=
  Classical.choose (hex k s c k)

/-- Paper: rem:profile-window-sharpness (Remark F.34), the chosen
scale has both its actual prescribed property and a diverging lower bound.
-/
theorem sharpnessChooseSampleSpec (good : ℕ → ℕ → ℕ → ℝ → Prop)
    (hex : ∀k s c : ℕ,∀X : ℝ,∃Y : ℝ,X≤Y ∧ good k s c Y) (k s c : ℕ) :
    (k : ℝ)≤sharpnessChooseSample good hex k s c ∧
      good k s c (sharpnessChooseSample good hex k s c) :=
  Classical.choose_spec (hex k s c k)

/-- Paper: rem:profile-window-sharpness (Remark F.34), the next
endpoint is chosen after the current scale and beyond every fixed next-stage
threshold. Subsequent choices cannot alter the current stage or prefix.
-/
def sharpnessNextRecord (mass lower : ℕ → ℕ) (afterSample : ℝ → ℕ)
    (good : ℕ → ℕ → ℕ → ℝ → Prop)
    (hex : ∀k s c : ℕ,∀X : ℝ,∃Y : ℝ,X≤Y ∧ good k s c Y)
    (k : ℕ) (s : SharpnessStageRecord) : SharpnessStageRecord :=
  let next := max (s.start+4) (max (lower (k+1)) (afterSample s.sample+1))
  let accum := s.prefixMass+mass k*(next-s.start)
  ⟨next,accum,sharpnessChooseSample good hex (k+1) next accum⟩

/-- Paper: rem:profile-window-sharpness (Remark F.34), an actual
recursive choice of all stages, including the finite initial cell mass.
-/
def sharpnessStageRecords (mass lower : ℕ → ℕ) (afterSample : ℝ → ℕ)
    (good : ℕ → ℕ → ℕ → ℝ → Prop)
    (hex : ∀k s c : ℕ,∀X : ℝ,∃Y : ℝ,X≤Y ∧ good k s c Y) :
    ℕ → SharpnessStageRecord :=
  Nat.rec
    (let start := max 1 (lower 0)
     let accum := mass 0*start
     ⟨start,accum,sharpnessChooseSample good hex 0 start accum⟩)
    (sharpnessNextRecord mass lower afterSample good hex)

/-- Paper: rem:profile-window-sharpness (Remark F.34), all chosen
endpoints exceed the arbitrary prescribed lower thresholds.
-/
theorem sharpnessStageRecordsLower (mass lower : ℕ → ℕ) (afterSample : ℝ → ℕ)
    (good : ℕ → ℕ → ℕ → ℝ → Prop)
    (hex : ∀k s c : ℕ,∀X : ℝ,∃Y : ℝ,X≤Y ∧ good k s c Y) (k : ℕ) :
    lower k≤(sharpnessStageRecords mass lower afterSample good hex k).start := by
  cases k with
  | zero => exact le_max_right _ _
  | succ k => exact (le_max_left _ _).trans (le_max_right _ _)

/-- Paper: rem:profile-window-sharpness (Remark F.34), every chosen
stage has width at least four, including boundaries crossing adjacent stages.
-/
theorem sharpnessStageRecordsGap (mass lower : ℕ → ℕ) (afterSample : ℝ → ℕ)
    (good : ℕ → ℕ → ℕ → ℝ → Prop)
    (hex : ∀k s c : ℕ,∀X : ℝ,∃Y : ℝ,X≤Y ∧ good k s c Y) (k : ℕ) :
    (sharpnessStageRecords mass lower afterSample good hex k).start+4≤
      (sharpnessStageRecords mass lower afterSample good hex (k+1)).start :=
  le_max_left _ _

/-- Paper: rem:profile-window-sharpness (Remark F.34), the recursively
chosen endpoints are strictly increasing.
-/
theorem sharpnessStageRecordsStrictMono (mass lower : ℕ → ℕ) (afterSample : ℝ → ℕ)
    (good : ℕ → ℕ → ℕ → ℝ → Prop)
    (hex : ∀k s c : ℕ,∀X : ℝ,∃Y : ℝ,X≤Y ∧ good k s c Y) :
    StrictMono (fun k => (sharpnessStageRecords mass lower afterSample good hex k).start) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h := sharpnessStageRecordsGap mass lower afterSample good hex k
  omega

/-- Paper: rem:profile-window-sharpness (Remark F.34), the next endpoint
lies strictly beyond the just chosen reference scale's required central band.
-/
theorem sharpnessStageRecordsAfterSample (mass lower : ℕ → ℕ) (afterSample : ℝ → ℕ)
    (good : ℕ → ℕ → ℕ → ℝ → Prop)
    (hex : ∀k s c : ℕ,∀X : ℝ,∃Y : ℝ,X≤Y ∧ good k s c Y) (k : ℕ) :
    afterSample (sharpnessStageRecords mass lower afterSample good hex k).sample<
      (sharpnessStageRecords mass lower afterSample good hex (k+1)).start := by
  have h : afterSample (sharpnessStageRecords mass lower afterSample good hex k).sample+1≤
      (sharpnessStageRecords mass lower afterSample good hex (k+1)).start :=
    (le_max_right _ _).trans (le_max_right _ _)
  omega

/-- Paper: rem:profile-window-sharpness (Remark F.34), every scale is
chosen with its real finite history, and the scales tend to infinity.
-/
theorem sharpnessStageRecordsSampleSpec (mass lower : ℕ → ℕ) (afterSample : ℝ → ℕ)
    (good : ℕ → ℕ → ℕ → ℝ → Prop)
    (hex : ∀k s c : ℕ,∀X : ℝ,∃Y : ℝ,X≤Y ∧ good k s c Y) (k : ℕ) :
    let s := sharpnessStageRecords mass lower afterSample good hex k
    (k : ℝ)≤s.sample ∧ good k s.start s.prefixMass s.sample := by
  cases k with
  | zero => exact sharpnessChooseSampleSpec good hex _ _ _
  | succ k => exact sharpnessChooseSampleSpec good hex _ _ _

/-- Paper: rem:profile-window-sharpness (Remark F.34), the exact
recorded mass recursion is independent of every later stage.
-/
theorem sharpnessStageRecordsMassStep (mass lower : ℕ → ℕ) (afterSample : ℝ → ℕ)
    (good : ℕ → ℕ → ℕ → ℝ → Prop)
    (hex : ∀k s c : ℕ,∀X : ℝ,∃Y : ℝ,X≤Y ∧ good k s c Y) (k : ℕ) :
    (sharpnessStageRecords mass lower afterSample good hex (k+1)).prefixMass=
      (sharpnessStageRecords mass lower afterSample good hex k).prefixMass+
      mass k*((sharpnessStageRecords mass lower afterSample good hex (k+1)).start-
        (sharpnessStageRecords mass lower afterSample good hex k).start) := rfl

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.sharpnessStageRecordsStrictMono
#print axioms LambertDigits.Profiles.Adaptive.sharpnessStageRecordsSampleSpec
#print axioms LambertDigits.Profiles.Adaptive.sharpnessStageRecordsMassStep
