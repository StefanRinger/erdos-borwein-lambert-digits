import LambertDigits.Profiles.Adaptive.SharpnessRootTransform
import Mathlib.Data.Nat.Find

/-! # Exact integer stage assignment for the sharpness construction -/
noncomputable section
open Filter Finset
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive

/-- Paper: rem:profile-window-sharpness (Remark F.34), the actual
stage of an integer cell. Cells before the first endpoint belong to the
finite initial stage zero.
-/
def sharpnessStageIndex (starts : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.findGreatest (fun k => starts k≤n) n

/-- Paper: rem:profile-window-sharpness (Remark F.34), every strictly
increasing integer endpoint sequence dominates its stage index.
-/
theorem sharpnessStageStartGeIndex {starts : ℕ → ℕ} (hs : StrictMono starts)
    (k : ℕ) : k≤starts k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h := hs (Nat.lt_succ_self k)
    exact (Nat.succ_le_succ ih).trans (Nat.succ_le_of_lt h)

/-- Paper: rem:profile-window-sharpness (Remark F.34), each integer
cell in a genuine stage receives exactly that stage index.
-/
theorem sharpnessStageIndexOnStage {starts : ℕ → ℕ} (hs : StrictMono starts)
    {k n : ℕ} (hl : starts k≤n) (hu : n<starts (k+1)) :
    sharpnessStageIndex starts n=k := by
  have hkn : k≤n := (sharpnessStageStartGeIndex hs k).trans hl
  have hlo : k≤sharpnessStageIndex starts n := Nat.le_findGreatest hkn hl
  have hhi : sharpnessStageIndex starts n≤k := by
    by_contra h
    have hk : k+1≤sharpnessStageIndex starts n := by omega
    have hne : sharpnessStageIndex starts n≠0 := by omega
    have hstart : starts (sharpnessStageIndex starts n)≤n :=
      Nat.findGreatest_of_ne_zero (P := fun j => starts j≤n) rfl hne
    have hmono := hs.monotone hk
    omega
  exact Nat.le_antisymm hhi hlo

/-- Paper: rem:profile-window-sharpness (Remark F.34), stage indices
tend to infinity with the genuine cell position.
-/
theorem sharpnessStageIndexTendsto {starts : ℕ → ℕ} (hs : StrictMono starts) :
    Tendsto (sharpnessStageIndex starts) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (starts k)] with n hn
  exact Nat.le_findGreatest ((sharpnessStageStartGeIndex hs k).trans hn) hn

/-- Paper: rem:profile-window-sharpness (Remark F.34), a prescribed
stage sequence becomes a literal cell sequence through the proved index.
-/
def sharpnessStageValues {α : Type} (starts : ℕ → ℕ) (values : ℕ → α) (n : ℕ) : α :=
  values (sharpnessStageIndex starts n)

/-- Paper: rem:profile-window-sharpness (Remark F.34), prescribed
cell data are exactly constant on every stage, including its left endpoint.
-/
theorem sharpnessStageValuesOnStage {α : Type} (values : ℕ → α)
    {starts : ℕ → ℕ} (hs : StrictMono starts) {k n : ℕ}
    (hl : starts k≤n) (hu : n<starts (k+1)) :
    sharpnessStageValues starts values n=values k := by
  unfold sharpnessStageValues
  rw [sharpnessStageIndexOnStage hs hl hu]

/-- Paper: rem:profile-window-sharpness (Remark F.34), divergent
prescribed stage masses give divergent actual cell masses.
-/
theorem sharpnessStageValuesTendsto {starts : ℕ → ℕ} (hs : StrictMono starts)
    {values : ℕ → ℝ} (hv : Tendsto values atTop atTop) :
    Tendsto (sharpnessStageValues starts values) atTop atTop :=
  hv.comp (sharpnessStageIndexTendsto hs)

/-- Paper: rem:profile-window-sharpness (Remark F.34), choosing each
noninitial endpoint beyond its mass gives a uniform genuine cell bound;
the finite initial cells cost only the fixed first mass.
-/
theorem sharpnessStageMassLinearBound (starts mass : ℕ → ℕ)
    (hm : ∀k : ℕ,k≠0 → mass k≤starts k) (n : ℕ) :
    sharpnessStageValues starts mass n≤n+mass 0 := by
  let k := sharpnessStageIndex starts n
  change mass k≤n+mass 0
  by_cases hk : k=0
  · simp only [hk]
    omega
  · have hstart : starts k≤n := Nat.findGreatest_of_ne_zero (P := fun j => starts j≤n) rfl hk
    exact (hm k hk).trans (hstart.trans (Nat.le_add_right _ _))

/-- Paper: rem:profile-window-sharpness (Remark F.34), the exact
real version of the cell majorant consumed by the smooth root construction.
-/
theorem sharpnessStageMassRealBound (starts mass : ℕ → ℕ)
    (hm : ∀k : ℕ,k≠0 → mass k≤starts k) (n : ℕ) :
    sharpnessStageValues starts (fun k => (mass k : ℝ)) n≤(n : ℝ)+mass 0 := by
  have h := sharpnessStageMassLinearBound starts mass hm n
  change mass (sharpnessStageIndex starts n)≤n+mass 0 at h
  change (mass (sharpnessStageIndex starts n) : ℝ)≤(n : ℝ)+mass 0
  exact_mod_cast h

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.sharpnessStageIndexOnStage
#print axioms LambertDigits.Profiles.Adaptive.sharpnessStageIndexTendsto
#print axioms LambertDigits.Profiles.Adaptive.sharpnessStageMassRealBound
