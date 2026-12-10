import LambertDigits.Profiles.Adaptive.LocalClass
import Mathlib.Algebra.BigOperators.Intervals

/-! # Finite jump coverage without any original profile-window hypothesis

In the profile-independent jump-site argument, a shift
may depend on every other coordinate; only its pointwise size is used.
-/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Profiles.Adaptive.PositiveJump

/-- Paper: prop:positive (Proposition F.32), finite jump coverage with plateaus.
-/
def jumpSites (ψ : ℕ → ℤ) (a b : ℕ) : Finset ℕ :=
  (Ico a b).filter (fun k => ψ (k + 1) ≠ ψ k)

/-- Paper: prop:positive (Proposition F.32), reflection preserves jump sites.
-/
@[simp] theorem jumpSitesNeg (ψ : ℕ → ℤ) (a b : ℕ) :
    jumpSites (fun k => -ψ k) a b = jumpSites ψ a b := by
  ext k
  simp [jumpSites]

/-- Paper: prop:positive (Proposition F.32), finite jump coverage with plateaus.
-/
theorem jumpSitesCardLe {ψ : ℕ → ℤ} {a b : ℕ}
    (hab : a ≤ b) (hmono : MonotoneOn ψ (Set.Icc a b)) :
    ((jumpSites ψ a b).card : ℤ) ≤ ψ b - ψ a := by
  have hsub : jumpSites ψ a b ⊆ Ico a b := filter_subset _ _
  have hstep (k : ℕ) (hk : k ∈ Ico a b) : 0 ≤ ψ (k + 1) - ψ k := by
    rcases mem_Ico.mp hk with ⟨hak, hkb⟩
    exact sub_nonneg.mpr (hmono
      (Set.mem_Icc.mpr ⟨hak, hkb.le⟩)
      (Set.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega))
  have hjump (k : ℕ) (hk : k ∈ jumpSites ψ a b) :
      1 ≤ ψ (k + 1) - ψ k := by
    have hn := hstep k (hsub hk)
    have hne := (mem_filter.mp hk).2
    omega
  calc
    ((jumpSites ψ a b).card : ℤ) =
        ∑ k ∈ jumpSites ψ a b, (1 : ℤ) := by simp
    _ ≤ ∑ k ∈ jumpSites ψ a b, (ψ (k + 1) - ψ k) :=
      sum_le_sum hjump
    _ ≤ ∑ k ∈ Ico a b, (ψ (k + 1) - ψ k) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hstep k hk)
    _ = ψ b - ψ a := sum_Ico_sub ψ hab

/-- Paper: prop:positive (Proposition F.32), finite jump coverage with plateaus.
-/
theorem jumpSitesCardLeAntitone {ψ : ℕ → ℤ} {a b : ℕ}
    (hab : a ≤ b) (hanti : AntitoneOn ψ (Set.Icc a b)) :
    ((jumpSites ψ a b).card : ℤ) ≤ ψ a - ψ b := by
  have hm : MonotoneOn (fun k => -ψ k) (Set.Icc a b) := by
    intro x hx y hy hxy
    exact neg_le_neg (hanti hx hy hxy)
  have h := jumpSitesCardLe hab hm
  rw [jumpSitesNeg] at h
  omega

/-- Paper: prop:positive (Proposition F.32), finite jump coverage with plateaus.
-/
theorem jumpSitesCardLeVariation {ψ : ℕ → ℤ} {a b : ℕ}
    (hab : a ≤ b)
    (hmono : MonotoneOn ψ (Set.Icc a b) ∨ AntitoneOn ψ (Set.Icc a b)) :
    ((jumpSites ψ a b).card : ℝ) ≤
      |(ψ b : ℝ) - (ψ a : ℝ)| := by
  rcases hmono with hm | ha
  · have hz := jumpSitesCardLe hab hm
    have hr : ((jumpSites ψ a b).card : ℝ) ≤
        (ψ b : ℝ) - (ψ a : ℝ) := by exact_mod_cast hz
    exact hr.trans (le_abs_self _)
  · have hz := jumpSitesCardLeAntitone hab ha
    have hr : ((jumpSites ψ a b).card : ℝ) ≤
        (ψ a : ℝ) - (ψ b : ℝ) := by exact_mod_cast hz
    calc
      _ ≤ |(ψ a : ℝ) - (ψ b : ℝ)| := hr.trans (le_abs_self _)
      _ = |(ψ b : ℝ) - (ψ a : ℝ)| := abs_sub_comm _ _

/-- Paper: prop:positive (Proposition F.32), finite jump coverage with plateaus.
-/
theorem changeContainsJump {ψ : ℕ → ℤ} {z r : ℕ}
    (hne : ψ (z + r) ≠ ψ z) :
    ∃ k : ℕ, z ≤ k ∧ k < z + r ∧ ψ (k + 1) ≠ ψ k := by
  revert hne
  induction r with
  | zero =>
      intro hne
      exact (hne (by simp)).elim
  | succ r ih =>
      intro hne
      by_cases hlast : ψ (z + (r + 1)) = ψ (z + r)
      · have hprev : ψ (z + r) ≠ ψ z := by
          intro heq
          exact hne (hlast.trans heq)
        obtain ⟨k, hzk, hkr, hk⟩ := ih hprev
        exact ⟨k, hzk, by omega, hk⟩
      · refine ⟨z + r, by omega, by omega, ?_⟩
        simpa only [Nat.add_assoc] using hlast

/-- Paper: prop:positive (Proposition F.32), finite jump coverage with plateaus.
-/
def backwardWindow (R k : ℕ) : Finset ℕ :=
  Ico (k + 1 - R) (k + 1)

/-- Paper: prop:positive (Proposition F.32), finite jump coverage with plateaus.
-/
theorem backwardWindowCardBound (R k : ℕ) :
    (backwardWindow R k).card ≤ R := by
  rw [backwardWindow, Nat.card_Ico]
  omega

/-- Paper: prop:positive (Proposition F.32), finite jump coverage with plateaus.
-/
def jumpCover (ψ : ℕ → ℤ) (a b R : ℕ) : Finset ℕ :=
  (jumpSites ψ a b).biUnion (backwardWindow R)

/-- Paper: prop:positive (Proposition F.32), finite jump coverage with plateaus.
-/
theorem jumpCoverCardBound (ψ : ℕ → ℤ) (a b R : ℕ) :
    (jumpCover ψ a b R).card ≤
      R * (jumpSites ψ a b).card := by
  calc
    _ ≤ (jumpSites ψ a b).card * R :=
      card_biUnion_le_card_mul _ _ R
        (fun k _ => backwardWindowCardBound R k)
    _ = R * (jumpSites ψ a b).card := Nat.mul_comm _ _

/-- Paper: prop:positive (Proposition F.32), finite jump coverage with plateaus.
-/
theorem changeMemJumpCover {ψ : ℕ → ℤ}
    {a b z r R : ℕ} (haz : a ≤ z) (hbr : z + r ≤ b) (hrR : r ≤ R)
    (hne : ψ (z + r) ≠ ψ z) :
    z ∈ jumpCover ψ a b R := by
  obtain ⟨k, hzk, hkr, hk⟩ := changeContainsJump hne
  apply mem_biUnion.mpr
  refine ⟨k, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hk⟩, ?_⟩
  change z ∈ Ico (k + 1 - R) (k + 1)
  exact mem_Ico.mpr ⟨by omega, by omega⟩

/-- Paper: prop:positive (Proposition F.32), finite jump coverage with plateaus.
-/
def changeStarts (ψ : ℕ → ℤ) (a b R : ℕ) : Finset ℕ :=
  (Icc a b).filter (fun z =>
    ∃ r : ℕ, r ≤ R ∧ z + r ≤ b ∧ ψ (z + r) ≠ ψ z)

/-- Paper: prop:positive (Proposition F.32), finite jump coverage with plateaus.
-/
theorem changeStartsSubsetJumpCover
    (ψ : ℕ → ℤ) (a b R : ℕ) :
    changeStarts ψ a b R ⊆ jumpCover ψ a b R := by
  intro z hz
  rcases mem_filter.mp hz with ⟨hz, r, hrR, hbr, hne⟩
  exact changeMemJumpCover (mem_Icc.mp hz).1 hbr hrR hne

/-- Paper: prop:positive (Proposition F.32), finite jump coverage with plateaus.
-/
theorem changeStartsCardBound (ψ : ℕ → ℤ) (a b R : ℕ) :
    (changeStarts ψ a b R).card ≤
      R * (jumpSites ψ a b).card :=
  (card_le_card (changeStartsSubsetJumpCover ψ a b R)).trans
    (jumpCoverCardBound ψ a b R)

end LambertDigits.Profiles.Adaptive.PositiveJump
