import LambertDigits.MultiValue.Model.Exponential.RealRemainder
import LambertDigits.MultiValue.Model.Exponential.RealTowerAtoms

/-! # The finite word atom of the actual real-size selection

all exposure, free-card and lower-tail inputs to the
finite tower follow from the literal selection. The remaining numerical
inputs are the displayed scale inequalities and coefficient interval
count. No causal protocol or tail bound is assumed independently.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential

open Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical

namespace RealCellSelection

variable {κ D : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq D]
  {A : κ → Type*} [∀ c, Fintype (A c)] [∀ c, DecidableEq (A c)]
  (S : RealCellSelection A) (owner : κ → D)

def tailFactor (a : ℝ) (N : ℕ) : ℝ :=
  a ^ (-S.k) / (1 - a ^ (-S.k)) + (N : ℝ) * a ^ (-(S.H : ℝ))

def hiddenBound (a ρmax : ℝ) (N : ℕ) (i : Fin S.ordered.length) : ℝ :=
  ρmax * a ^ S.sizeOf (S.ordered.get i) * S.tailFactor a N

/-- The actual active reserve supplies the denominator of the exchange
step. This is the displayed lower threshold from the selection. -/
theorem free_count_ge_threshold (i : Fin S.ordered.length) :
    S.threshold (S.ordered.get i).1 ≤
      ((Fintype.card (A (S.ordered.get i).1) - (S.opened i (S.ordered.get i).1).card : ℕ) : ℝ) := by
  have h := S.free_card_ge i
  rwa [card_sdiff_of_subset (subset_univ _), card_univ] at h

/-- the literal real-size selection gives the joint
word bound with exponent equal to its actual number of selected cards.
Reserves of empty and completed cells have already been opened.
-/
theorem full_selected_word_probability_le
    {rank B : ℕ} {pivot : Fin rank} (hB : 0 < B) (wordLength : ℕ)
    {a : ℝ} (ha : 1 < a) (theta mean : Fin rank → ℝ) (vbar : Fin rank → ℤ)
    (hmean : ∀ b, 0 ≤ mean b) (hμ : 0 < mean pivot)
    (hH : (16 : ℝ) ≤ S.H) (hL : 16 ≤ S.L0) (hsquare : (S.H : ℝ) ^ 2 ≤ mean pivot)
    (hbulk : (S.L0 + 4) * S.H ≤ mean pivot / 2)
    (angle : ℝ) (j : ∀ c, A c → ℤ) (cards : ∀ c, A c → MultiCard pivot)
    (hsize : ∀ c r, S.size c r = cardSize theta vbar (cards c r))
    (hcell : ∀ c u, InMultiCell (pivot := pivot) theta mean vbar angle (S.base c) S.H (j c u))
    (htypical : ∀ c r, r ∈ S.members c → IsTypicalCard theta mean S.L0 S.H (cards c r))
    (hgrid : ∀ c, (S.H : ℤ) ∣ S.base c)
    (hbase : ∀ c d, owner c = owner d → S.base c = S.base d → c = d)
    (ρ : ∀ c, A c → ℝ) (ρmax : ℝ) (hρmax : 0 ≤ ρmax)
    (hρ : ∀ c u, 0 ≤ ρ c u) (hρupper : ∀ c u, ρ c u ≤ ρmax)
    (outer γ : D → ℝ) (word : D → Fin (B ^ wordLength)) (hγ : ∀ d, γ d ≠ 0)
    (N : ℕ) (hN : ∀ i, (S.rowReserve owner i).card ≤ N)
    (width countCap : κ → ℝ) (hcountCap : ∀ c, 0 ≤ countCap c)
    (pivotBound : Fin S.ordered.length → ℝ)
    (hgap : ∀ i, pivotBound i + S.hiddenBound a ρmax N i <
      1 / |γ (owner (S.ordered.get i).1)| -
        (1 / (B : ℝ) ^ wordLength) / |γ (owner (S.ordered.get i).1)|)
    (hvalues : ∀ i u, a ^ S.sizeOf (S.ordered.get i) *
      ρ (S.ordered.get i).1 u ≤ pivotBound i)
    (hwidth : ∀ i,
      ((1 / (B : ℝ) ^ wordLength) / |γ (owner (S.ordered.get i).1)| +
          S.hiddenBound a ρmax N i) / a ^ S.sizeOf (S.ordered.get i) ≤ width (S.ordered.get i).1)
    (hcount : ∀ c u v, v - u ≤ width c →
      (((univ : Finset (A c)).filter (fun x => u ≤ ρ c x ∧ ρ c x ≤ v)).card : ℝ) ≤ countCap c)
    (probabilityBound : ℝ) (hprobabilityBound : 0 ≤ probabilityBound)
    (hthreshold : ∀ c, 0 < S.threshold c)
    (hbudget : ∀ c, Real.exp (5 * S.L0) * countCap c / S.threshold c ≤ probabilityBound)
    (htotal : 0 < ∑ σ : CellPermutations A,
      cellAssignmentProduct A (fun c u r =>
        fullCardWeight mean (siteOffset angle (vbar pivot) (j c u)) (cards c r)) σ) :
    (∑ σ ∈ univ.filter (realRowWordTarget A hB wordLength owner a S.sizeOf ρ outer γ word),
      cellAssignmentProduct A (fun c u r =>
        fullCardWeight mean (siteOffset angle (vbar pivot) (j c u)) (cards c r)) σ) /
      (∑ σ : CellPermutations A,
        cellAssignmentProduct A (fun c u r =>
          fullCardWeight mean (siteOffset angle (vbar pivot) (j c u)) (cards c r)) σ) ≤
        probabilityBound ^ S.ordered.length := by
  have hsizeFun : (fun v : TowerCard A => cardSize theta vbar (cards v.1 v.2)) = S.sizeOf := by
    funext v
    exact (hsize v.1 v.2).symm
  have hcards : ∀ i : Fin S.ordered.length, ∀ r,
      r ∉ S.opened i (S.ordered.get i).1 →
      (S.base (S.ordered.get i).1 : ℝ) - 2 * S.H ≤
          cardSize theta vbar (cards (S.ordered.get i).1 r) ∧
        cardSize theta vbar (cards (S.ordered.get i).1 r) <
          (S.base (S.ordered.get i).1 : ℝ) + S.H := by
    intro i r hr
    rw [← hsize]
    exact S.free_size_bounds i hr
  have htail : ∀ i : Fin S.ordered.length, ∀ σ,
      realTowerHiddenValue A owner a
        (fun v => cardSize theta vbar (cards v.1 v.2)) ρ (S.opened i) (S.ordered.get i) σ ≤
          S.hiddenBound a ρmax N i := by
    intro i σ
    rw [hsizeFun]
    exact S.hidden_value_le owner hgrid hbase ha hρmax ρ hρupper i σ N (hN i)
  have hbudget' : ∀ i : Fin S.ordered.length,
      Real.exp (5 * S.L0) * countCap (S.ordered.get i).1 /
        ((Fintype.card (A (S.ordered.get i).1) - (S.opened i (S.ordered.get i).1).card : ℕ) : ℝ) ≤
        probabilityBound := by
    intro i
    exact (div_le_div_of_nonneg_left
      (mul_nonneg (Real.exp_pos _).le (hcountCap _)) (hthreshold _)
      (S.free_count_ge_threshold i)).trans (hbudget _)
  have hfinite := full_card_word_tower_probability_le A hB wordLength owner
    (lt_trans (by norm_num) ha) theta mean vbar hmean hμ hH hL hsquare hbulk angle
    (fun c => (S.base c : ℝ)) j cards ρ hρ outer γ word
    (fun i : Fin S.ordered.length => (S.ordered.get i).1)
    (fun i => (S.ordered.get i).2) (fun i => S.opened i)
    S.current_not_opened
    (fun i j hij c => S.opened_monotone (Nat.le_of_lt hij) c)
    (fun i j hij => S.earlier_opened j i hij)
    hcell (fun i r hr => htypical _ r (S.free_mem i hr)) hcards
    width countCap pivotBound (S.hiddenBound a ρmax N)
    (fun i => hγ _) hgap
    (by intro i u; change a ^ cardSize theta vbar (cards _ _) * _ ≤ _
        rw [← hsize]; exact hvalues i u)
    htail
    (by intro i; change _ / a ^ cardSize theta vbar (cards _ _) ≤ _
        rw [← hsize]; exact hwidth i)
    hcount probabilityBound hprobabilityBound hbudget' htotal
  simpa only [hsizeFun] using hfinite

end RealCellSelection

#print axioms RealCellSelection.full_selected_word_probability_le

end LambertDigits.MultiValue.Model.Exponential
