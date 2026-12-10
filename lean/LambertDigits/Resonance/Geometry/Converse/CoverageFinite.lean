import LambertDigits.Resonance.Geometry.Converse.PoissonMasses
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.PoissonProduct

/-!
# Pointwise coverage for the actual bottom/reserve selection

These counts use the same base sites, retained members and unchanged
heights. The removed sites may depend arbitrarily on the complete sample.
-/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.Resonance.Geometry.Converse

variable {ι β : Type*} [DecidableEq ι] [DecidableEq β]

def occupiedBottoms (S : Finset ι) (q : ι → ℤ) (I : Finset β)
    (bottom : β → Finset ℤ) : Finset β :=
  I.filter (fun i => ∃ j ∈ S, q j ∈ bottom i)

def emptyBottoms (S : Finset ι) (q : ι → ℤ) (I : Finset β)
    (bottom : β → Finset ℤ) : Finset β :=
  I.filter (fun i => ¬∃ j ∈ S, q j ∈ bottom i)

def reserveSites (S : Finset ι) (q : ι → ℤ) (reserve : Finset ℤ) : Finset ι :=
  S.filter (fun j => q j ∈ reserve)

def activePivotCount (S : Finset ι) (q : ι → ℤ) (I : Finset β)
    (bottom : β → Finset ℤ) (reserve : Finset ℤ) (τ : ℝ) : ℕ :=
  if τ ≤ ((reserveSites S q reserve).card : ℝ) then
    (occupiedBottoms S q I bottom).card else 0

theorem occupied_add_empty (S : Finset ι) (q : ι → ℤ) (I : Finset β)
    (bottom : β → Finset ℤ) :
    (occupiedBottoms S q I bottom).card + (emptyBottoms S q I bottom).card = I.card :=
  card_filter_add_card_filter_not _

/-- One removed site can empty at most one of the disjoint bottoms. -/
theorem occupied_loss_le_removed (S M : Finset ι) (q : ι → ℤ) (I : Finset β)
    (bottom : β → Finset ℤ)
    (hdisjoint : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (bottom i) (bottom j)) :
    (occupiedBottoms S q I bottom).card ≤
      (occupiedBottoms M q I bottom).card + (S \ M).card := by
  let lost := occupiedBottoms S q I bottom \ occupiedBottoms M q I bottom
  have hw : ∀ i ∈ lost, ∃ j ∈ S \ M, q j ∈ bottom i := by
    intro i hi
    obtain ⟨hiS, hiM⟩ := mem_sdiff.mp hi
    obtain ⟨hiI, j, hjS, hji⟩ := mem_filter.mp hiS
    have hjM : j ∉ M := by
      intro hj
      exact hiM (mem_filter.mpr ⟨hiI, j, hj, hji⟩)
    exact ⟨j, mem_sdiff.mpr ⟨hjS, hjM⟩, hji⟩
  let f : ↥lost → ↥(S \ M) := fun i =>
    ⟨Classical.choose (hw i i.2), (Classical.choose_spec (hw i i.2)).1⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have hiI := (mem_filter.mp (mem_sdiff.mp i.2).1).1
    have hjI := (mem_filter.mp (mem_sdiff.mp j.2).1).1
    have hdi := hdisjoint i hiI j hjI hne
    have hiq : q (f i : ι) ∈ bottom i := (Classical.choose_spec (hw i i.2)).2
    have hjq : q (f j : ι) ∈ bottom j := (Classical.choose_spec (hw j j.2)).2
    rw [hij] at hiq
    exact (disjoint_left.mp hdi) hiq hjq
  have hcard : lost.card ≤ (S \ M).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  have hc := card_le_card_sdiff_add_card
    (s := occupiedBottoms S q I bottom) (t := occupiedBottoms M q I bottom)
  change (occupiedBottoms S q I bottom).card ≤ lost.card + _ at hc
  omega

theorem reserve_loss_le_removed (S M : Finset ι) (q : ι → ℤ) (reserve : Finset ℤ) :
    (reserveSites S q reserve).card ≤ (reserveSites M q reserve).card + (S \ M).card := by
  have hsub : reserveSites S q reserve ⊆ reserveSites M q reserve ∪ (S \ M) := by
    intro j hj
    obtain ⟨hjS, hjR⟩ := mem_filter.mp hj
    by_cases hjM : j ∈ M
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hjM, hjR⟩))
    · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hjS, hjM⟩))
  exact (card_le_card hsub).trans (card_union_le _ _)

/-- The exact pointwise loss bound used before taking any expectation.
The sole denominator is the actual reserve threshold tau. -/
theorem bottom_reserve_coverage_pointwise
    (S M : Finset ι) (q : ι → ℤ) (I : Finset β)
    (bottom : β → Finset ℤ) (reserve : Finset ℤ) {τ : ℝ} (hτ : 0 < τ)
    (hdisjoint : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (bottom i) (bottom j)) :
    (I.card : ℝ) ≤ (activePivotCount M q I bottom reserve τ : ℝ) +
      (emptyBottoms S q I bottom).card +
      (I.card : ℝ) * (if ((reserveSites S q reserve).card : ℝ) < 2 * τ then 1 else 0) +
      (1 + (I.card : ℝ) / τ) * ((S \ M).card : ℝ) := by
  have hI : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
  have hF : (0 : ℝ) ≤ (S \ M).card := Nat.cast_nonneg _
  have hP : (0 : ℝ) ≤ activePivotCount M q I bottom reserve τ := Nat.cast_nonneg _
  have hE : (0 : ℝ) ≤ (emptyBottoms S q I bottom).card := Nat.cast_nonneg _
  have hcoef : 0 ≤ 1 + (I.card : ℝ) / τ := by positivity
  by_cases hraw : ((reserveSites S q reserve).card : ℝ) < 2 * τ
  · rw [if_pos hraw]
    nlinarith [mul_nonneg hcoef hF]
  · rw [if_neg hraw, mul_zero, add_zero]
    by_cases hmask : τ < ((S \ M).card : ℝ)
    · have hfactor : (1 : ℝ) ≤ ((S \ M).card : ℝ) / τ :=
        (le_div_iff₀ hτ).mpr (by linarith)
      have hh := mul_le_mul_of_nonneg_left hfactor hI
      have heq : (I.card : ℝ) * (((S \ M).card : ℝ) / τ) =
          ((I.card : ℝ) / τ) * ((S \ M).card : ℝ) := by ring
      rw [heq] at hh
      nlinarith
    · have hr := reserve_loss_le_removed S M q reserve
      have hrR : ((reserveSites S q reserve).card : ℝ) ≤
          (reserveSites M q reserve).card + ((S \ M).card : ℝ) := by exact_mod_cast hr
      have hactive : τ ≤ ((reserveSites M q reserve).card : ℝ) := by linarith
      rw [activePivotCount, if_pos hactive]
      have hc := occupied_loss_le_removed S M q I bottom hdisjoint
      have hcR : ((occupiedBottoms S q I bottom).card : ℝ) ≤
          (occupiedBottoms M q I bottom).card + ((S \ M).card : ℝ) := by exact_mod_cast hc
      have heR : ((occupiedBottoms S q I bottom).card : ℝ) +
          (emptyBottoms S q I bottom).card = I.card := by exact_mod_cast occupied_add_empty S q I bottom
      nlinarith [mul_nonneg (div_nonneg hI hτ.le) hF]

def paperBottom (b : ℤ) (k L₀ i : ℕ) : Finset ℤ :=
  Ico (b + (i : ℤ) * (k + L₀ : ℕ)) (b + (i : ℤ) * (k + L₀ : ℕ) + L₀)

def paperReserve (b : ℤ) (H : ℕ) : Finset ℤ := Ico (b - 2 * (H : ℤ)) (b - H)

theorem paperBottom_disjoint (b : ℤ) (k L₀ i j : ℕ) (hij : i ≠ j) :
    Disjoint (paperBottom b k L₀ i) (paperBottom b k L₀ j) := by
  apply disjoint_left.mpr
  intro z hzi hzj
  obtain ⟨hi₀, hi₁⟩ := mem_Ico.mp hzi
  obtain ⟨hj₀, hj₁⟩ := mem_Ico.mp hzj
  have hstep : (L₀ : ℤ) ≤ (k + L₀ : ℕ) := by omega
  have hs₀ : (0 : ℤ) ≤ (k + L₀ : ℕ) := by positivity
  rcases lt_or_gt_of_ne hij with hij | hji
  · have hgap : (i : ℤ) + 1 ≤ j := by exact_mod_cast hij
    have hm := mul_le_mul_of_nonneg_right hgap hs₀
    nlinarith
  · have hgap : (j : ℤ) + 1 ≤ i := by exact_mod_cast hji
    have hm := mul_le_mul_of_nonneg_right hgap hs₀
    nlinarith

def paperCellPivotCount (S : Finset ι) (q : ι → ℤ) (b : ℤ) (H k L₀ : ℕ) (τ : ℝ) : ℕ :=
  activePivotCount S q (range (H / (k + L₀))) (paperBottom b k L₀) (paperReserve b H) τ

theorem paper_cell_coverage_pointwise (S M : Finset ι) (q : ι → ℤ)
    (b : ℤ) (H k L₀ : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ((H / (k + L₀) : ℕ) : ℝ) ≤ (paperCellPivotCount M q b H k L₀ τ : ℝ) +
      (emptyBottoms S q (range (H / (k + L₀))) (paperBottom b k L₀)).card +
      ((H / (k + L₀) : ℕ) : ℝ) *
        (if ((reserveSites S q (paperReserve b H)).card : ℝ) < 2 * τ then 1 else 0) +
      (1 + ((H / (k + L₀) : ℕ) : ℝ) / τ) * ((S \ M).card : ℝ) := by
  simpa only [card_range, paperCellPivotCount] using
    bottom_reserve_coverage_pointwise S M q (range (H / (k + L₀)))
      (paperBottom b k L₀) (paperReserve b H) hτ
      (fun i _ j _ hij => paperBottom_disjoint b k L₀ i j hij)

#print axioms occupied_loss_le_removed
#print axioms paper_cell_coverage_pointwise

end LambertDigits.Resonance.Geometry.Converse
