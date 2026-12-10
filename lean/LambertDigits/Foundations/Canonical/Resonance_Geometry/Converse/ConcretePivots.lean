import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ConcreteMantissas
import LambertDigits.Resonance.Geometry.Converse.ChartsSelection

/-!
# Actual pivot counts and their invariance on raw fibers

Each count is the sum of the actual occupied floors in active cells.
The heights come from the same full count source. Equality of the cell-height
multisets suffices; auxiliary labels do not affect the count.
-/

namespace LambertDigits.Resonance.Geometry.Converse

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

section Counts
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem paperCellPivotCount_le_card (M : Finset ι) (q : ι → ℤ)
    (b : ℤ) (H k L0 : ℕ) (τ : ℝ) :
    paperCellPivotCount M q b H k L0 τ ≤ M.card := by
  rw [← selectedCards_card M q (fun _ => 0) b H k L0 τ]
  apply card_le_card
  intro c hc
  obtain ⟨i, hi, hm⟩ := selectedCards_spec M q (fun _ => 0) b H k L0 τ hc
  exact (mem_filter.mp hm.1).1

theorem paperCellPivotCount_univ_eq_of_multiset (q q' : ι → ℤ)
    (he : valueMultiset q = valueMultiset q') (b : ℤ) (H k L0 : ℕ) (τ : ℝ) :
    paperCellPivotCount univ q b H k L0 τ = paperCellPivotCount univ q' b H k L0 τ := by
  have ho := (mem_orbitAssignments_iff_multiset q' q).mpr he
  obtain ⟨σ, hσ, rfl⟩ := mem_image.mp ho
  have hreserve : (reserveSites univ (permutedValue q' σ) (paperReserve b H)).card =
      (reserveSites univ q' (paperReserve b H)).card := by
    apply card_bij (fun u _ => σ.symm u)
    · intro u hu
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
    · intro u hu v hv heq
      exact σ.symm.injective heq
    · intro u hu
      refine ⟨σ u, ?_, σ.symm_apply_apply u⟩
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      change q' (σ.symm (σ u)) ∈ paperReserve b H
      rw [Equiv.symm_apply_apply]
      exact (mem_filter.mp hu).2
  have hoccupied : occupiedBottoms univ (permutedValue q' σ)
        (range (H / (k + L0))) (paperBottom b k L0) =
      occupiedBottoms univ q' (range (H / (k + L0))) (paperBottom b k L0) := by
    ext i
    simp only [occupiedBottoms, mem_filter, mem_univ, true_and]
    apply and_congr_right
    intro hi
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨σ.symm u, hu⟩
    · rintro ⟨u, hu⟩
      exact ⟨σ u, by simpa only [permutedValue, Equiv.symm_apply_apply] using hu⟩
  unfold paperCellPivotCount activePivotCount
  rw [hreserve, hoccupied]

end Counts

namespace ExponentialData
variable {a : ℕ} {d : MStarData a} (C : ExponentialData d)

def actualCellHeight (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (vbar : ℤ)
    (L0 : ℕ) (x : C.Source Y) (c : C.ActualCell Y angle)
    (u : C.ActualCellSites Y s w angle vbar L0 c) : ℤ :=
  (x (C.site Y s c.1 u.val) : ℤ) - siteOffset angle vbar (u.val : ℕ)

def actualCellPivotCount (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (vbar : ℤ)
    (L0 k : ℕ) (τ : ℝ) (x : C.Source Y) (c : C.ActualCell Y angle) : ℕ :=
  paperCellPivotCount (univ : Finset (C.ActualCellSites Y s w angle vbar L0 c))
    (C.actualCellHeight Y s w angle vbar L0 x c)
    ((poissonCellHeight (C.mean Y) : ℤ) * c.2) (poissonCellHeight (C.mean Y)) k L0 τ

def actualRowPivotCount (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (vbar : ℤ)
    (L0 k : ℕ) (τ : ℝ) (x : C.Source Y) (r : C.Dilation Y) : ℕ :=
  ∑ c : ↥(C.actualCellNumbers Y angle),
    C.actualCellPivotCount Y s w angle vbar L0 k τ x (r, c)

theorem actualRowPivotCount_le (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (vbar : ℤ)
    (L0 k : ℕ) (τ : ℝ) (x : C.Source Y) (r : C.Dilation Y) :
    C.actualRowPivotCount Y s w angle vbar L0 k τ x r ≤ C.J Y := by
  by_cases hH : 0 < poissonCellHeight (C.mean Y)
  · have hdisj : (C.actualCellNumbers Y angle : Set ℤ).PairwiseDisjoint
        (C.actualCellMembers Y s w angle vbar L0 r) := by
      intro c hc c' hc' hne
      exact (C.actualCellWindow_disjoint Y angle vbar hH hne).mono
        (filter_subset _ _) (filter_subset _ _)
    calc
      _ ≤ ∑ c : ↥(C.actualCellNumbers Y angle),
          (C.actualCellMembers Y s w angle vbar L0 r c).card := by
        apply sum_le_sum
        intro c hc
        exact (paperCellPivotCount_le_card _ _ _ _ _ _ _).trans_eq (by simp)
      _ = ∑ c ∈ C.actualCellNumbers Y angle,
          (C.actualCellMembers Y s w angle vbar L0 r c).card := by
        exact sum_coe_sort (C.actualCellNumbers Y angle)
          (fun c => (C.actualCellMembers Y s w angle vbar L0 r c).card)
      _ = ((C.actualCellNumbers Y angle).biUnion
          (C.actualCellMembers Y s w angle vbar L0 r)).card := (card_biUnion hdisj).symm
      _ ≤ Fintype.card ↥(Ioc 0 (C.J Y)) := card_le_univ _
      _ = C.J Y := by simp
  · have hzero : poissonCellHeight (C.mean Y) = 0 := by omega
    have hemp : C.actualCellNumbers Y angle = ∅ := by
      simp [actualCellNumbers, paperCellNumbers, hzero]
    haveI : IsEmpty ↥(C.actualCellNumbers Y angle) := ⟨fun c => by
      have hm : c.val ∈ (∅ : Finset ℤ) :=
        (congrArg (fun S : Finset ℤ => c.val ∈ S) hemp).mp c.property
      simpa using hm⟩
    simp [actualRowPivotCount]

def actualPivotCounts (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (vbar : ℤ)
    (L0 k : ℕ) (τ : ℝ) (x : C.Source Y) : C.PivotRecord Y :=
  fun r => ⟨C.actualRowPivotCount Y s w angle vbar L0 k τ x r,
    Nat.lt_succ_of_le (C.actualRowPivotCount_le Y s w angle vbar L0 k τ x r)⟩

def actualRawProtocol (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (vbar : ℤ) (L0 : ℕ) :=
  rawCellProtocol (C.ActualCellSites Y s w angle vbar L0)
    (C.actualCellLocation Y s w angle vbar L0)
    (fun c u => siteOffset angle vbar (u.val : ℕ))

theorem actualRawProtocol_height_multisets (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ)
    (vbar : ℤ) (L0 : ℕ) (x : C.Source Y) :
    (C.actualRawProtocol Y s w angle vbar L0 x).1 =
      fun c => valueMultiset (C.actualCellHeight Y s w angle vbar L0 x c) := rfl

theorem actualPivotCounts_eq_of_rawProtocol (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ)
    (vbar : ℤ) (L0 k : ℕ) (τ : ℝ) {x y : C.Source Y}
    (he : C.actualRawProtocol Y s w angle vbar L0 x =
      C.actualRawProtocol Y s w angle vbar L0 y) :
    C.actualPivotCounts Y s w angle vbar L0 k τ x =
      C.actualPivotCounts Y s w angle vbar L0 k τ y := by
  have hm := congrArg Prod.fst he
  rw [C.actualRawProtocol_height_multisets, C.actualRawProtocol_height_multisets] at hm
  funext r
  apply Fin.ext
  change C.actualRowPivotCount Y s w angle vbar L0 k τ x r =
    C.actualRowPivotCount Y s w angle vbar L0 k τ y r
  apply sum_congr rfl
  intro c hc
  exact paperCellPivotCount_univ_eq_of_multiset _ _ (congrFun hm (r, c)) _ _ _ _ _

#print axioms actualRowPivotCount_le
#print axioms actualRawProtocol_height_multisets
#print axioms actualPivotCounts_eq_of_rawProtocol

end ExponentialData
end
end LambertDigits.Resonance.Geometry.Converse
