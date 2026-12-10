import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ConcreteCells
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.WindowLengths

/-! Exact full-window enumeration by its actual consecutive indices. -/

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

namespace LambertDigits.Resonance.Geometry.Converse

def integerCellWindowEquivFin (angle μ : ℝ) (vbar : ℤ) (H : ℕ) (k : ℤ) :
    ↥(integerCellWindow angle μ vbar H k) ≃ Fin (cellWindowLength angle μ vbar H k) :=
  Equiv.ofBijective (cellWindowIndex angle μ vbar H k)
    ⟨cellWindowIndex_injective angle μ vbar H k, by
      intro i
      refine ⟨⟨cellWindowStart angle μ vbar H k+(i.val : ℤ), ?_⟩, ?_⟩
      · have hi := i.isLt
        unfold integerCellWindow cellWindowLength cellWindowStart at *
        apply mem_Ioc.mpr
        constructor <;> omega
      · apply Fin.ext
        simp only [cellWindowIndex]
        omega⟩

theorem cellWindowStart_mem {angle μ : ℝ} {vbar k : ℤ} {H : ℕ}
    (hK : 0 < cellWindowLength angle μ vbar H k) :
    cellWindowStart angle μ vbar H k ∈ integerCellWindow angle μ vbar H k := by
  unfold cellWindowLength cellWindowStart integerCellWindow at *
  apply mem_Ioc.mpr
  constructor <;> omega

namespace ExponentialData
variable {a : ℕ} {d : MStarData a} (C : ExponentialData d)

def actualWindowIntegerEquiv (Y : ℕ) (angle : ℝ) (vbar k : ℤ)
    (hangle : 0 < angle) (hv₀ : 0 ≤ vbar) (hvμ : (vbar : ℝ) < C.mean Y)
    (hH : 0 < poissonCellHeight (C.mean Y)) (hLJ : C.L Y ≤ C.J Y)
    (hk : k ∈ C.actualCellNumbers Y angle) :
    ↥(C.actualCellWindow Y angle vbar k) ≃
      ↥(integerCellWindow angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) k) where
  toFun j := ⟨(j.val.val : ℤ), (mem_integerCellWindow_iff hangle _ _ _ _ _).mpr
    ((C.mem_actualCellWindow Y angle vbar k j.val).mp j.property)⟩
  invFun j := by
    have hcell := (mem_integerCellWindow_iff hangle _ _ _ _ _).mp j.property
    have hb := cellWindow_index_bounds hangle (C.mean_nonneg Y) hv₀ hvμ hH hk hcell
    have ht : (j.val.toNat : ℤ)=j.val := Int.toNat_of_nonneg (by omega)
    refine ⟨⟨j.val.toNat, mem_Ioc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
    apply (C.mem_actualCellWindow Y angle vbar k _).mpr
    simpa only [ht] using hcell
  left_inv j := by
    apply Subtype.ext
    apply Subtype.ext
    simp
  right_inv j := by
    apply Subtype.ext
    have hcell := (mem_integerCellWindow_iff hangle _ _ _ _ _).mp j.property
    have hb := cellWindow_index_bounds hangle (C.mean_nonneg Y) hv₀ hvμ hH hk hcell
    exact Int.toNat_of_nonneg (by omega)

def actualWindowEquivFin (Y : ℕ) (angle : ℝ) (vbar k : ℤ)
    (hangle : 0 < angle) (hv₀ : 0 ≤ vbar) (hvμ : (vbar : ℝ) < C.mean Y)
    (hH : 0 < poissonCellHeight (C.mean Y)) (hLJ : C.L Y ≤ C.J Y)
    (hk : k ∈ C.actualCellNumbers Y angle) :
    ↥(C.actualCellWindow Y angle vbar k) ≃
      Fin (cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) k) :=
  (C.actualWindowIntegerEquiv Y angle vbar k hangle hv₀ hvμ hH hLJ hk).trans
    (integerCellWindowEquivFin angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) k)

theorem actualWindowEquivFin_spec (Y : ℕ) (angle : ℝ) (vbar k : ℤ)
    (hangle : 0 < angle) (hv₀ : 0 ≤ vbar) (hvμ : (vbar : ℝ) < C.mean Y)
    (hH : 0 < poissonCellHeight (C.mean Y)) (hLJ : C.L Y ≤ C.J Y)
    (hk : k ∈ C.actualCellNumbers Y angle) (j : ↥(C.actualCellWindow Y angle vbar k)) :
    j.val.val = (cellWindowStart angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) k).toNat+
      (C.actualWindowEquivFin Y angle vbar k hangle hv₀ hvμ hH hLJ hk j).val := by
  let E := C.actualWindowEquivFin Y angle vbar k hangle hv₀ hvμ hH hLJ hk
  have hK : 0 < cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) k := by
    have hi := (E j).isLt
    omega
  have hstart := cellWindow_index_bounds hangle (C.mean_nonneg Y) hv₀ hvμ hH hk
    ((mem_integerCellWindow_iff hangle _ _ _ _ _).mp (cellWindowStart_mem hK))
  have hh := cellWindowIndex_spec angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) k
    ((C.actualWindowIntegerEquiv Y angle vbar k hangle hv₀ hvμ hH hLJ hk) j)
  change (j.val.val : ℤ) = cellWindowStart angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) k+
    ((E j).val : ℤ) at hh
  change j.val.val = _+(E j).val
  omega

theorem actualCellWindow_card (Y : ℕ) (angle : ℝ) (vbar k : ℤ)
    (hangle : 0 < angle) (hv₀ : 0 ≤ vbar) (hvμ : (vbar : ℝ) < C.mean Y)
    (hH : 0 < poissonCellHeight (C.mean Y)) (hLJ : C.L Y ≤ C.J Y)
    (hk : k ∈ C.actualCellNumbers Y angle) :
    (C.actualCellWindow Y angle vbar k).card =
      cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) k := by
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_congr
    (C.actualWindowEquivFin Y angle vbar k hangle hv₀ hvμ hH hLJ hk)

theorem actualCellBase_card_eq_range_sum (Y s : ℕ) (angle : ℝ) (vbar k : ℤ)
    (hangle : 0 < angle) (hv₀ : 0 ≤ vbar) (hvμ : (vbar : ℝ) < C.mean Y)
    (hH : 0 < poissonCellHeight (C.mean Y)) (hLJ : C.L Y ≤ C.J Y)
    (hk : k ∈ C.actualCellNumbers Y angle) (r : C.Dilation Y) :
    ((C.actualCellBase Y s angle vbar r k).card : ℝ) =
      ∑ i ∈ range (cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) k),
        if RoughAt (C.D Y) (ceilIndex (r : ℕ) s+
          (cellWindowStart angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) k).toNat+i)
        then (1 : ℝ) else 0 := by
  let E := C.actualWindowEquivFin Y angle vbar k hangle hv₀ hvμ hH hLJ hk
  have he : ((C.actualCellBase Y s angle vbar r k).card : ℝ) =
      ∑ j : ↥(C.actualCellWindow Y angle vbar k),
        if RoughAt (C.D Y) (ceilIndex (r : ℕ) s+j.val.val) then (1 : ℝ) else 0 := by
    rw [show (∑ j : ↥(C.actualCellWindow Y angle vbar k),
      if RoughAt (C.D Y) (ceilIndex (r : ℕ) s+j.val.val) then (1 : ℝ) else 0) =
        ∑ j ∈ C.actualCellWindow Y angle vbar k,
          if RoughAt (C.D Y) (ceilIndex (r : ℕ) s+j.val) then (1 : ℝ) else 0 from
      sum_coe_sort (C.actualCellWindow Y angle vbar k)
        (fun j => if RoughAt (C.D Y) (ceilIndex (r : ℕ) s+j.val) then (1 : ℝ) else 0)]
    simp only [actualCellBase, sum_boole]
  rw [he, ← Equiv.sum_comp E.symm]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  have hj := C.actualWindowEquivFin_spec Y angle vbar k hangle hv₀ hvμ hH hLJ hk (E.symm i)
  change (E.symm i).val.val = _+(E (E.symm i)).val at hj
  rw [E.apply_symm_apply] at hj
  simp only [hj, Nat.add_assoc]

#print axioms actualWindowEquivFin
#print axioms actualWindowEquivFin_spec
#print axioms actualCellWindow_card
#print axioms actualCellBase_card_eq_range_sum

end ExponentialData
end LambertDigits.Resonance.Geometry.Converse
