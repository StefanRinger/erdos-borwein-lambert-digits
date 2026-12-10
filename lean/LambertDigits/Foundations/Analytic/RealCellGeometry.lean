import LambertDigits.Resonance.Geometry.Converse.CellWindow
import LambertDigits.Resonance.Geometry.Converse.CoverageFinite
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RoughSupply

/-! Literal integer cell windows at real Poisson means.  The consecutive
index is only a finite enumeration of the original physical positions;
there is no rounding of a real source size or its parameters. -/
namespace LambertDigits.Foundations.Analytic
noncomputable section
open Finset Real LambertDigits.Averages LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.Geometry.Converse
open scoped Classical

/-- Paper: lem:coverage (Lemma F.18), the actual integer position of a cell read.
-/
def realCellPosition (angle μ : ℝ) (vbar : ℤ) (H : ℕ) (c : ℤ)
    (i : Fin (cellWindowLength angle μ vbar H c)) : ℤ :=
  cellWindowStart angle μ vbar H c + (i.val : ℤ)

/-- Paper: lem:coverage (Lemma F.18), the exact full integer cell window.
-/
theorem realCellPositionMem (angle μ : ℝ) (vbar : ℤ) (H : ℕ) (c : ℤ)
    (i : Fin (cellWindowLength angle μ vbar H c)) :
    realCellPosition angle μ vbar H c i ∈ integerCellWindow angle μ vbar H c := by
  have hi := i.isLt
  unfold realCellPosition integerCellWindow cellWindowStart cellWindowLength at *
  apply mem_Ioc.mpr
  constructor <;> omega

/-- Paper: lem:coverage (Lemma F.18), enumeration never duplicates a physical read.
-/
theorem realCellPositionInjective (angle μ : ℝ) (vbar : ℤ) (H : ℕ) (c : ℤ) :
    Function.Injective (realCellPosition angle μ vbar H c) := by
  intro i j hij
  apply Fin.ext
  unfold realCellPosition at hij
  omega

/-- Paper: lem:coverage (Lemma F.18), the enumeration covers every actual integer window read.
-/
def realCellIntegerEquiv (angle μ : ℝ) (vbar : ℤ) (H : ℕ) (c : ℤ) :
    Fin (cellWindowLength angle μ vbar H c) ≃ ↥(integerCellWindow angle μ vbar H c) where
  toFun i := ⟨realCellPosition angle μ vbar H c i, realCellPositionMem angle μ vbar H c i⟩
  invFun j := cellWindowIndex angle μ vbar H c j
  left_inv i := by
    apply Fin.ext
    simp only [cellWindowIndex, realCellPosition]
    omega
  right_inv j := by
    apply Subtype.ext
    exact (cellWindowIndex_spec angle μ vbar H c j).symm

/-- Paper: lem:coverage (Lemma F.18), each enumerated read is in the printed cell.
-/
theorem realCellPositionInCell {angle : ℝ} (hangle : 0 < angle)
    (μ : ℝ) (vbar : ℤ) (H : ℕ) (c : ℤ)
    (i : Fin (cellWindowLength angle μ vbar H c)) :
    InPaperCell angle μ (gridCellLower H c) H vbar
      (realCellPosition angle μ vbar H c i) :=
  (mem_integerCellWindow_iff hangle μ vbar H c _).mp
    (realCellPositionMem angle μ vbar H c i)

/-- Paper: lem:coverage (Lemma F.18), the full cell uses exactly positive reads at most L.
-/
theorem realCellPositionBounds {angle μ : ℝ} {vbar c : ℤ} {L H : ℕ}
    (hangle : 0 < angle) (hμ : 0 ≤ μ) (hv0 : 0 ≤ vbar) (hvμ : (vbar : ℝ) < μ)
    (hH : 0 < H) (hc : c ∈ paperCellNumbers angle μ L H)
    (i : Fin (cellWindowLength angle μ vbar H c)) :
    1 ≤ realCellPosition angle μ vbar H c i ∧
      realCellPosition angle μ vbar H c i ≤ (L : ℤ) :=
  cellWindow_index_bounds hangle hμ hv0 hvμ hH hc
    (realCellPositionInCell hangle μ vbar H c i)

/-- Paper: lem:coverage (Lemma F.18), natural encoding preserves the exact positive physical read.
-/
theorem realCellPositionToNat {angle μ : ℝ} {vbar c : ℤ} {L H : ℕ}
    (hangle : 0 < angle) (hμ : 0 ≤ μ) (hv0 : 0 ≤ vbar) (hvμ : (vbar : ℝ) < μ)
    (hH : 0 < H) (hc : c ∈ paperCellNumbers angle μ L H)
    (i : Fin (cellWindowLength angle μ vbar H c)) :
    (realCellPosition angle μ vbar H c i).toNat =
      (cellWindowStart angle μ vbar H c).toNat + i.val := by
  have hK : 0 < cellWindowLength angle μ vbar H c := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hstart := (realCellPositionBounds hangle hμ hv0 hvμ hH hc ⟨0,hK⟩).1
  simp only [realCellPosition, Nat.cast_zero, add_zero] at hstart
  unfold realCellPosition
  omega

/-- Paper: lem:coverage (Lemma F.18), actual roughness of the ceiling-shifted physical reads.
-/
def realCellBase (D r s : ℕ) (angle μ : ℝ) (vbar : ℤ) (H : ℕ) (c : ℤ) :
    Finset (Fin (cellWindowLength angle μ vbar H c)) :=
  univ.filter (fun i => RoughAt D (ceilIndex r s + (realCellPosition angle μ vbar H c i).toNat))

/-- Paper: lem:coverage (Lemma F.18), the actual basis count equals the original arithmetic count.
-/
theorem realCellBaseCard (D r s : ℕ) {angle μ : ℝ} {vbar c : ℤ} {L H : ℕ}
    (hangle : 0 < angle) (hμ : 0 ≤ μ) (hv0 : 0 ≤ vbar) (hvμ : (vbar : ℝ) < μ)
    (hH : 0 < H) (hc : c ∈ paperCellNumbers angle μ L H) :
    ((realCellBase D r s angle μ vbar H c).card : ℝ) =
      (actualRoughCount D r (cellWindowStart angle μ vbar H c).toNat
        (cellWindowLength angle μ vbar H c) s : ℝ) := by
  rw [actualRoughCount_cast]
  simp only [realCellBase, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp_rw [realCellPositionToNat hangle hμ hv0 hvμ hH hc]
  exact Fin.sum_univ_eq_sum_range
    (fun j : ℕ => if RoughAt D (ceilIndex r s + ((cellWindowStart angle μ vbar H c).toNat + j))
      then (1 : ℝ) else 0) (cellWindowLength angle μ vbar H c)

/-- Paper: lem:coverage (Lemma F.18), exact uniform residue mean for the real-parameter cell.
-/
theorem realCellBaseMean {D r Q : ℕ} {angle μ : ℝ} {vbar c : ℤ} {L H : ℕ}
    (hangle : 0 < angle) (hμ : 0 ≤ μ) (hv0 : 0 ≤ vbar) (hvμ : (vbar : ℝ) < μ)
    (hH : 0 < H) (hc : c ∈ paperCellNumbers angle μ L H)
    (hr : 0 < r) (hQ : 0 < Q) (hdiv : r * roughPeriod D ∣ Q) :
    uniformMean (fun s : Fin Q => ((realCellBase D r s.val angle μ vbar H c).card : ℝ)) =
      (cellWindowLength angle μ vbar H c : ℝ) * roughDensity D := by
  simp_rw [realCellBaseCard D r _ hangle hμ hv0 hvμ hH hc]
  exact actual_rough_count_mean hr hQ hdiv _ _

/-- Paper: lem:coverage (Lemma F.18), actual second centered residue moment.
-/
theorem realCellBaseVariance {D r Q : ℕ} {angle μ : ℝ} {vbar c : ℤ} {L H : ℕ}
    (hangle : 0 < angle) (hμ : 0 ≤ μ) (hv0 : 0 ≤ vbar) (hvμ : (vbar : ℝ) < μ)
    (hH : 0 < H) (hc : c ∈ paperCellNumbers angle μ L H)
    (hr : 0 < r) (hQ : 0 < Q) (hdiv : r * roughPeriod D ∣ Q) :
    uniformMean (fun s : Fin Q =>
      (((realCellBase D r s.val angle μ vbar H c).card : ℝ) -
        (cellWindowLength angle μ vbar H c : ℝ) * roughDensity D)^2) ≤
      (cellWindowLength angle μ vbar H c : ℝ) * roughDensity D := by
  simp_rw [realCellBaseCard D r _ hangle hμ hv0 hvμ hH hc]
  exact actual_rough_count_variance hr hQ hdiv _ _

/-- Paper: lem:coverage (Lemma F.18), the true exceptional residue mass.
-/
theorem realCellBaseShortage {D r Q : ℕ} {angle μ : ℝ} {vbar c : ℤ} {L H : ℕ}
    (hangle : 0 < angle) (hμ : 0 ≤ μ) (hv0 : 0 ≤ vbar) (hvμ : (vbar : ℝ) < μ)
    (hH : 0 < H) (hc : c ∈ paperCellNumbers angle μ L H)
    (hr : 0 < r) (hQ : 0 < Q) (hdiv : r * roughPeriod D ∣ Q)
    (hK : 0 < cellWindowLength angle μ vbar H c) :
    uniformMean (fun s : Fin Q =>
      if ((realCellBase D r s.val angle μ vbar H c).card : ℝ) <
        (3/5 : ℝ) * (cellWindowLength angle μ vbar H c : ℝ) * roughDensity D
      then (1 : ℝ) else 0) ≤
      7 / ((cellWindowLength angle μ vbar H c : ℝ) * roughDensity D) := by
  simp_rw [realCellBaseCard D r _ hangle hμ hv0 hvμ hH hc]
  exact actual_rough_count_three_fifths_probability hr hQ hdiv _ hK

/-- Paper: lem:coverage (Lemma F.18), injective reindexing preserves the actual retained pivot count.
-/
theorem paperCellPivotCountImage {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (f : ι → κ) (hf : Function.Injective f)
    (M : Finset ι) (q : κ → ℤ) (b : ℤ) (H k L0 : ℕ) (τ : ℝ) :
    paperCellPivotCount (M.image f) q b H k L0 τ =
      paperCellPivotCount M (fun i => q (f i)) b H k L0 τ := by
  have hres : (reserveSites (M.image f) q (paperReserve b H)).card =
      (reserveSites M (fun i => q (f i)) (paperReserve b H)).card := by
    symm
    apply card_bij (fun i _ => f i)
    · intro i hi
      exact mem_filter.mpr ⟨mem_image.mpr ⟨i,(mem_filter.mp hi).1,rfl⟩,(mem_filter.mp hi).2⟩
    · intro i hi j hj hij
      exact hf hij
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_filter.mp hj).1
      exact ⟨i,mem_filter.mpr ⟨hi,(mem_filter.mp hj).2⟩,rfl⟩
  have hocc : occupiedBottoms (M.image f) q (range (H / (k + L0))) (paperBottom b k L0) =
      occupiedBottoms M (fun i => q (f i)) (range (H / (k + L0))) (paperBottom b k L0) := by
    ext i
    simp only [occupiedBottoms, mem_filter]
    constructor
    · rintro ⟨hi,j,hj,hq⟩
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
      exact ⟨hi,u,hu,hq⟩
    · rintro ⟨hi,u,hu,hq⟩
      exact ⟨hi,f u,mem_image.mpr ⟨u,hu,rfl⟩,hq⟩
  unfold paperCellPivotCount activePivotCount
  rw [hres,hocc]

end
end LambertDigits.Foundations.Analytic
