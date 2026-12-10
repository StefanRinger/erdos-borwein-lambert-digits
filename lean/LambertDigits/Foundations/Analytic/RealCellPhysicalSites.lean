import LambertDigits.Foundations.Analytic.RealCellRows
import LambertDigits.Normality.Divergence.Pisot.SignedField

/-! Physical sites of the unchanged positive cell reads. The read field
is the literal finite interval Icc 0 (D*(J+1)); all signed offsets and
mask tests are the existing ones from the arithmetic source. -/
namespace LambertDigits.Foundations.Analytic
noncomputable section
open Finset LambertDigits.Foundations.Entropy LambertDigits.Pisot.Transfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical

/-- Paper: lem:coverage (Lemma F.18), the actual finite physical read window.
-/
def realCellReadWindow (D J : ℕ) : Finset ℤ :=
  Icc 0 ((D * (J + 1) : ℕ) : ℤ)

/-- Paper: lem:coverage (Lemma F.18), every actual cell offset lies in the physical read window.
-/
theorem realCellPhysicalOffsetBounds {angle μ : ℝ} {vbar c : ℤ} {D r s L J H : ℕ}
    (hangle : 0 < angle) (hμ : 0 ≤ μ) (hv0 : 0 ≤ vbar) (hvμ : (vbar : ℝ) < μ)
    (hH : 0 < H) (hc : c ∈ paperCellNumbers angle μ L H)
    (hLJ : L ≤ J) (hr : r ∈ Ioc (D / 2) D)
    (i : Fin (cellWindowLength angle μ vbar H c)) :
    0 ≤ activeRowsOffset r s (realCellPosition angle μ vbar H c i) ∧
      activeRowsOffset r s (realCellPosition angle μ vbar H c i) ≤ (D * (J + 1) : ℕ) := by
  have hr0 : 0 < r := by have := (mem_Ioc.mp hr).1; omega
  have hrD : (r : ℤ) ≤ D := by exact_mod_cast (mem_Ioc.mp hr).2
  have ht : (candidatesOffset r s 0 : ℤ) < r := by
    exact_mod_cast (by simpa using candidates_offset_lt hr0 s 0)
  have ht0 : (0 : ℤ) ≤ (candidatesOffset r s 0 : ℤ) := Int.natCast_nonneg _
  obtain ⟨hj0,hjL⟩ := realCellPositionBounds hangle hμ hv0 hvμ hH hc i
  have hjJ : realCellPosition angle μ vbar H c i ≤ (J : ℤ) :=
    hjL.trans (by exact_mod_cast hLJ)
  have hprod := mul_le_mul_of_nonneg_left hjJ (Int.natCast_nonneg r)
  have hscale := mul_le_mul_of_nonneg_right hrD
    (show (0 : ℤ) ≤ (J : ℤ) + 1 by omega)
  constructor
  · unfold activeRowsOffset
    exact add_nonneg ht0 (mul_nonneg (Int.natCast_nonneg _) (by omega))
  · simp only [activeRowsOffset, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    nlinarith only [ht,hprod,hscale]

/-- Paper: lem:coverage (Lemma F.18), the actual typed physical coordinate.
-/
def realCellPhysicalSite (s : ℕ) {angle μ : ℝ} {vbar c : ℤ} {D r L J H : ℕ}
    (hangle : 0 < angle) (hμ : 0 ≤ μ) (hv0 : 0 ≤ vbar) (hvμ : (vbar : ℝ) < μ)
    (hH : 0 < H) (hc : c ∈ paperCellNumbers angle μ L H)
    (hLJ : L ≤ J) (hr : r ∈ Ioc (D / 2) D)
    (i : Fin (cellWindowLength angle μ vbar H c)) : ↥(realCellReadWindow D J) :=
  ⟨activeRowsOffset r s (realCellPosition angle μ vbar H c i),
    mem_Icc.mpr (realCellPhysicalOffsetBounds hangle hμ hv0 hvμ hH hc hLJ hr i)⟩

/-- Paper: lem:coverage (Lemma F.18), the finite coordinate keeps the literal signed offset.
-/
@[simp] theorem realCellPhysicalSiteValue (s : ℕ)
    {angle μ : ℝ} {vbar c : ℤ} {D r L J H : ℕ}
    (hangle : 0 < angle) (hμ : 0 ≤ μ) (hv0 : 0 ≤ vbar) (hvμ : (vbar : ℝ) < μ)
    (hH : 0 < H) (hc : c ∈ paperCellNumbers angle μ L H)
    (hLJ : L ≤ J) (hr : r ∈ Ioc (D / 2) D)
    (i : Fin (cellWindowLength angle μ vbar H c)) :
    (realCellPhysicalSite s hangle hμ hv0 hvμ hH hc hLJ hr i : ℤ) =
      activeRowsOffset r s (realCellPosition angle μ vbar H c i) := rfl

/-- Paper: lem:coverage (Lemma F.18), the actual cell projection of the Poisson field is injective.
-/
theorem realCellPhysicalSiteMapInjective (s : ℕ)
    {angle μ : ℝ} {vbar c : ℤ} {D r L J H : ℕ}
    (hangle : 0 < angle) (hμ : 0 ≤ μ) (hv0 : 0 ≤ vbar) (hvμ : (vbar : ℝ) < μ)
    (hH : 0 < H) (hc : c ∈ paperCellNumbers angle μ L H)
    (hLJ : L ≤ J) (hr : r ∈ Ioc (D / 2) D) :
    Function.Injective (realCellPhysicalSite s hangle hμ hv0 hvμ hH hc hLJ hr) := by
  have hr0 : 0 < r := by have := (mem_Ioc.mp hr).1; omega
  intro i j hij
  apply realCellPhysicalSiteInjective angle μ vbar H c hr0 s
  exact congrArg Subtype.val hij

/-- Paper: lem:coverage (Lemma F.18), every actual cell coordinate belongs to the genuine signed read mask.
-/
theorem realCellPhysicalSiteInReadMask (s : ℕ)
    {angle μ : ℝ} {vbar c : ℤ} {D r L J H : ℕ}
    (hangle : 0 < angle) (hμ : 0 ≤ μ) (hv0 : 0 ≤ vbar) (hvμ : (vbar : ℝ) < μ)
    (hH : 0 < H) (hc : c ∈ paperCellNumbers angle μ L H)
    (hLJ : L ≤ J) (hr : r ∈ Ioc (D / 2) D)
    (i : Fin (cellWindowLength angle μ vbar H c)) :
    (realCellPhysicalSite s hangle hμ hv0 hvμ hH hc hLJ hr i : ℤ) ∈
      LambertDigits.Normality.Divergence.Pisot.signedReadMask D (realCellReadWindow D J) s := by
  have hr0 : 0 < r := by have := (mem_Ioc.mp hr).1; omega
  refine mem_filter.mpr ⟨(realCellPhysicalSite s hangle hμ hv0 hvμ hH hc hLJ hr i).property,
    r,hr,?_⟩
  rw [realCellPhysicalSiteValue, active_rows_offset_source_identity hr0
    (mem_Ioc.mp hr).2 (Nat.ModEq.refl s)]
  exact dvd_mul_right _ _

end
end LambertDigits.Foundations.Analytic
