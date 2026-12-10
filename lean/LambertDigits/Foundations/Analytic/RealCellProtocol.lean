import LambertDigits.Foundations.Analytic.RealCellPhysicalSites
import LambertDigits.Foundations.Analytic.RealRecordMembers
import LambertDigits.Normality.Divergence.Exponential.ConcretePivots
import LambertDigits.Normality.Divergence.Exponential.CellCoverage

/-! Literal cell members, retained pivots and raw protocols on the same
finite Ecap remainder field and unbounded Poisson count field.  No
independence between the two fields is imposed. -/
namespace LambertDigits.Foundations.Analytic
noncomputable section
open Finset LambertDigits.Foundations.Entropy LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

variable {a D L J H : ℕ} (data : MStarDataDiv a) (s : ℕ)
variable {angle μ : ℝ} {vbar : ℤ}
variable (ha : 0 < angle) (hμ : 0 ≤ μ) (hv0 : 0 ≤ vbar) (hvμ : (vbar : ℝ) < μ)
variable (hH : 0 < H) (hLJ : L ≤ J)
variable (W : ↥(realCellReadWindow D J) → LambertDigits.Normality.Divergence.Exponential.PaperEcapRestRecord D)
variable (L0 : ℕ)

/-- Paper: lem:coverage (Lemma F.18), the actual member mask, decoded
from precisely the recorded Ecap coordinate at its physical site.
-/
def realCellMembers {r : ℕ} {c : ℤ} (hr : r ∈ Ioc (D / 2) D)
    (hc : c ∈ paperCellNumbers angle μ L H) :
    Finset (Fin (cellWindowLength angle μ vbar H c)) :=
  univ.filter (fun i =>
    signedRecordMember data D r s (realCellPosition angle μ vbar H c i) vbar L0
      ((W (realCellPhysicalSite s ha hμ hv0 hvμ hH hc hLJ hr i)).expand
        (frameworkModulus D)
        (s + signedRemainderRepresentative (frameworkModulus D)
          (realCellPhysicalSite s ha hμ hv0 hvμ hH hc hLJ hr i)) 0))

/-- Paper: lem:coverage (Lemma F.18), the finite mask has exactly the
paper's decoded remainder test, with no extra local exclusion.
-/
@[simp] theorem realCellMembersIff {r : ℕ} {c : ℤ} (hr : r ∈ Ioc (D / 2) D)
    (hc : c ∈ paperCellNumbers angle μ L H)
    (i : Fin (cellWindowLength angle μ vbar H c)) :
    i ∈ realCellMembers data s ha hμ hv0 hvμ hH hLJ W L0 hr hc ↔
      signedRecordMember data D r s (realCellPosition angle μ vbar H c i) vbar L0
        ((W (realCellPhysicalSite s ha hμ hv0 hvμ hH hc hLJ hr i)).expand
          (frameworkModulus D)
          (s + signedRemainderRepresentative (frameworkModulus D)
            (activeRowsOffset r s (realCellPosition angle μ vbar H c i))) 0) := by
  constructor
  · intro hi
    exact (Finset.mem_filter.mp hi).2
  · intro hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩

/-- Paper: lem:coverage (Lemma F.18), every actual member is in the
unchanged rough residue-row base.
-/
theorem realCellMembersSubsetBase {r : ℕ} {c : ℤ} (hr : r ∈ Ioc (D / 2) D)
    (hc : c ∈ paperCellNumbers angle μ L H) :
    realCellMembers data s ha hμ hv0 hvμ hH hLJ W L0 hr hc ⊆
      realCellBase D r s angle μ vbar H c := by
  intro i hi
  exact (realCellBaseIffSignedRough ha hμ hv0 hvμ hH hc D r s i).mpr
    ((realCellMembersIff data s ha hμ hv0 hvμ hH hLJ W L0 hr hc i).mp hi).1

/-- Paper: lem:coverage (Lemma F.18), the actual retained-card count
on one cell, using its literal mask and full Poisson heights.
-/
def realCellPivotCount (k : ℕ) (τ : ℝ)
    (x : ↥(realCellReadWindow D J) → ℕ)
    {r : ℕ} {c : ℤ} (hr : r ∈ Ioc (D / 2) D)
    (hc : c ∈ paperCellNumbers angle μ L H) : ℕ :=
  paperCellPivotCount (realCellMembers data s ha hμ hv0 hvμ hH hLJ W L0 hr hc)
    (modelHeights angle vbar (realCellPosition angle μ vbar H c)
      (fun i => x (realCellPhysicalSite s ha hμ hv0 hvμ hH hc hLJ hr i)))
    ((H : ℤ) * c) H k L0 τ

/-- Paper: lem:coverage (Lemma F.18), the row count is the sum of
the actual retained-card counts over exactly the full paper cells.
-/
def realRowPivotCount (k : ℕ) (τ : ℝ)
    (x : ↥(realCellReadWindow D J) → ℕ) {r : ℕ} (hr : r ∈ Ioc (D / 2) D) : ℕ :=
  ∑ c : ↥(paperCellNumbers angle μ L H),
    realCellPivotCount data s ha hμ hv0 hvμ hH hLJ W L0 k τ x hr c.property

/-- Paper: lem:coverage (Lemma F.18), every retained pivot uses an
actual member of the same cell.
-/
theorem realCellPivotCountLeCard (k : ℕ) (τ : ℝ)
    (x : ↥(realCellReadWindow D J) → ℕ)
    {r : ℕ} {c : ℤ} (hr : r ∈ Ioc (D / 2) D)
    (hc : c ∈ paperCellNumbers angle μ L H) :
    realCellPivotCount data s ha hμ hv0 hvμ hH hLJ W L0 k τ x hr hc ≤
      (realCellMembers data s ha hμ hv0 hvμ hH hLJ W L0 hr hc).card :=
  paperCellPivotCount_le_card _ _ _ _ _ _ _

/-- Paper: lem:coverage (Lemma F.18), the actual retained dilation
and full-cell number indexing one component of the raw protocol.
-/
abbrev RealCellIndex (D L H : ℕ) (angle μ : ℝ) :=
  ↥(Ioc (D / 2) D) × ↥(paperCellNumbers angle μ L H)

/-- Paper: lem:coverage (Lemma F.18), the sites recorded in one
cell are exactly its actual Ecap-selected members.
-/
abbrev RealCellMemberSites (c : RealCellIndex D L H angle μ) :=
  ↥(realCellMembers data s ha hμ hv0 hvμ hH hLJ W L0 c.1.property c.2.property)

/-- Paper: lem:coverage (Lemma F.18), the physical location map of
the actual member-cell family.
-/
def realCellLocation :
    (Σ c : RealCellIndex D L H angle μ,
      RealCellMemberSites data s ha hμ hv0 hvμ hH hLJ W L0 c) →
        ↥(realCellReadWindow D J) :=
  fun u => realCellPhysicalSite s ha hμ hv0 hvμ hH u.1.2.property hLJ u.1.1.property u.2.val

/-- Paper: lem:coverage (Lemma F.18), actual member-cell sites
are globally disjoint: roughness determines the dilation, and the
half-open height window then determines the cell.
-/
theorem realCellLocationInjective :
    Function.Injective (realCellLocation data s ha hμ hv0 hvμ hH hLJ W L0) := by
  rintro ⟨⟨⟨r,hr⟩,⟨c,hc⟩⟩,⟨i,hi⟩⟩ ⟨⟨⟨r',hr'⟩,⟨c',hc'⟩⟩,⟨i',hi'⟩⟩ he
  have hrough := ((realCellMembersIff data s ha hμ hv0 hvμ hH hLJ W L0 hr hc i).mp hi).1
  have hsite : activeRowsOffset r' s (realCellPosition angle μ vbar H c' i') =
      activeRowsOffset r s (realCellPosition angle μ vbar H c i) :=
    congrArg Subtype.val he.symm
  obtain ⟨hrr,hjj⟩ := signedRoughSiteUnshared hr hr' hrough hsite
  subst r'
  have hcc : c = c' := gridCell_unique hH
    (realCellPositionInCell ha μ vbar H c i)
    (by rw [← hjj]; exact realCellPositionInCell ha μ vbar H c' i')
  subst c'
  have hii : i = i' := realCellPositionInjective angle μ vbar H c hjj.symm
  subst i'
  rfl

/-- Paper: lem:coverage (Lemma F.18), the actual centered height
at a member is taken from the same full unbounded count field.
-/
def realCellHeight (x : ↥(realCellReadWindow D J) → ℕ)
    (c : RealCellIndex D L H angle μ)
    (u : RealCellMemberSites data s ha hμ hv0 hvμ hH hLJ W L0 c) : ℤ :=
  (x (realCellLocation data s ha hμ hv0 hvμ hH hLJ W L0 ⟨c,u⟩) : ℤ) -
    siteOffset angle vbar (realCellPosition angle μ vbar H c.2.val u.val)

/-- Paper: lem:coverage (Lemma F.18), enumeration by the actual
member subtype preserves the literal retained-pivot count.
-/
theorem realCellPivotCountSubtype (k : ℕ) (τ : ℝ)
    (x : ↥(realCellReadWindow D J) → ℕ) (c : RealCellIndex D L H angle μ) :
    paperCellPivotCount
      (univ : Finset (RealCellMemberSites data s ha hμ hv0 hvμ hH hLJ W L0 c))
      (realCellHeight data s ha hμ hv0 hvμ hH hLJ W L0 x c)
      ((H : ℤ) * c.2.val) H k L0 τ =
      realCellPivotCount data s ha hμ hv0 hvμ hH hLJ W L0 k τ x c.1.property c.2.property := by
  exact paperCellPivotCount_subtype
    (realCellMembers data s ha hμ hv0 hvμ hH hLJ W L0 c.1.property c.2.property)
    (modelHeights angle vbar (realCellPosition angle μ vbar H c.2.val)
      (fun i => x (realCellPhysicalSite s ha hμ hv0 hvμ hH c.2.property hLJ c.1.property i)))
    ((H : ℤ) * c.2.val) H k L0 τ

/-- Paper: lem:coverage (Lemma F.18), the literal raw protocol
records actual cell-height multisets and every excluded count.
-/
def realRawCellProtocol (x : ↥(realCellReadWindow D J) → ℕ) :=
  rawCellProtocol (RealCellMemberSites data s ha hμ hv0 hvμ hH hLJ W L0)
    (realCellLocation data s ha hμ hv0 hvμ hH hLJ W L0)
    (fun c u => siteOffset angle vbar (realCellPosition angle μ vbar H c.2.val u.val)) x

/-- Paper: lem:coverage (Lemma F.18), the first raw component is
precisely the multiset of actual centered cell heights.
-/
theorem realRawCellProtocolHeightMultisets (x : ↥(realCellReadWindow D J) → ℕ) :
    (realRawCellProtocol data s ha hμ hv0 hvμ hH hLJ W L0 x).1 =
      fun c => valueMultiset (realCellHeight data s ha hμ hv0 hvμ hH hLJ W L0 x c) := rfl

/-- Paper: lem:coverage (Lemma F.18), the second raw component
retains all Poisson counts outside the actual selected cell sites.
-/
theorem realRawCellProtocolExcludedCounts (x : ↥(realCellReadWindow D J) → ℕ) :
    (realRawCellProtocol data s ha hμ hv0 hvμ hH hLJ W L0 x).2 =
      outsideCounts (RealCellMemberSites data s ha hμ hv0 hvμ hH hLJ W L0)
        (realCellLocation data s ha hμ hv0 hvμ hH hLJ W L0) x := rfl

/-- Paper: lem:coverage (Lemma F.18), a cell's retained-pivot count
is determined by the actual raw protocol.
-/
theorem realCellPivotCountOfRawProtocol (k : ℕ) (τ : ℝ)
    {x y : ↥(realCellReadWindow D J) → ℕ}
    (he : realRawCellProtocol data s ha hμ hv0 hvμ hH hLJ W L0 x =
      realRawCellProtocol data s ha hμ hv0 hvμ hH hLJ W L0 y)
    (c : RealCellIndex D L H angle μ) :
    realCellPivotCount data s ha hμ hv0 hvμ hH hLJ W L0 k τ x c.1.property c.2.property =
      realCellPivotCount data s ha hμ hv0 hvμ hH hLJ W L0 k τ y c.1.property c.2.property := by
  have hm := congrArg Prod.fst he
  rw [realRawCellProtocolHeightMultisets, realRawCellProtocolHeightMultisets] at hm
  rw [← realCellPivotCountSubtype, ← realCellPivotCountSubtype]
  exact paperCellPivotCount_univ_eq_of_multiset _ _ (congrFun hm c) _ _ _ _ _

/-- Paper: lem:coverage (Lemma F.18), the actual sum of retained
pivots in each row is determined by the raw protocol.
-/
theorem realRowPivotCountOfRawProtocol (k : ℕ) (τ : ℝ)
    {x y : ↥(realCellReadWindow D J) → ℕ}
    (he : realRawCellProtocol data s ha hμ hv0 hvμ hH hLJ W L0 x =
      realRawCellProtocol data s ha hμ hv0 hvμ hH hLJ W L0 y)
    {r : ℕ} (hr : r ∈ Ioc (D / 2) D) :
    realRowPivotCount data s ha hμ hv0 hvμ hH hLJ W L0 k τ x hr =
      realRowPivotCount data s ha hμ hv0 hvμ hH hLJ W L0 k τ y hr := by
  apply sum_congr rfl
  intro c hc
  exact realCellPivotCountOfRawProtocol data s ha hμ hv0 hvμ hH hLJ W L0 k τ he (⟨r,hr⟩,c)

end
end LambertDigits.Foundations.Analytic
