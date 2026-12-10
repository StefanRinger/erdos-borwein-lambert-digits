import LambertDigits.Foundations.Analytic.RealCellProtocolHeights
import LambertDigits.Resonance.Geometry.Converse.RowsAtoms

/-! The exact shared real the corresponding statement protocol as input to the existing finite
atom kernel. The source is still the entire unbounded Poisson field on
Icc 0 (D*(J+1)); no new artificial count source is introduced.
-/
namespace LambertDigits.Foundations.Analytic
noncomputable section
open Finset LambertDigits.Foundations.Entropy LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

/-- Paper: X:atom, the literal physical read of any
positive row position, including positions outside selected cells.
-/
def realRowReadSite {D J : ℕ} (s : ℕ) (r : ↥(Ioc (D / 2) D))
    (j : ↥(Ioc 0 J)) : ↥(realCellReadWindow D J) := by
  refine ⟨activeRowsOffset r s (j : ℕ), mem_Icc.mpr ⟨?_, ?_⟩⟩
  · unfold activeRowsOffset
    positivity
  · have hr0 : 0 < (r : ℕ) := by have := (mem_Ioc.mp r.property).1; omega
    have ht : (candidatesOffset r s 0 : ℤ) < r := by
      exact_mod_cast (by simpa using candidates_offset_lt hr0 s 0)
    have hrD : (r : ℤ) ≤ D := by exact_mod_cast (mem_Ioc.mp r.property).2
    have hjJ : (j : ℤ) ≤ J := by exact_mod_cast (mem_Ioc.mp j.property).2
    have hprod := mul_le_mul_of_nonneg_left hjJ (Int.natCast_nonneg (r : ℕ))
    have hscale := mul_le_mul_of_nonneg_right hrD
      (show (0 : ℤ) ≤ (J : ℤ) + 1 by omega)
    simp only [activeRowsOffset, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    nlinarith only [ht,hprod,hscale]

/-- Paper: X:atom, the physical read has its original
signed offset, with no rounding of the arithmetic source.
-/
@[simp] theorem realRowReadSiteValue {D J : ℕ} (s : ℕ) (r : ↥(Ioc (D / 2) D))
    (j : ↥(Ioc 0 J)) : (realRowReadSite s r j : ℤ) =
      activeRowsOffset r s (j : ℕ) := rfl

variable {a D L J H : ℕ} (data : MStarDataDiv a) (s : ℕ)
variable {angle μ : ℝ} {vbar : ℤ}
variable (ha : 0 < angle) (hμ : 0 ≤ μ) (hv0 : 0 ≤ vbar) (hvμ : (vbar : ℝ) < μ)
variable (hH : 0 < H) (hLJ : L ≤ J)
variable (W : ↥(realCellReadWindow D J) → LambertDigits.Normality.Divergence.Exponential.PaperEcapRestRecord D)
variable (L0 : ℕ)

/-- Paper: X:atom, the actual member's signed cell
position is a positive row index within the same literal truncation.
-/
def realCellRowIndex (c : RealCellIndex D L H angle μ)
    (u : RealCellMemberSites data s ha hμ hv0 hvμ hH hLJ W L0 c) : ↥(Ioc 0 J) := by
  let j := realCellPosition angle μ vbar H c.2.val u.val
  have hj := realCellPositionBounds ha hμ hv0 hvμ hH c.2.property u.val
  refine ⟨j.toNat, mem_Ioc.mpr ⟨?_, ?_⟩⟩ <;> dsimp only [j] at * <;> omega

/-- Paper: X:atom, exact recovery of the original
integer cell position from its positive row index.
-/
@[simp] theorem realCellRowIndexCast (c : RealCellIndex D L H angle μ)
    (u : RealCellMemberSites data s ha hμ hv0 hvμ hH hLJ W L0 c) :
    ((realCellRowIndex data s ha hμ hv0 hvμ hH hLJ W L0 c u : ℕ) : ℤ) =
      realCellPosition angle μ vbar H c.2.val u.val := by
  exact Int.toNat_of_nonneg (le_of_lt
    (realCellPositionBounds ha hμ hv0 hvμ hH c.2.property u.val).1)

/-- Paper: X:atom, the actual Ecap-selected cells
satisfy the general finite atom kernel's full read geometry.
-/
def realCellReadGeometry :
    CellReadGeometry (RealCellMemberSites data s ha hμ hv0 hvμ hH hLJ W L0)
      ↥(Ioc (D / 2) D) ↥(realCellReadWindow D J) J where
  owner := Prod.fst
  site := realRowReadSite s
  loc := realCellLocation data s ha hμ hv0 hvμ hH hLJ W L0
  jmap := realCellRowIndex data s ha hμ hv0 hvμ hH hLJ W L0
  loc_injective := realCellLocationInjective data s ha hμ hv0 hvμ hH hLJ W L0
  loc_eq := by
    intro c u
    apply Subtype.ext
    change activeRowsOffset c.1 s (realCellPosition angle μ vbar H c.2.val u.val) =
      activeRowsOffset c.1 s
        ((realCellRowIndex data s ha hμ hv0 hvμ hH hLJ W L0 c u : ℕ) : ℤ)
    rw [realCellRowIndexCast]
  unshared := by
    intro r j c u he
    have hrough := ((realCellMembersIff data s ha hμ hv0 hvμ hH hLJ W L0
      c.1.property c.2.property u.val).mp u.property).1
    have hs : activeRowsOffset r s (j : ℕ) =
      activeRowsOffset c.1 s (realCellPosition angle μ vbar H c.2.val u.val) :=
        congrArg Subtype.val he
    obtain ⟨hr,hj⟩ := signedRoughSiteUnshared c.1.property r.property hrough hs
    refine ⟨Subtype.ext hr, Subtype.ext ?_⟩
    have hi := realCellRowIndexCast data s ha hμ hv0 hvμ hH hLJ W L0 c u
    omega

/-- Paper: X:atom, the Ecap decoder defining the
actual coefficient at every literal positive read position.
-/
def realDecodedRowCoefficient (r : ↥(Ioc (D / 2) D)) (j : ↥(Ioc 0 J)) : ℝ :=
  ((W (realRowReadSite s r j)).expand (frameworkModulus D)
    (s + signedRemainderRepresentative (frameworkModulus D) (realRowReadSite s r j)) 0).value data r

/-- Paper: X:atom, the chosen member exponent
comes from the original Ecap membership test, not a coefficient assumption.
-/
def realCellMemberExponent (c : RealCellIndex D L H angle μ)
    (u : RealCellMemberSites data s ha hμ hv0 hvμ hH hLJ W L0 c) : ℤ :=
  Classical.choose (((realCellMembersIff data s ha hμ hv0 hvμ hH hLJ W L0
    c.1.property c.2.property u.val).mp u.property).2)

/-- Paper: X:atom, true coefficient factorization
at the same member, with the original signed exceptional factor.
-/
theorem realCellMemberExponentSpec (c : RealCellIndex D L H angle μ)
    (u : RealCellMemberSites data s ha hμ hv0 hvμ hH hLJ W L0 c) :
    realDecodedRowCoefficient data s W c.1
      (realCellRowIndex data s ha hμ hv0 hvμ hH hLJ W L0 c u) =
        (data.coeff 1 : ℝ) * (a : ℝ) ^
          realCellMemberExponent data s ha hμ hv0 hvμ hH hLJ W L0 c u ∧
      |realCellMemberExponent data s ha hμ hv0 hvμ hH hLJ W L0 c u - vbar| ≤ (L0 : ℤ) := by
  have h := Classical.choose_spec (((realCellMembersIff data s ha hμ hv0 hvμ hH hLJ W L0
    c.1.property c.2.property u.val).mp u.property).2)
  change _ ∧ |Classical.choose _ - vbar| ≤ (L0 : ℤ)
  refine ⟨?_, h.2⟩
  have he : realRowReadSite s c.1
      (realCellRowIndex data s ha hμ hv0 hvμ hH hLJ W L0 c u) =
      realCellPhysicalSite s ha hμ hv0 hvμ hH c.2.property hLJ c.1.property u.val := by
    apply Subtype.ext
    simp only [realRowReadSiteValue, realCellPhysicalSiteValue, realCellRowIndexCast]
  unfold realDecodedRowCoefficient
  rw [he]
  exact h.1

/-- Paper: X:atom, the finite atom kernel consumes
exactly the same raw height/excluded-count protocol as the real coverage proof.
-/
theorem realCellReadGeometryRawProtocol (x : ↥(realCellReadWindow D J) → ℕ) :
    rawCellProtocol (RealCellMemberSites data s ha hμ hv0 hvμ hH hLJ W L0)
      (realCellReadGeometry data s ha hμ hv0 hvμ hH hLJ W L0).loc
      ((realCellReadGeometry data s ha hμ hv0 hvμ hH hLJ W L0).countOffset angle vbar) x =
      realRawCellProtocol data s ha hμ hv0 hvμ hH hLJ W L0 x := by
  have he : (realCellReadGeometry data s ha hμ hv0 hvμ hH hLJ W L0).countOffset angle vbar =
      (fun c u => siteOffset angle vbar (realCellPosition angle μ vbar H c.2.val u.val)) := by
    funext c u
    change siteOffset angle vbar
      ((realCellRowIndex data s ha hμ hv0 hvμ hH hLJ W L0 c u : ℕ) : ℤ) = _
    rw [realCellRowIndexCast]
  rw [he]
  rfl

end
end LambertDigits.Foundations.Analytic
