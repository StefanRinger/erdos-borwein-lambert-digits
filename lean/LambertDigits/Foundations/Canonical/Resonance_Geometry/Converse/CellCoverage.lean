import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.CellMembers

/-!
# The same actual members and retained cards under the actual coupling

Only the full unconditioned Poisson row marginal is used. The member mask
continues to depend on the original arithmetic point through its true
finite remainder. The result uses the actual pivot count already used
by the raw-protocol and local-atom construction.
-/
namespace LambertDigits.Resonance.Geometry.Converse

open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology
noncomputable section

/-- Passing to the subtype of a finite member set changes no retained
card count. Both the bottoms and the reserve are the same sets. -/
theorem paperCellPivotCount_subtype {ι:Type*} [Fintype ι] [DecidableEq ι]
    (M:Finset ι) (q:ι→ℤ) (b:ℤ) (H k L0:ℕ) (τ:ℝ) :
    paperCellPivotCount (univ:Finset ↥M) (fun u=>q u.val) b H k L0 τ =
      paperCellPivotCount M q b H k L0 τ := by
  have hres : (reserveSites (univ:Finset ↥M) (fun u=>q u.val) (paperReserve b H)).card=
      (reserveSites M q (paperReserve b H)).card := by
    apply card_bij (fun u _=>u.val)
    · intro u hu
      exact mem_filter.mpr ⟨u.property,(mem_filter.mp hu).2⟩
    · intro u hu v hv he
      exact Subtype.ext he
    · intro u hu
      exact ⟨⟨u,(mem_filter.mp hu).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩,rfl⟩
  have hocc : occupiedBottoms (univ:Finset ↥M) (fun u=>q u.val)
      (range (H/(k+L0))) (paperBottom b k L0)=
      occupiedBottoms M q (range (H/(k+L0))) (paperBottom b k L0) := by
    ext i
    simp only [occupiedBottoms,mem_filter]
    constructor
    · rintro ⟨hi,u,hu,hq⟩
      exact ⟨hi,u.val,u.property,hq⟩
    · rintro ⟨hi,u,hu,hq⟩
      exact ⟨hi,⟨u,hu⟩,mem_univ _,hq⟩
  unfold paperCellPivotCount activePivotCount
  rw [hres,hocc]

namespace ExponentialData
variable {a:ℕ} {d:MStarData a} (C:ExponentialData d)

theorem actualCellPivotCount_eq_row (Y s:ℕ) (w:C.Remainder Y s)
    (angle:ℝ) (vbar:ℤ) (L0 k:ℕ) (τ:ℝ) (x:C.Source Y) (c:C.ActualCell Y angle) :
    C.actualCellPivotCount Y s w angle vbar L0 k τ x c =
      paperCellPivotCount (C.actualCellMembers Y s w angle vbar L0 c.1 c.2)
        (modelHeights angle vbar (fun j:↥(Ioc 0 (C.J Y))=>(j:ℕ)) (C.rowSource Y s c.1 x))
        ((poissonCellHeight (C.mean Y):ℤ)*c.2) (poissonCellHeight (C.mean Y)) k L0 τ := by
  let q : ↥(Ioc 0 (C.J Y))→ℤ := fun j=>
    (x (C.site Y s c.1 j):ℤ)-siteOffset angle vbar (j:ℕ)
  exact paperCellPivotCount_subtype (C.actualCellMembers Y s w angle vbar L0 c.1 c.2)
    q ((poissonCellHeight (C.mean Y):ℤ)*c.2) (poissonCellHeight (C.mean Y)) k L0 τ

/-- The mask-loss hypothesis is exactly the original nonmembership
marginal; it is discharged arithmetically below. -/
theorem actual_cell_coverage_eventually
    (hmean:Tendsto C.mean atTop atTop) :
    ∀ᶠ Y in atTop, ∀s:ℕ, ∀hQ:0<C.Q Y, ∀hN:2*C.Q Y≤C.scale Y,
      ∀angle:ℝ, ∀vbar:ℤ, ∀L0 k:ℕ, ∀r:C.Dilation Y,
      ∀c:↥(C.actualCellNumbers Y angle), ∀τ pout:ℝ,
      0<τ → 4*τ≤((C.actualCellBase Y s angle vbar r c).card:ℝ)*centralPoissonConstant →
      (∀j∈C.actualCellBase Y s angle vbar r c,
        weightedEventMass (C.coupling Y s)
          {z | ¬C.PaperMember Y s (C.remainder Y s z.1) vbar L0 r j}≤pout) →
      ((poissonCellHeight (C.mean Y)/(k+L0):ℕ):ℝ)*
        (1-exp (-(((C.actualCellBase Y s angle vbar r c).card:ℝ)*L0*centralPoissonConstant/
          (poissonCellHeight (C.mean Y):ℝ)))-
            4/(((C.actualCellBase Y s angle vbar r c).card:ℝ)*centralPoissonConstant))-
      (1+((poissonCellHeight (C.mean Y)/(k+L0):ℕ):ℝ)/τ)*
        ((C.actualCellBase Y s angle vbar r c).card:ℝ)*pout ≤
      ∑'z:ℕ×C.Source Y,C.coupling Y s z*
        (C.actualCellPivotCount Y s (C.remainder Y s z.1) angle vbar L0 k τ z.2 (r,c):ℝ) := by
  filter_upwards [hmean.eventually paper_cell_coverage_of_mask_budget_uniform_eventually] with Y hcover
  intro s hQ hN angle vbar L0 k r c τ pout hτ hreserve hmask
  have hcell:∀j∈C.actualCellBase Y s angle vbar r c,
      InPaperCell angle (C.mean Y) (((poissonCellHeight (C.mean Y):ℤ)*c):ℤ)
        (poissonCellHeight (C.mean Y)) vbar (j:ℕ) := by
    intro j hj
    have hwin := (C.mem_actualCellWindow Y angle vbar c j).mp (mem_filter.mp hj).1
    simpa only [gridCellLower,Int.cast_mul,Int.cast_natCast] using hwin
  have hmask':∀j∈C.actualCellBase Y s angle vbar r c,
      weightedEventMass (C.coupling Y s) {z | j∉C.actualCellMembers Y s
        (C.remainder Y s z.1) angle vbar L0 r c}≤pout := by
    intro j hj
    have hwin := (mem_filter.mp hj).1
    have he : {z:ℕ×C.Source Y | j∉C.actualCellMembers Y s (C.remainder Y s z.1) angle vbar L0 r c}=
        {z | ¬C.PaperMember Y s (C.remainder Y s z.1) vbar L0 r j} := by
      ext z
      simp only [actualCellMembers,mem_filter,hwin,true_and,Set.mem_setOf_eq]
    rw [he]
    exact hmask j hj
  have hh := hcover (ℕ×C.Source Y) ↥(Ioc 0 (C.J Y)) (C.coupling Y s)
    (C.coupling_nonneg Y s hQ hN) (C.coupling_hasSum Y s hQ hN)
    (fun z=>C.rowSource Y s r z.2) (C.coupling_row_marginal Y s hQ hN r)
    angle ((poissonCellHeight (C.mean Y):ℤ)*c) vbar
    (fun j:↥(Ioc 0 (C.J Y))=>(j:ℕ)) (C.actualCellBase Y s angle vbar r c)
    hcell (fun z=>C.actualCellMembers Y s (C.remainder Y s z.1) angle vbar L0 r c)
    k L0 τ pout hτ hreserve hmask'
  simpa only [C.actualCellPivotCount_eq_row] using hh

/-- The actual coefficient identity and literal scales discharge the
mask probabilities for every cell and every residue at once. -/
theorem actual_cell_coverage_of_paperParameters {eta:ℝ} {B:ℕ}
    (h:C.PaperParameter eta B) (heta:0<eta) (hB:2≤B)
    (hcoeff:C.coefficientsIdentity) :
    ∃A:ℝ,0≤A ∧ ∀ᶠ Y in atTop, ∀s∈range (C.Q Y), ∀angle:ℝ, ∀k:ℕ,
      ∀r:C.Dilation Y, ∀c:↥(C.actualCellNumbers Y angle), ∀τ:ℝ,
      0<τ → 4*τ≤((C.actualCellBase Y s angle (ExponentialParameters.vbar d Y) r c).card:ℝ)*centralPoissonConstant →
      let S:=C.actualCellBase Y s angle (ExponentialParameters.vbar d Y) r c
      let H:=poissonCellHeight (C.mean Y)
      let L0:=ExponentialParameters.L0 Y
      ((H/(k+L0):ℕ):ℝ)*(1-exp (-((S.card:ℝ)*L0*centralPoissonConstant/(H:ℝ)))-
        4/((S.card:ℝ)*centralPoissonConstant))-
      (1+((H/(k+L0):ℕ):ℝ)/τ)*(S.card:ℝ)*ExponentialParameters.memberOutBound A Y ≤
        ∑'z:ℕ×C.Source Y,C.coupling Y s z*
          (C.actualCellPivotCount Y s (C.remainder Y s z.1) angle
            (ExponentialParameters.vbar d Y) L0 k τ z.2 (r,c):ℝ) := by
  obtain ⟨A,hA,hmask⟩ := C.actual_member_loss_eventually h heta hB hcoeff
  refine ⟨A,hA,?_⟩
  filter_upwards [hmask,C.actual_cell_coverage_eventually
    (C.mean_tendsto_of_paperParameters h),ExponentialParameters.AP_size_eventually]
    with Y hm hc hAP
  intro s hs angle k r c τ hτ hreserve
  have hQ:0<C.Q Y := by rw [h.Q_eq]; exact ExponentialParameters.Q_pos Y
  have hN:2*C.Q Y≤C.scale Y := by simpa only [h.Q_eq,C.scale_eq_paper h] using hAP
  apply hc s hQ hN angle (ExponentialParameters.vbar d Y) (ExponentialParameters.L0 Y)
    k r c τ (ExponentialParameters.memberOutBound A Y) hτ hreserve
  intro j hj
  exact hm s hs r j (mem_filter.mp hj).2

#print axioms paperCellPivotCount_subtype
#print axioms actualCellPivotCount_eq_row
#print axioms actual_cell_coverage_of_paperParameters
end ExponentialData
end
end LambertDigits.Resonance.Geometry.Converse
