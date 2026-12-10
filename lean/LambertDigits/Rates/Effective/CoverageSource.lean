import LambertDigits.Rates.Effective.CoverageUniform
import LambertDigits.Normality.Divergence.Exponential.CellCoverageMean

/-! # Finite coverage on the original arithmetic source

`thm:rate`, condition Q5. The original common remainder,
row marginal and coupled masks are unchanged; the scalar mean threshold
is the explicit number `144`.
-/
namespace LambertDigits.Rates.Effective.ModelData
noncomputable section
open Finset Filter Real LambertDigits.Averages LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Normality.Divergence.Exponential.ModelData
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
variable {a : ℕ} {d : MStarDataDiv a} (C : ModelData d)

theorem actual_cell_coverage_at
    (Y : ℕ) (hμ : 144 ≤ C.mean Y) :
    ∀s:ℕ, ∀hQ:0<C.Q Y, ∀hN:2*C.Q Y≤C.scale Y,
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
  have hcover := paper_cell_coverage_of_mask_budget_uniform_at hμ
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

theorem actual_cell_coverage_mean_at (Y : ℕ) (hμ : 144 ≤ C.mean Y) :
    ∀angle:ℝ, ∀vbar:ℤ, ∀L0 k:ℕ,
      ∀r:C.Dilation Y, ∀c:↥(C.actualCellNumbers Y angle), ∀τ pout:ℝ,
      0<C.Q Y → 2*C.Q Y≤C.scale Y → 0<angle → 0≤vbar → (vbar:ℝ)<C.mean Y →
      0<poissonCellHeight (C.mean Y) → C.L Y≤C.J Y →
      (r:ℕ)*roughPeriod (C.D Y)∣C.Q Y →
      0<cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) c →
      0<τ → 0≤pout →
      4*τ≤((cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) c:ℝ)*
        roughDensity (C.D Y)/2)*centralPoissonConstant →
      (∀s∈range (C.Q Y),∀j∈C.actualCellBase Y s angle vbar r c,
        weightedEventMass (C.coupling Y s)
          {z | ¬C.PaperMember Y s (C.remainder Y s z.1) vbar L0 r j}≤pout) →
      let H:=poissonCellHeight (C.mean Y)
      let K:=cellWindowLength angle (C.mean Y) vbar H c
      let I:ℝ:=((H/(k+L0):ℕ):ℝ)
      let m:ℝ:=(K:ℝ)*roughDensity (C.D Y)
      I*(1-7/m-exp (-(m/2*L0*centralPoissonConstant/(H:ℝ)))-
        8/(m*centralPoissonConstant))-(1+I/τ)*m*pout ≤
      uniformMean (fun s:Fin (C.Q Y)=>
        ∑'z:ℕ×C.Source Y,C.coupling Y s.val z*
          (C.actualCellPivotCount Y s.val (C.remainder Y s.val z.1) angle vbar L0 k τ z.2 (r,c):ℝ)) := by
  have hcover := actual_cell_coverage_at C Y hμ
  intro angle vbar L0 k r c τ pout hQ hN ha hv₀ hvμ hH hLJ hdiv hK hτ hp hreserve hmask
  letI : NeZero (C.Q Y):=⟨hQ.ne'⟩
  dsimp only
  apply average_coverage_from_shortage
    (fun s:Fin (C.Q Y)=>(C.actualCellBase Y s.val angle vbar r c).card)
    (fun s:Fin (C.Q Y)=>∑'z:ℕ×C.Source Y,C.coupling Y s.val z*
      (C.actualCellPivotCount Y s.val (C.remainder Y s.val z.1) angle vbar L0 k τ z.2 (r,c):ℝ))
  · intro s; positivity
  · intro s
    exact tsum_nonneg (fun z=>mul_nonneg (C.coupling_nonneg Y s.val hQ hN z) (Nat.cast_nonneg _))
  · exact mul_pos (by exact_mod_cast hK)
      (by rw [← RoughnessVariance.primeDensity_primesLE];
          exact RoughnessVariance.primeDensity_pos _ (fun p hp=>(Nat.mem_primesLE.mp hp).2))
  · positivity
  · exact centralPoissonConstant_pos
  · exact_mod_cast hH
  · positivity
  · exact hτ
  · exact hp
  · exact C.actualCellBase_mean Y angle vbar c ha hv₀ hvμ hH hLJ c.property r hQ hdiv
  · simpa only [mul_assoc] using
      C.actualCellBase_shortage Y angle vbar c ha hv₀ hvμ hH hLJ c.property r hQ hdiv hK
  · intro s hs
    apply hcover s.val hQ hN angle vbar L0 k r c τ pout hτ
    · exact hreserve.trans (mul_le_mul_of_nonneg_right hs centralPoissonConstant_pos.le)
    · exact hmask s.val (mem_range.mpr s.isLt)

#print axioms actual_cell_coverage_at
#print axioms actual_cell_coverage_mean_at
end
end LambertDigits.Rates.Effective.ModelData
