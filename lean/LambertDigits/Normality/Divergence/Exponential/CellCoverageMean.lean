import LambertDigits.Normality.Divergence.Exponential.CellCoverage
import LambertDigits.Normality.Divergence.Exponential.CellMeans
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.CellCoverageMean

/-! The exact finite shortage-to-mean inequality is reused directly; the
actual residue/card observables are those of the new divergence data. -/
namespace LambertDigits.Normality.Divergence.Exponential
noncomputable section
open Finset Filter Real LambertDigits.Averages LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology

namespace ModelData
variable {a:ℕ} {d:MStarDataDiv a} (C:ModelData d)

/-- Paper: lem:coverage (Lemma F.18), the actual retained-card count averaged over the true residue classes.
-/
theorem actual_cell_coverage_mean_eventually (hmean:Tendsto C.mean atTop atTop) :
    ∀ᶠ Y in atTop, ∀angle:ℝ, ∀vbar:ℤ, ∀L0 k:ℕ,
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
  filter_upwards [C.actual_cell_coverage_eventually hmean] with Y hcover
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

#print axioms actual_cell_coverage_mean_eventually
end ModelData
end
end LambertDigits.Normality.Divergence.Exponential
