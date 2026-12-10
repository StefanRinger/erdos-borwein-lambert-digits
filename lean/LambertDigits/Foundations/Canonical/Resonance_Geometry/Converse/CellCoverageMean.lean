import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.CellCoverage
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.CellMean

/-! Averaging the actual coupled card count over the original residues.
The member-loss term uses the exact first moment of the actual base
cardinality, while the exceptional residue mass comes from its proved
short-interval variance. -/
namespace LambertDigits.Resonance.Geometry.Converse
open Finset Filter Real LambertDigits.Averages LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology
noncomputable section

/-- A finite averaging identity with a quantitative shortage bound.
All observable moments will be supplied by the actual arithmetic sets. -/
theorem average_coverage_from_shortage {Ω:Type*} [Fintype Ω] [Nonempty Ω]
    (n V:Ω→ℝ) {m I c H L0 τ pout:ℝ}
    (hn:∀s,0≤n s) (hV:∀s,0≤V s) (hm:0<m) (hI:0≤I)
    (hc:0<c) (hH:0<H) (hL0:0≤L0) (hτ:0<τ) (hp:0≤pout)
    (hmean:uniformMean n=m)
    (hbad:uniformMean (fun s=>if n s<(3/5:ℝ)*m then (1:ℝ) else 0)≤7/m)
    (hcover:∀s,m/2≤n s →
      I*(1-exp (-(n s*L0*c/H))-4/(n s*c))-(1+I/τ)*n s*pout≤V s) :
    I*(1-7/m-exp (-(m/2*L0*c/H))-8/(m*c))-(1+I/τ)*m*pout≤uniformMean V := by
  let B:=1-exp (-(m/2*L0*c/H))-8/(m*c)
  let E:Ω→ℝ := fun s=>if n s<(3/5:ℝ)*m then 1 else 0
  let cost:ℝ := (1+I/τ)*pout
  have hcost:0≤cost := by dsimp [cost]; positivity
  have hpoint (s:Ω):I*B≤V s+I*E s+cost*n s := by
    by_cases hb:n s<(3/5:ℝ)*m
    · have hB:B≤1 := by
        dsimp [B]
        have he:=exp_pos (-(m/2*L0*c/H))
        have hi:0≤8/(m*c) := by positivity
        linarith
      have hv:=hV s
      have hcst:=mul_nonneg hcost (hn s)
      have hib:=mul_le_mul_of_nonneg_left hB hI
      simp only [E,if_pos hb]
      nlinarith only [hib,hv,hcst]
    · have hns:m/2≤n s := by have hh:=le_of_not_gt hb; linarith
      have hnc:0<n s*c := mul_pos (by linarith) hc
      have he:exp (-(n s*L0*c/H))≤exp (-(m/2*L0*c/H)) := by
        apply exp_le_exp.mpr
        apply neg_le_neg
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hns hL0) hc.le) hH.le
      have hi:4/(n s*c)≤8/(m*c) := by
        calc
          _ ≤ 4/((m/2)*c) := div_le_div_of_nonneg_left (by norm_num)
            (by positivity) (mul_le_mul_of_nonneg_right hns hc.le)
          _ = _ := by field_simp; ring
      have hbase:B≤1-exp (-(n s*L0*c/H))-4/(n s*c) := by dsimp [B]; linarith
      have hh:=hcover s hns
      have hib:=mul_le_mul_of_nonneg_left hbase hI
      simp only [E,if_neg hb]
      dsimp [cost]
      nlinarith only [hh,hib]
  have hav : I*B≤uniformMean (fun s=>V s+I*E s+cost*n s) := by
    rw [← uniformMean_const (α:=Ω) (I*B)]
    exact div_le_div_of_nonneg_right (sum_le_sum (fun s _=>hpoint s)) (Nat.cast_nonneg _)
  have hlin : uniformMean (fun s=>V s+I*E s+cost*n s)=
      uniformMean V+I*uniformMean E+cost*uniformMean n := by
    unfold uniformMean
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum]
    ring
  rw [hlin,hmean] at hav
  have hib:=mul_le_mul_of_nonneg_left hbad hI
  change I*uniformMean E≤I*(7/m) at hib
  dsimp [B,cost] at hav
  nlinarith only [hav,hib]

namespace ExponentialData
variable {a:ℕ} {d:MStarData a} (C:ExponentialData d)

/-- The exact finite cell lower bound averaged over the original modulus.
The only local hypotheses here are the numerical reserve size and the
same explicit mask loss used in the single-cell theorem. -/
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
end ExponentialData
#print axioms average_coverage_from_shortage
end
end LambertDigits.Resonance.Geometry.Converse
