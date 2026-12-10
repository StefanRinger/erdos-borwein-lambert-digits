import LambertDigits.Additive.PhaseAtomTruncation
import LambertDigits.Additive.PhaseCountSummation

/-! # Exact phase atom limits, prefix sampling and the unrestricted mixture -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the uniform actual-source truncation bound removes the fixed prime-power
cuts from every exact dyadic phase atom law. -/
theorem phaseAtomDyadicLimitOfTruncations {w : ℕ → ℕ} (hw : additive w)
    {g : ℕ} (hg : 0<g) (hs : Summable (primeResidueErrorWeight w g))
    (b : Fin g) (v : ℕ)
    (hcut : ∀ P : ℕ, 1≤P →
      Tendsto (fun Y : ℝ => (g : ℝ)/Y*
        (phaseDyadicAtomCount (primePreservingTruncation w P (2*P)) g b v Y : ℝ))
        atTop (𝓝 (phasePoissonAtom (primePreservingTruncation w P (2*P)) g b v))) :
    Tendsto (fun Y : ℝ => (g : ℝ)/Y*(phaseDyadicAtomCount w g b v Y : ℝ))
      atTop (𝓝 (phasePoissonAtom w g b v)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have htarget := Metric.tendsto_nhds.mp
    (phasePoissonAtomTruncationTendsto hw hg hs b v) (ε/3) (by positivity)
  have herror : Tendsto (fun P : ℕ => 4*(g : ℝ)*Delta P (2*P)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      LambertDigits.Binary.badTypeError_diagonal_tendsto_zero.const_mul (4*(g : ℝ))
  obtain ⟨P,hPone,hPt,hPe⟩ :=
    ((eventually_ge_atTop (1 : ℕ)).and (htarget.and
      (herror.eventually (gt_mem_nhds (show 0<ε/3 by positivity))))).exists
  filter_upwards [Metric.tendsto_nhds.mp (hcut P hPone) (ε/3) (by positivity),
    eventually_gt_atTop (0 : ℝ)] with Y hYcut hY
  have ht := primePreservingPhaseAtomTransfer hw P (2*P) g b v hY
  rw [Real.dist_eq] at hPt hYcut ⊢
  calc
    _ ≤ |(g : ℝ)/Y*(phaseDyadicAtomCount w g b v Y : ℝ)-
        (g : ℝ)/Y*(phaseDyadicAtomCount (primePreservingTruncation w P (2*P)) g b v Y : ℝ)|+
      |(g : ℝ)/Y*(phaseDyadicAtomCount (primePreservingTruncation w P (2*P)) g b v Y : ℝ)-
        phasePoissonAtom w g b v| := abs_sub_le _ _ _
    _ ≤ 4*(g : ℝ)*Delta P (2*P)+
      (|(g : ℝ)/Y*(phaseDyadicAtomCount (primePreservingTruncation w P (2*P)) g b v Y : ℝ)-
        phasePoissonAtom (primePreservingTruncation w P (2*P)) g b v|+
      |phasePoissonAtom (primePreservingTruncation w P (2*P)) g b v-
        phasePoissonAtom w g b v|) :=
      add_le_add ht (abs_sub_le _ _ _)
    _ < ε := by linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the ordinary positive-prefix law follows from the actual phase atom law
through all real dyadic scales, without selecting a scale set. -/
theorem phaseAtomPrefixLimitOfDyadic (w : ℕ → ℕ) {g : ℕ} (hg : 0<g)
    (b : Fin g) (v : ℕ) (target : ℝ)
    (hdyadic : Tendsto (fun Y : ℝ => (g : ℝ)/Y*(phaseDyadicAtomCount w g b v Y : ℝ))
      atTop (𝓝 target)) :
    Tendsto (fun X : ℝ => (g : ℝ)/X*(phasePrefixAtomCount w g b v X : ℝ))
      atTop (𝓝 target) := by
  have hgR : (g : ℝ)≠0 := by exact_mod_cast hg.ne'
  have hd : Tendsto (fun Y : ℝ =>
      (dyadicCount (fun m => m%g=b.val ∧ H w m=v) Y : ℝ)/Y)
      atTop (𝓝 (target/(g : ℝ))) := by
    apply (hdyadic.div_const (g : ℝ)).congr'
    filter_upwards [] with Y
    have hc : phaseDyadicAtomCount w g b v Y=
        dyadicCount (fun m => m%g=b.val ∧ H w m=v) Y := by
      unfold phaseDyadicAtomCount dyadicCount
      congr 1
      ext m
      simp
    rw [hc]
    field_simp
  have hp := (LambertDigits.Correlation.Natural.natFrequencyReal_tendsto_of_dyadic
    (fun m => m%g=b.val ∧ H w m=v) (target/(g : ℝ)) hd).const_mul (g : ℝ)
  have ht : (g : ℝ)*(target/(g : ℝ))=target := by field_simp
  rw [ht] at hp
  apply hp.congr'
  filter_upwards [] with X
  unfold LambertDigits.Correlation.Natural.natFrequencyReal phasePrefixAtomCount
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the literal dyadic phase atoms partition the full multiplicity atom. -/
theorem phaseDyadicAtomCountSum (w : ℕ → ℕ) {g : ℕ} (hg : 0<g) (v : ℕ) (Y : ℝ) :
    (∑ b : Fin g, (phaseDyadicAtomCount w g b v Y : ℝ)) =
      (((Ioc ⌊Y⌋₊ ⌊2*Y⌋₊).filter (fun m => H w m=v)).card : ℝ) := by
  unfold phaseDyadicAtomCount
  convert phasePartitionCount (Ioc ⌊Y⌋₊ ⌊2*Y⌋₊) (fun m => H w m=v) hg using 1
  · apply sum_congr rfl
    intro b hb
    apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
    ext m
    simp
  · apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
    ext m
    simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the unrestricted dyadic law is exactly the equal mixture of the actual
phase laws. -/
theorem unrestrictedAtomDyadicLimitOfPhases (w : ℕ → ℕ) {g : ℕ} (hg : 0<g)
    (v : ℕ) (target : Fin g → ℝ)
    (hphase : ∀ b : Fin g,
      Tendsto (fun Y : ℝ => (g : ℝ)/Y*(phaseDyadicAtomCount w g b v Y : ℝ))
        atTop (𝓝 (target b))) :
    Tendsto (fun Y : ℝ =>
      (((Ioc ⌊Y⌋₊ ⌊2*Y⌋₊).filter (fun m => H w m=v)).card : ℝ)/Y)
      atTop (𝓝 ((∑ b : Fin g, target b)/(g : ℝ))) := by
  have hgR : (g : ℝ)≠0 := by exact_mod_cast hg.ne'
  have h := (tendsto_finsetSum (univ : Finset (Fin g)) (fun b _ => hphase b)).div_const (g : ℝ)
  apply h.congr'
  filter_upwards [] with Y
  rw [←mul_sum,phaseDyadicAtomCountSum w hg v Y]
  field_simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the unrestricted natural-prefix law is the same equal Poisson mixture. -/
theorem unrestrictedAtomNaturalLimitOfPhases (w : ℕ → ℕ) {g : ℕ} (hg : 0<g)
    (v : ℕ) (target : Fin g → ℝ)
    (hphase : ∀ b : Fin g,
      Tendsto (fun Y : ℝ => (g : ℝ)/Y*(phaseDyadicAtomCount w g b v Y : ℝ))
        atTop (𝓝 (target b))) :
    Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m => H w m=v))
      atTop (𝓝 ((∑ b : Fin g, target b)/(g : ℝ))) := by
  apply LambertDigits.Correlation.Natural.natFrequencyReal_tendsto_of_dyadic
  apply (unrestrictedAtomDyadicLimitOfPhases w hg v target hphase).congr'
  filter_upwards [] with Y
  unfold dyadicCount
  congr 1
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
  ext m
  simp

end LambertDigits.Additive
#print axioms LambertDigits.Additive.phaseAtomDyadicLimitOfTruncations
#print axioms LambertDigits.Additive.phaseAtomPrefixLimitOfDyadic
#print axioms LambertDigits.Additive.unrestrictedAtomNaturalLimitOfPhases
