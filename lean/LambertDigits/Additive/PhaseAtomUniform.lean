import LambertDigits.Additive.ConstantPrimeLaws
import LambertDigits.Additive.UniformAtoms

/-! # A common threshold for all multiplicities in every fixed phase -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators Topology NNReal
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the limiting conditional Poisson masses form a probability law,
including a phase whose intensity is zero. -/
theorem phasePoissonAtomHasSum {w : ℕ → ℕ} (hw : additive w)
    {g : ℕ} (hg : 0<g) (hs : Summable (primeResidueErrorWeight w g)) (b : Fin g) :
    HasSum (phasePoissonAtom w g b) 1 := by
  have hr : 0≤(g : ℝ)*shiftResidueDensity w g b :=
    mul_nonneg (Nat.cast_nonneg _) (shiftResidueDensityBounds hw hg hs b).1
  exact ProbabilityTheory.hasSum_one_poissonMeasure (⟨_,hr⟩ : ℝ≥0)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
disjoint original multiplicity atoms have total mass at most the
literal output-phase count in the same finite sample. -/
theorem phaseAtomSumLeClassCount (w : ℕ → ℕ) (g : ℕ) (b : Fin g)
    (S T : Finset ℕ) :
    (∑ v∈T, ((S.filter (fun m => m%g=b.val ∧ H w m=v)).card : ℝ)) ≤
      ((S.filter (fun m => m%g=b.val)).card : ℝ) := by
  have h := finiteCountAtomMass (S.filter (fun m => m%g=b.val)) T (H w)
  simpa only [filter_filter] using h

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
all dyadic multiplicity atoms in one actual phase use a common
threshold independent of the multiplicity. -/
theorem phaseDyadicAtomsUniformOfPointwise (w : ℕ → ℕ) {g : ℕ} (hg : 0<g)
    (b : Fin g) (p : ℕ → ℝ) (hp0 : ∀ v, 0≤p v) (hp : HasSum p 1)
    (hpoint : ∀ v : ℕ,
      Tendsto (fun Y : ℝ => (g : ℝ)/Y*(phaseDyadicAtomCount w g b v Y : ℝ))
        atTop (𝓝 (p v))) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ v : ℕ,
      |(g : ℝ)/Y*(phaseDyadicAtomCount w g b v Y : ℝ)-p v|<ε := by
  apply uniformAtomsOfPointwise
    (fun Y v => (g : ℝ)/Y*(phaseDyadicAtomCount w g b v Y : ℝ))
    (fun Y => (g : ℝ)*dyadicMean (phaseOutputTest (fun _ => 1) g b) Y) p
    hp0 hp _ _ (phaseDyadicOneTendsto hg b) hpoint ε hε
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY v
    positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY T
    have h := mul_le_mul_of_nonneg_left
      (phaseAtomSumLeClassCount w g b (Ioc ⌊Y⌋₊ ⌊2*Y⌋₊) T)
      (show 0≤(g : ℝ)/Y by positivity)
    simp only [mul_sum] at h
    have hc : initialClass Y g b.val=
        (Ioc ⌊Y⌋₊ ⌊2*Y⌋₊).filter (fun m => m%g=b.val) := by
      ext m
      simp [initialClass,sample,Nat.ModEq,Nat.mod_eq_of_lt b.isLt]
    unfold phaseDyadicAtomCount
    refine h.trans_eq ?_
    rw [phaseDyadicOneEqClass,hc]
    ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the closed original constant-prime dyadic laws have one threshold for
all k and every phase, with no truncation or moment assumption. -/
theorem constantPrimeDyadicAtomsUniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {w : ℕ → ℕ} (hw : additive w) {c : ℕ} (hc : 0<c)
    (hprime : ∀ p : ℕ, p.Prime → w p=c) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ b : Fin c, ∀ v : ℕ,
      |(c : ℝ)/Y*(phaseDyadicAtomCount w c b v Y : ℝ)-phasePoissonAtom w c b v|<ε := by
  have hs : Summable (primeResidueErrorWeight w c) := by
    rw [constantPrimeResidueErrorZero w c hprime]
    exact summable_zero
  apply Filter.eventually_all.mpr
  intro b
  have hr : 0≤(c : ℝ)*shiftResidueDensity w c b :=
    mul_nonneg (Nat.cast_nonneg _) (shiftResidueDensityBounds hw hc hs b).1
  apply phaseDyadicAtomsUniformOfPointwise w hc b (phasePoissonAtom w c b)
    (fun v => by unfold phasePoissonAtom poissonAtomValue; positivity)
    (phasePoissonAtomHasSum hw hc hs b)
    (fun v => constantPrimeDyadicPhaseAtoms hAS hw hc hprime b v) ε hε

end LambertDigits.Additive
#print axioms LambertDigits.Additive.constantPrimeDyadicAtomsUniform
