import LambertDigits.Additive.ConstantPrimeArcLow
import LambertDigits.Additive.ArcCollisionBoundary
import LambertDigits.Additive.PhaseConstants

/-! # The complete constant-prime collision limit at every real source scale -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.Additive.Model
open scoped Classical Topology BigOperators
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), all c frequency
arcs, the exact periodic source rest and the true source boundaries give
the sharp collision limit uniformly throughout every square-root window. -/
theorem constantPrimeCollisionUniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {w : ℕ → ℕ} {c : ℕ} (hc : 0 < c) (P k : ℕ) (hk : 1 ≤ k)
    (hprime : ∀ p : ℕ, p.Prime → w p = c) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, sqrt X ≤ u → u ≤ X →
      |C_f (primePreservingTruncation w P k) u -
        (c : ℝ)/2 * ∑ b : Fin c,
          (shiftResidueDensity (primePreservingTruncation w P k) c b)^2| ≤ ε := by
  let f := primePreservingTruncation w P k
  let B := primePreservingBound w c P k
  have hf : additive f := primePreservingTruncationAdditive w P k
  have hB : 1 ≤ B := (primePreservingBoundLower w c P k).1
  have hbound : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ B*v :=
    primePreservingTruncationLinearBound w c P k (fun p hp => (hprime p hp).le)
  have hfp : ∀ p : ℕ, p.Prime → f p=c := by
    intro p hp
    exact (primePreservingTruncationPrime w P hk hp).trans (hprime p hp)
  let target : ℝ := (c : ℝ)/2 * ∑ b : Fin c, (shiftResidueDensity f c b)^2
  have htarget : (target : ℂ) =
      ((c : ℂ)*∑ b : Fin c, (shiftResidueDensity f c b : ℂ)^2)/2 := by
    dsimp only [target]
    push_cast
    ring
  filter_upwards [constantPrimeArcLowUniform hc P k hprime (ε/3) (by positivity),
    constantPrimeHighFrequencyUniform hAS (ε/3) (by positivity),
    arcCollisionBoundaryUniform hf B hB hbound (ε/3) (by positivity),
    L₀_tendsto.eventually_ge_atTop 4, eventually_ge_atTop (1 : ℝ)]
      with X hlow hhigh hboundary hL hX
  intro u hu huX
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one ((one_le_sqrt.mpr hX).trans hu)
  have herror := arcCollisionErrorBound f hc hL hu0 target
  have hlo := hlow u ⟨hu,huX⟩
  change ‖arcLowContribution f c X u-
    ((c : ℂ)*∑ b : Fin c, (shiftResidueDensity f c b : ℂ)^2)/2‖ ≤ ε/3 at hlo
  rw [←htarget] at hlo
  have hhi := hhigh c hc f hf hfp u hu huX
  have hb := hboundary u hu huX
  change |C_f f u-target| ≤ ε
  linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual
unordered source collision mean of the fixed prime-preserving cut tends
to `(c/2)*sum(pi_b^2)` through all real scales, without model assumptions. -/
theorem constantPrimeCollisionTendsto (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {w : ℕ → ℕ} {c : ℕ} (hc : 0 < c) (P k : ℕ) (hk : 1 ≤ k)
    (hprime : ∀ p : ℕ, p.Prime → w p = c) :
    Tendsto (C_f (primePreservingTruncation w P k)) atTop
      (𝓝 ((c : ℝ)/2 * ∑ b : Fin c,
        (shiftResidueDensity (primePreservingTruncation w P k) c b)^2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [constantPrimeCollisionUniform hAS hc P k hk hprime (ε/2) (by positivity),
    eventually_ge_atTop (1 : ℝ)] with u h hu
  have hsmall := h u (sqrt_le_self_iff.mpr (Or.inr hu)) le_rfl
  simpa only [Real.dist_eq] using hsmall.trans_lt (half_lt_self hε)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the same
all-scale collision limit in the named ordered-constant normalization. -/
theorem constantPrimeCollisionConstantTendsto (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {w : ℕ → ℕ} {c : ℕ} (hc : 0 < c) (P k : ℕ) (hk : 1 ≤ k)
    (hprime : ∀ p : ℕ, p.Prime → w p = c) :
    Tendsto (C_f (primePreservingTruncation w P k)) atTop
      (𝓝 (phaseCollisionConstant (primePreservingTruncation w P k) c/2)) := by
  convert constantPrimeCollisionTendsto hAS hc P k hk hprime using 1
  congr 1
  unfold phaseCollisionConstant
  ring

end LambertDigits.Additive

#print axioms LambertDigits.Additive.constantPrimeCollisionUniform
#print axioms LambertDigits.Additive.constantPrimeCollisionTendsto
#print axioms LambertDigits.Additive.constantPrimeCollisionConstantTendsto
