import LambertDigits.Additive.NonlinearCentralLanding
import LambertDigits.Additive.ColoredPoissonTail

/-! # A genuine simultaneous Poisson cap for the nonlinear central landings -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive.Nonlinear

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the actual bad event is a large coordinate of the one complete coupled
Poisson vector; it makes no assertion about independent arithmetic rests. -/
def poissonFailure (alpha Y : ℝ)
    (nz : ℕ×(Offset (offsets alpha Y)×Fin 2→ℕ)) : Prop :=
  ∃t : Offset (offsets alpha Y),⌈6*scale Y⌉₊<collapseColors 1 (offsets alpha Y) nz.2 t

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the genuine complete-vector exception pays only its actual finite number
of Poisson coordinates. -/
def poissonFailureRate (alpha Y : ℝ) : ℝ :=
  ((offsets alpha Y).card : ℝ)*Real.exp (-scale Y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
outside the complete-vector bad event every true offset obeys the scalar cap. -/
theorem poissonCapAtOffset {alpha Y : ℝ}
    {nz : ℕ×(Offset (offsets alpha Y)×Fin 2→ℕ)}
    (hgood : ¬poissonFailure alpha Y nz) (t : Offset (offsets alpha Y)) :
    collapseColors 1 (offsets alpha Y) nz.2 t≤⌈6*scale Y⌉₊ :=
  le_of_not_gt (fun h => hgood ⟨t,h⟩)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the unconditioned complete coupling gives the actual simultaneous tail
bound uniformly in its original initial class. -/
theorem poissonFailureMassEventually (alpha : ℝ) :
    ∀ᶠ Y : ℝ in atTop,∀ K : Couplings alpha Y,∀a : Fin (PaperParameter.Q Y),
      (K a).law.eventMass (poissonFailure alpha Y)≤poissonFailureRate alpha Y := by
  filter_upwards [atomParametersEventually] with Y hmu K a
  calc
    _ ≤ ∑t : Offset (offsets alpha Y),(K a).law.eventMass
        (fun nz => ⌈6*scale Y⌉₊<collapseColors 1 (offsets alpha Y) nz.2 t) :=
      DiscreteDistribution.event_mass_exists_le_sum _ _
    _ ≤ ∑_t : Offset (offsets alpha Y),Real.exp (-scale Y) := by
      apply sum_le_sum
      intro t ht
      apply coloredPoissonTailExpBound omega 1 (by norm_num)
        (offsets alpha Y) (PaperParameter.meanPrimes Y) (windowColorBound Y)
        (K a) t ⌈6*scale Y⌉₊ hmu.2.2.1
      simpa only [Nat.div_one] using Nat.le_ceil (6*scale Y)
    _ = _ := by simp [poissonFailureRate]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the actual simultaneous Poisson exception vanishes on all real scales,
because the candidate count is at most lambda cubed. -/
theorem poissonFailureRateTendsto {alpha : ℝ} (ha : 0<alpha) (ha3 : alpha<3) :
    Tendsto (poissonFailureRate alpha) atTop (𝓝 0) := by
  apply squeeze_zero'
  · exact Eventually.of_forall (fun Y => mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
  · filter_upwards [offsetsCardBound ha ha3] with Y hY
    exact mul_le_mul_of_nonneg_right hY (Real.exp_pos _).le
  · exact (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp scaleTendsto

end LambertDigits.Additive.Nonlinear
#print axioms LambertDigits.Additive.Nonlinear.poissonFailureMassEventually
#print axioms LambertDigits.Additive.Nonlinear.poissonFailureRateTendsto
