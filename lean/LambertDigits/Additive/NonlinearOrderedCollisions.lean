import LambertDigits.Additive.NonlinearModelCollision
import LambertDigits.Additive.NonlinearCollisionIncrement
import LambertDigits.Additive.NonlinearIntensity
import LambertDigits.Additive.CollisionTelescoping

/-! # Correlation-free original ordered collisions for floor powers of omega -/
noncomputable section
open Filter Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical Topology
namespace LambertDigits.Additive
namespace Nonlinear

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the genuine
nonlinear field has normalized ordered pair moment at least one minus
an arbitrarily small error, uniformly in its actual common coupling. -/
theorem fieldPairLowerEventually {alpha η : ℝ} (ha : 1/2<alpha) (ha3 : alpha<3)
    (hη : 0<η) (hηhalf : η≤1/2) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ Y : ℝ in atTop,∀K : Couplings alpha Y,
      1-ε≤(field alpha η Y K).Ptwo/cellCount alpha η Y := by
  obtain ⟨δ,hδ,hkernel⟩ := fieldCollisionEventually ha ha3 hη hηhalf ε hε
  filter_upwards [hkernel,fieldIntensityEventually (by linarith : 0<alpha)
    ha3 hη hηhalf δ hδ] with Y hk hb K
  apply hk K
  have h := (abs_le.mp (hb K)).1
  linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every
actual geometric source increment has ordered collision coefficient one.
All field, coupling and source errors have been discharged without AS. -/
theorem orderedCollisionIncrementLower {alpha η : ℝ} (ha : 1/2<alpha)
    (ha3 : alpha<3) (hη : 0<η) (hηhalf : η<1/2) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ Y : ℝ in atTop,
      1-ε≤Active.collisionIncrement (powerOmegaShift alpha) η Y/Y := by
  have ha0 : 0<alpha := by linarith
  have hη1 : η≤1 := by linarith
  have hmain : ∀ᶠ Y : ℝ in atTop,
      1-ε/2≤orderedCollisionTransferFactor alpha η Y*
        (Active.collisionIncrement (powerOmegaShift alpha) η Y/Y)+
          orderedCollisionTransferError alpha η Y := by
    filter_upwards [fieldPairLowerEventually ha ha3 hη hηhalf.le (ε/2) (by positivity),
      fieldPairLeIncrementEventually ha0 ha3 hη hηhalf,
      couplingExistsEventually ha0 ha3] with Y hl hu hK
    let K := Classical.choice hK
    exact (hl K).trans (hu K)
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ)-ε/2)).sub
    (orderedCollisionTransferErrorTendsto ha0 ha3 hη hη1)).div
    (orderedCollisionTransferFactorTendsto ha0 ha3 hη hη1) (by norm_num : (1 : ℝ)≠0)
  simp only [sub_zero,div_one] at hlim
  filter_upwards [hmain,hlim.eventually_const_lt (by linarith : (1 : ℝ)-ε<1-ε/2),
    (orderedCollisionTransferFactorTendsto ha0 ha3 hη hη1).eventually
      (lt_mem_nhds (by norm_num : (0 : ℝ)<1))] with Y hm hc hF
  apply hc.le.trans
  apply (div_le_iff₀ hF).mpr
  linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the proved
actual source increments telescope to the full all-scale cumulative
ordered collision lower bound, with no correlation hypothesis. -/
theorem orderedCollisionCumulativeLower {alpha : ℝ} (ha : 1/2<alpha)
    (ha3 : alpha<3) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop,
      (1-ε)*X≤cumulativeOrderedPairs (powerOmegaShift alpha) X := by
  apply CollisionTelescoping.cumulativeLowerBoundEventually
    (cumulativeOrderedPairs (powerOmegaShift alpha)) 1
    (Eventually.of_forall (fun X => Nat.cast_nonneg _)) _ ε hε
  intro η hη hηquarter δ hδ
  filter_upwards [orderedCollisionIncrementLower ha ha3 (η := η/2)
    (by positivity) (by linarith) δ hδ,eventually_gt_atTop (0 : ℝ)] with Y hY hYpos
  have h := (le_div_iff₀ hYpos).mp hY
  have he : Active.collisionOuterScale (η/2) Y=Y/((1-η)/2) := by
    unfold Active.collisionOuterScale
    field_simp
  simpa only [Active.collisionIncrement,he] using h

end Nonlinear

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
ordered source collision count of floor(omega^alpha) has the asserted
natural all-scale lower coefficient one, independently of Theorem AS. -/
theorem powerOrderedCollisionsLower {alpha : ℝ} (ha : 1/2<alpha) (ha3 : alpha<3)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop,(1-ε)*X≤(G (powerOmegaShift alpha) ⌊X⌋₊ : ℝ) := by
  exact Nonlinear.orderedCollisionCumulativeLower ha ha3 ε hε

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), an explicit
real threshold form of the original cumulative ordered collision bound. -/
theorem powerOrderedCollisionsLowerThreshold {alpha : ℝ}
    (ha : 1/2<alpha) (ha3 : alpha<3) (ε : ℝ) (hε : 0<ε) :
    ∃ X₀ : ℝ,1≤X₀ ∧ ∀X : ℝ,X₀≤X →
      (1-ε)*X≤(G (powerOmegaShift alpha) ⌊X⌋₊ : ℝ) := by
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp (powerOrderedCollisionsLower ha ha3 ε hε)
  exact ⟨max 1 X₀,le_max_left _ _,fun X hX => hX₀ X ((le_max_right _ _).trans hX)⟩

end LambertDigits.Additive

#print axioms LambertDigits.Additive.powerOrderedCollisionsLower
#print axioms LambertDigits.Additive.powerOrderedCollisionsLowerThreshold
