import LambertDigits.PisotRate
import LambertDigits.Rates.Pisot.TorusScalarPrefix

/-! # Optimized Haar-test rate for the normalized scalar companion orbit

The companion-orbit specialization with optimized parameters. It does
not assert the reduction from an arbitrary integral Pisot matrix and
starting vector. The algorithmic common-threshold assertion is not included.
-/
noncomputable section
open Filter MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Probability LambertDigits.Averages
open scoped Classical Topology NNReal
namespace LambertDigits

/-- The actual normalized scalar power orbit on the
companion torus, with the original absolute-value/radix convention. -/
abbrev normalizedPisotPowerOrbit (β x : ℝ) (m : ℕ) :=
  LambertDigits.Pisot.Geometry.torusPowerOrbit β (LambertDigits.Pisot.Geometry.normalizedValue β x) (LambertDigits.Pisot.Geometry.pisotDegree β) m

/-- Optimized companion specialization. The
actual dyadic orbit average converges to Haar with one constant and one
threshold for all unit-bounded Lipschitz tests. -/
theorem quantitative_pisot_companion_orbit_rate {a : ℕ} {β : ℝ}
    (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hq : 2≤LambertDigits.Pisot.Geometry.pisotDegree β)
    (d : rateCoefficientData a) {g : ℕ→ℤ}
    (hg : ∀n:ℕ,0<n→g n=d.coeff n) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ Y : ℝ in atTop,∀hY:2≤Y,
      ∀ F : C(UnitAddTorus (Fin (LambertDigits.Pisot.Geometry.pisotDegree β)),ℂ),∀ L:ℝ≥0,
        LipschitzWith L F → (∀z,‖F z‖≤1) →
        ‖(dyadicSample Y (by linarith)).complexMean
            (fun m=>F (normalizedPisotPowerOrbit β (LambertDigits.Pisot.Geometry.betaSeries β g) m))-
          ∫z,F z ∂jointTorusHaar (Fin (LambertDigits.Pisot.Geometry.pisotDegree β))‖≤
          C*((L:ℝ)/Real.log (rateActiveMass d Y)+
            optimizedPisotWordRate (Real.log (rateActiveMass d Y))) := by
  have he : LambertDigits.Pisot.Geometry.betaSeries β g=LambertDigits.Pisot.Geometry.betaSeries β d.coeff := by
    unfold LambertDigits.Pisot.Geometry.betaSeries
    apply tsum_congr
    intro n
    rw [hg n n.pos]
  obtain ⟨C,hC,hbound⟩:=LambertDigits.Rates.Pisot.normalized_torus_lipschitz_rate_real d hβ hq
  refine ⟨C,hC,?_⟩
  simpa only [normalizedPisotPowerOrbit,he,LambertDigits.Rates.activeNu,rateActiveMass] using hbound

/-- Optimized companion specialization on
ordinary prefixes, with the literal endpoint remainder `5/sqrt N`. -/
theorem quantitative_pisot_companion_orbit_prefix_rate {a : ℕ} {β : ℝ}
    (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hq : 2≤LambertDigits.Pisot.Geometry.pisotDegree β)
    (d : rateCoefficientData a) {g : ℕ→ℤ}
    (hg : ∀n:ℕ,0<n→g n=d.coeff n) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ F : C(UnitAddTorus (Fin (LambertDigits.Pisot.Geometry.pisotDegree β)),ℂ),∀ L:ℝ≥0,
        LipschitzWith L F → (∀z,‖F z‖≤1) →
        ‖(∑m∈Finset.range N,F (normalizedPisotPowerOrbit β (LambertDigits.Pisot.Geometry.betaSeries β g) m))/(N:ℂ)-
          ∫z,F z ∂jointTorusHaar (Fin (LambertDigits.Pisot.Geometry.pisotDegree β))‖≤
          C*((L:ℝ)/Real.log (rateActiveMass d N-1)+
            optimizedPisotWordRate (Real.log (rateActiveMass d N-1)))+5/Real.sqrt N := by
  have he : LambertDigits.Pisot.Geometry.betaSeries β g=LambertDigits.Pisot.Geometry.betaSeries β d.coeff := by
    unfold LambertDigits.Pisot.Geometry.betaSeries
    apply tsum_congr
    intro n
    rw [hg n n.pos]
  obtain ⟨C,hC,hbound⟩:=LambertDigits.Rates.Pisot.normalized_torus_lipschitz_rate_prefix d hβ hq
  refine ⟨C,hC,?_⟩
  simpa only [normalizedPisotPowerOrbit,he,LambertDigits.Rates.prefixNu,rateActiveMass] using hbound

end LambertDigits
#print axioms LambertDigits.quantitative_pisot_companion_orbit_rate

#print axioms LambertDigits.quantitative_pisot_companion_orbit_prefix_rate
