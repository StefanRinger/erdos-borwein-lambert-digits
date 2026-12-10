import LambertDigits.Rates.Pisot.TorusScalarReal
import LambertDigits.Rates.Pisot.TorusPrefixTransfer

/-! # The genuine normalized companion torus rate on ordinary prefixes -/
noncomputable section
open Filter Finset Real Set MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Parry LambertDigits.Normality.Divergence LambertDigits.Probability LambertDigits.Averages
open scoped Classical Topology NNReal
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Rates.Pisot
variable {a : ℕ} {β : ℝ}

/-- Optimized companion conclusion with the
literal five-over-square-root endpoint cost on ordinary prefixes. -/
theorem normalized_torus_lipschitz_rate_prefix (d : MStarDataDiv a) (hβ : IsPisot β)
    (hq : 2≤pisotDegree β) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ F : C(UnitAddTorus (Fin (pisotDegree β)),ℂ),∀ L:ℝ≥0,
        LipschitzWith L F → (∀ z,‖F z‖≤1) →
        ‖(∑m∈range N,F (torusPowerOrbit β (normalizedValue β (betaSeries β d.coeff))
              (pisotDegree β) m))/(N:ℂ)-
          ∫ z,F z ∂jointTorusHaar (Fin (pisotDegree β))‖≤
          C*((L:ℝ)/prefixNu d.P₀ N+pisotWordRate (prefixNu d.P₀ N))+5/sqrt N := by
  obtain ⟨C,hC,hreal⟩:=normalized_torus_lipschitz_rate_real d hβ hq
  let ι:={t:C(UnitAddTorus (Fin (pisotDegree β)),ℂ)×ℝ≥0 //
    LipschitzWith t.2 t.1 ∧ ∀z,‖t.1 z‖≤1}
  let f (i:ι) (m:ℕ):=i.1.1 (torusPowerOrbit β (normalizedValue β (betaSeries β d.coeff))
    (pisotDegree β) m)
  let reference (i:ι):=∫z,i.1.1 z ∂jointTorusHaar (Fin (pisotDegree β))
  let lip (i:ι):ℝ:=i.1.2
  have hfamily : ∀ᶠ Y:ℝ in atTop,∀hY:2≤Y,∀i:ι,
      ‖(dyadicSample Y (by linarith)).complexMean (f i)-reference i‖≤
      C*(lip i/log (activeMass d.P₀ Y)+pisotWordRate (log (activeMass d.P₀ Y))) := by
    filter_upwards [hreal] with Y hY hy i
    exact hY hy i.1.1 i.1.2 i.2.1 i.2.2
  have hprefix:=prefix_complex_torus_rate_of_real f reference lip (fun i n=>i.2.2 _)
    (fun i=>haar_complex_reference_norm_le_one i.1.1 i.2.2)
    (fun i=>i.1.2.coe_nonneg) d.active_divergence hC.le hfamily
  refine ⟨C,hC,?_⟩
  filter_upwards [hprefix] with N hN F L hLip hF
  exact hN ⟨(F,L),hLip,hF⟩

end LambertDigits.Rates.Pisot
#print axioms LambertDigits.Rates.Pisot.normalized_torus_lipschitz_rate_prefix
