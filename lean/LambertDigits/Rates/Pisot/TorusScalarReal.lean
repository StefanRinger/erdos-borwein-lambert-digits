import LambertDigits.Rates.Pisot.TorusScalarRate
import LambertDigits.Rates.Pisot.TorusRealTransfer

/-! # The genuine normalized companion torus rate at real scales -/
noncomputable section
open Filter Real Set MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Parry LambertDigits.Normality.Divergence LambertDigits.Probability LambertDigits.Averages
open scoped Classical Topology NNReal
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Rates.Pisot
variable {a : ℕ} {β : ℝ}

/-- Bounded continuous test functions have Haar reference norm at most one. -/
theorem haar_complex_reference_norm_le_one {q : ℕ}
    (F : C(UnitAddTorus (Fin q),ℂ)) (hF : ∀z,‖F z‖≤1) :
    ‖∫z,F z ∂jointTorusHaar (Fin q)‖≤1 := by
  simpa using norm_integral_le_of_norm_le_const
    (μ:=jointTorusHaar (Fin q)) (Filter.Eventually.of_forall hF)

/-- Optimized companion conclusion at every
real dyadic scale, uniformly over the entire bounded Lipschitz family. -/
theorem normalized_torus_lipschitz_rate_real (d : MStarDataDiv a) (hβ : IsPisot β)
    (hq : 2≤pisotDegree β) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ Y : ℝ in atTop,∀hY:2≤Y,
      ∀ F : C(UnitAddTorus (Fin (pisotDegree β)),ℂ),∀ L:ℝ≥0,
        LipschitzWith L F → (∀ z,‖F z‖≤1) →
        ‖(dyadicSample Y (by linarith)).complexMean
            (fun m=>F (torusPowerOrbit β (normalizedValue β (betaSeries β d.coeff))
              (pisotDegree β) m))-
          ∫ z,F z ∂jointTorusHaar (Fin (pisotDegree β))‖≤
          C*((L:ℝ)/activeNu d Y+pisotWordRate (activeNu d Y)) := by
  obtain ⟨C,hC,hnat⟩:=normalized_torus_lipschitz_rate_nat d hβ hq
  let ι:={t:C(UnitAddTorus (Fin (pisotDegree β)),ℂ)×ℝ≥0 //
    LipschitzWith t.2 t.1 ∧ ∀z,‖t.1 z‖≤1}
  let f (i:ι) (m:ℕ):=i.1.1 (torusPowerOrbit β (normalizedValue β (betaSeries β d.coeff))
    (pisotDegree β) m)
  let reference (i:ι):=∫z,i.1.1 z ∂jointTorusHaar (Fin (pisotDegree β))
  let lip (i:ι):ℝ:=i.1.2
  have hfamily : ∀ᶠ Y:ℕ in atTop,∀hY:2≤(Y:ℝ),∀i:ι,
      ‖(dyadicSample Y (by linarith)).complexMean (f i)-reference i‖≤
      C*(lip i/log (activeMass d.P₀ Y)+pisotWordRate (log (activeMass d.P₀ Y))) := by
    filter_upwards [hnat] with Y hY hy i
    exact hY hy i.1.1 i.1.2 i.2.1 i.2.2
  have hreal:=real_complex_torus_rate_of_nat f reference lip (fun i n=>i.2.2 _)
    (fun i=>i.1.2.coe_nonneg) d.active_divergence hfamily
  refine ⟨C+4,by linarith,?_⟩
  filter_upwards [hreal] with Y hY hy F L hLip hF
  exact hY hy ⟨(F,L),hLip,hF⟩

end LambertDigits.Rates.Pisot
#print axioms LambertDigits.Rates.Pisot.normalized_torus_lipschitz_rate_real
