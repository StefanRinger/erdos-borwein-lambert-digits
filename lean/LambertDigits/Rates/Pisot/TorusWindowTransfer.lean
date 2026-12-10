import LambertDigits.Rates.Pisot.TorusWindowHaar
import LambertDigits.Rates.Pisot.EmpiricalWords
import LambertDigits.Rates.Parry.ComplexTests

/-! Exact finite transfer from actual greedy word variation to actual Haar test means. -/
noncomputable section
open Filter Finset Set Real MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Parry LambertDigits.Probability LambertDigits.Averages LambertDigits.Rates.Parry
open scoped Classical NNReal
namespace LambertDigits.Rates.Pisot
set_option backward.isDefEq.respectTransparency false
variable {β x : ℝ}

/-- The expected bounded window observation changes by at most twice the
actual finite word-law variation. -/
theorem dyadic_torusWindow_test_variation (hβ : IsPisot β) (R r : ℕ)
    {Y : ℝ} (hY : 1≤Y) (F : UnitAddTorus (Fin (pisotDegree β))→ℂ)
    (hF : ∀ z,‖F z‖≤1) :
    ‖(dyadicSample Y hY).complexMean
      (fun m=>F (finiteTorusWindow β R r (finiteGreedyWord β (R+r) m x)))-
      torusWindowReference hβ R r F‖≤
      2*finiteTV (dyadicGreedyLaw β x (R+r) Y hY).mass (parryWordLaw hβ (R+r)).mass := by
  rw [Sample.complexMean_eq_sum_law (dyadicSample Y hY)
    (fun m=>finiteGreedyWord β (R+r) m x) (fun w=>F (finiteTorusWindow β R r w))]
  have hh:=finiteTV_complex_test (dyadicGreedyLaw β x (R+r) Y hY).mass
    (parryWordLaw hβ (R+r)).mass (fun w=>F (finiteTorusWindow β R r w)) (fun w=>hF _)
  simpa only [torusWindowReference,dyadicGreedyLaw,sampleLaw,mul_comm] using hh

/-- In its finite quantitative form: the actual
Pisot orbit is tested against Haar, and the sole distribution error is the
literal total variation of actual greedy windows against Parry's law. -/
theorem exists_dyadic_torus_window_bound (hβ : IsPisot β) (hq : 2≤pisotDegree β) :
    ∃ C : ℝ,0<C ∧ ∃ ρ : ℝ,0<ρ ∧ ρ<1 ∧
      ∀ x : ℝ,x∈Ico (0:ℝ) 1 → ∀ R r : ℕ,∀ Y : ℝ,∀ hY:2≤Y,
      ∀ F : C(UnitAddTorus (Fin (pisotDegree β)),ℂ),∀ L:ℝ≥0,
        LipschitzWith L F → (∀ z,‖F z‖≤1) →
        ‖(dyadicSample Y (by linarith)).complexMean
            (fun m=>F (torusPowerOrbit β x (pisotDegree β) m))-
          ∫ z,F z ∂jointTorusHaar (Fin (pisotDegree β))‖≤
          4*(R:ℝ)/Y+2*(L:ℝ)*(C*ρ^R+‖powerVector (pisotDegree β) β‖/β^r)+
            2*finiteTV (dyadicGreedyLaw β x (R+r) Y (by linarith)).mass
              (parryWordLaw hβ (R+r)).mass := by
  obtain ⟨C,hC,ρ,hρ,hρ1,hw,href⟩:=exists_torusWindow_constants hβ hq
  refine ⟨C,hC,ρ,hρ,hρ1,?_⟩
  intro x hx R r Y hY F L hLip hF
  let S:=dyadicSample Y (by linarith : 1≤Y)
  let A:=S.complexMean (fun m=>F (torusPowerOrbit β x (pisotDegree β) m))
  let A':=S.complexMean (fun m=>F (torusPowerOrbit β x (pisotDegree β) (m+R)))
  let W:=S.complexMean (fun m=>F (finiteTorusWindow β R r (finiteGreedyWord β (R+r) m x)))
  let H:=∫ z,F z ∂jointTorusHaar (Fin (pisotDegree β))
  let V:=torusWindowReference hβ R r F
  let ε:=C*ρ^R+‖powerVector (pisotDegree β) β‖/β^r
  have hAA : ‖A-A'‖≤4*(R:ℝ)/Y := by
    rw [norm_sub_rev]
    exact dyadic_complexMean_shift hY _ (fun m=>hF _) R
  have hAW : ‖A'-W‖≤(L:ℝ)*ε := by
    apply S.norm_complexMean_sub_le
    intro m hm
    have hb:=hLip.dist_le_mul (torusPowerOrbit β x (pisotDegree β) (m+R))
      (finiteTorusWindow β R r (finiteGreedyWord β (R+r) m x))
    rw [dist_eq_norm] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (hw x hx m R r) L.coe_nonneg)
  have hWV : ‖W-V‖≤2*finiteTV (dyadicGreedyLaw β x (R+r) Y (by linarith)).mass
      (parryWordLaw hβ (R+r)).mass := dyadic_torusWindow_test_variation hβ R r (by linarith) F hF
  have hVH : ‖V-H‖≤(L:ℝ)*ε := href R r F L hLip
  have htri1:=dist_triangle A A' H
  have htri2:=dist_triangle A' W H
  have htri3:=dist_triangle W V H
  simp only [dist_eq_norm] at htri1 htri2 htri3
  change ‖A-H‖≤_
  dsimp only [ε] at hAW hVH
  linarith

#print axioms exists_dyadic_torus_window_bound
end LambertDigits.Rates.Pisot
