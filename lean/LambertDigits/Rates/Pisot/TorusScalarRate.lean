import LambertDigits.Rates.Pisot.TorusRateScales
import LambertDigits.Rates.Pisot.TorusWindowTransfer

/-! # The corrected Lipschitz rate for the actual normalized companion orbit -/
noncomputable section
open Filter Real Set MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Parry LambertDigits.Normality.Divergence LambertDigits.Probability LambertDigits.Averages
open LambertDigits.Rates.Arithmetic
open scoped Classical Topology NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace LambertDigits.Rates.Pisot
variable {a : ℕ} {β : ℝ}

/-- Optimized form, for the actual
normalized scalar series in its companion power orbit. Constants and the
threshold are uniform over all unit-bounded Lipschitz test functions. -/
theorem normalized_torus_lipschitz_rate_nat (d : MStarDataDiv a) (hβ : IsPisot β)
    (hq : 2≤pisotDegree β) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ Y : ℕ in atTop,∀hY:2≤(Y:ℝ),
      ∀ F : C(UnitAddTorus (Fin (pisotDegree β)),ℂ),∀ L:ℝ≥0,
        LipschitzWith L F → (∀ z,‖F z‖≤1) →
        ‖(dyadicSample Y (by linarith)).complexMean
            (fun m=>F (torusPowerOrbit β (normalizedValue β (betaSeries β d.coeff))
              (pisotDegree β) m))-
          ∫ z,F z ∂jointTorusHaar (Fin (pisotDegree β))‖≤
          C*((L:ℝ)/nu d Y+pisotWordRate (nu d Y)) := by
  obtain ⟨Cw,hCw,ρ,hρ,hρ1,hwindow⟩:=exists_dyadic_torus_window_bound hβ hq
  obtain ⟨K,hK,hKβ,hKρ⟩:=exists_torus_cutoff_constant hβ.1 hρ hρ1
  obtain ⟨CTV,hCTV,htv⟩:=normalized_cutoff_tv_rate_nat d hβ hq
    (K:=2*K+2) (by linarith)
  let C:=max (4+2*CTV) (2*(Cw+‖powerVector (pisotDegree β) β‖))
  have hC : 0<C := lt_of_lt_of_le (by linarith : 0<4+2*CTV) (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  filter_upwards [htv,(nu_tendsto d).eventually_ge_atTop (exp 1),
    torus_cutoff_le_ell_eventually d hK,retained_boundary_le_pisotWordRate d,
    eventually_ge_atTop (2:ℕ)] with Y htv hν hfit hboundary hYnat
  intro hY F L hLip hF
  let x:=normalizedValue β (betaSeries β d.coeff)
  let R:=pisotWordCutoff K (nu d Y)
  have hx : x∈Ico (0:ℝ) 1 := normalizedValue_mem_Ico hβ.1 _
  have hn1 : 1≤nu d Y := (one_le_exp (by norm_num : (0:ℝ)≤1)).trans hν
  have hn0 : 0<nu d Y := by linarith
  have hY1 : 1≤(Y:ℝ) := by linarith
  have hTV : finiteTV (dyadicGreedyLaw β x (R+R) Y hY1).mass
      (parryWordLaw hβ (R+R)).mass≤CTV*pisotWordRate (nu d Y) :=
    (greedy_prefix_tv_le hβ (torus_double_cutoff_le hK hν) Y hY1).trans (htv hY1)
  have hgeom:=torus_cutoff_tails hβ.1 hρ hρ1 hKβ hKρ hn1
  have he : Cw*ρ^R+‖powerVector (pisotDegree β) β‖/β^R≤
      (Cw+‖powerVector (pisotDegree β) β‖)/nu d Y := by
    have h1:=mul_le_mul_of_nonneg_left hgeom.1 hCw.le
    have h2:=mul_le_mul_of_nonneg_left hgeom.2 (norm_nonneg (powerVector (pisotDegree β) β))
    calc
      _ = Cw*ρ^R+‖powerVector (pisotDegree β) β‖*(1/β^R) := by ring
      _ ≤ Cw*(1/nu d Y)+‖powerVector (pisotDegree β) β‖*(1/nu d Y) := add_le_add h1 h2
      _ = _ := by ring
  have hpos : (0:ℝ)<Y := by linarith
  have hboundary' : 4*(R:ℝ)/(Y:ℝ)≤4*pisotWordRate (nu d Y) := by
    have hf : (R:ℝ)≤ell d Y := by exact_mod_cast hfit
    have hh:= (div_le_div_of_nonneg_right hf hpos.le).trans hboundary
    calc
      _ = 4*((R:ℝ)/(Y:ℝ)) := by ring
      _ ≤ 4*pisotWordRate (nu d Y) := mul_le_mul_of_nonneg_left hh (by norm_num)
  have hh:=hwindow x hx R R Y hY F L hLip hF
  have herror:=mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num : (0:ℝ)≤2) L.coe_nonneg)
  have hrate0:=pisotWordRate_nonneg hn1
  have hc1:=mul_le_mul_of_nonneg_right (show 4+2*CTV≤C from le_max_left _ _) hrate0
  have hc2:=mul_le_mul_of_nonneg_right
    (show 2*(Cw+‖powerVector (pisotDegree β) β‖)≤C from le_max_right _ _)
    (div_nonneg L.coe_nonneg hn0.le)
  have hsum : 4*(R:ℝ)/(Y:ℝ)+2*(L:ℝ)*(Cw*ρ^R+‖powerVector (pisotDegree β) β‖/β^R)+
      2*finiteTV (dyadicGreedyLaw β x (R+R) Y hY1).mass
        (parryWordLaw hβ (R+R)).mass≤C*((L:ℝ)/nu d Y+pisotWordRate (nu d Y)) := by
    calc
      _ ≤ 4*pisotWordRate (nu d Y)+
          2*(L:ℝ)*((Cw+‖powerVector (pisotDegree β) β‖)/nu d Y)+
          2*(CTV*pisotWordRate (nu d Y)) :=
        add_le_add (add_le_add hboundary' herror)
          (mul_le_mul_of_nonneg_left hTV (by norm_num))
      _ = (4+2*CTV)*pisotWordRate (nu d Y)+
          (2*(Cw+‖powerVector (pisotDegree β) β‖))*((L:ℝ)/nu d Y) := by ring
      _ ≤ C*pisotWordRate (nu d Y)+C*((L:ℝ)/nu d Y) := add_le_add hc1 hc2
      _ = _ := by ring
  exact hh.trans hsum

end LambertDigits.Rates.Pisot
#print axioms LambertDigits.Rates.Pisot.normalized_torus_lipschitz_rate_nat
