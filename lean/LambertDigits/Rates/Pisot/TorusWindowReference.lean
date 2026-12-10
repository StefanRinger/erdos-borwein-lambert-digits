import LambertDigits.Rates.Pisot.TorusWindows
import LambertDigits.Pisot.Parry.GenericToNormal
import LambertDigits.Pisot.Parry.GreedyTests

/-! Actual Parry finite-window averages and their identification with Haar averages. -/
noncomputable section
open Filter Finset Set Real MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Parry
open scoped Classical Topology NNReal
namespace LambertDigits.Rates.Pisot
variable {β x : ℝ}

/-- Cylinder genericity determines each finite-alphabet observation mean. -/
theorem finiteGreedy_cesaro_tendsto (hβ : IsPisot β) (hx : x∈Ico (0:ℝ) 1)
    (hg : GreedyGeneric β x) (r : ℕ) (F : FiniteGreedyWord β r→ℂ) :
    Tendsto (fun N:ℕ => (∑ n∈range N,F (finiteGreedyWord β r n x))/(N:ℂ)) atTop
      (𝓝 (∑ w,F w*((parryWordLaw hβ r).mass w:ℂ))) := by
  let C (N:ℕ) (w:FiniteGreedyWord β r) :=
    ((range N).filter fun n=>finiteGreedyWord β r n x=w).card
  have hC (N:ℕ) (w:FiniteGreedyWord β r) : C N w=
      ((range N).filter fun n=>greedyWord β x r n=(fun j=>(w j).val)).card := by
    dsimp only [C]
    congr 1
    ext n
    simp only [mem_filter,finiteGreedyWord_fiber_iff (le_trans zero_le_one hβ.1.le) hx]
  have hf (w:FiniteGreedyWord β r) :
      Tendsto (fun N:ℕ=>(C N w:ℂ)/(N:ℂ)) atTop
        (𝓝 ((parryWordLaw hβ r).mass w:ℂ)) := by
    have hh := Complex.continuous_ofReal.tendsto
      ((parryMeasure β).real (greedyCylinder β r (fun j=>(w j).val))) |>.comp
        (hg r (fun j=>(w j).val))
    simpa only [parryWordLaw_mass,greedyFrequency,Function.comp_def,hC,
      Complex.ofReal_div,Complex.ofReal_natCast] using hh
  have he (N:ℕ) : (∑ n∈range N,F (finiteGreedyWord β r n x))/(N:ℂ)=
      ∑ w,F w*((C N w:ℂ)/(N:ℂ)) := by
    simp only [←mul_div_assoc]
    rw [←sum_div]
    congr 1
    calc
      _ = ∑ n∈range N,∑ w:FiniteGreedyWord β r,
          if finiteGreedyWord β r n x=w then F w else 0 := by
        apply sum_congr rfl
        intro n hn
        simp [eq_comm]
      _ = ∑ w:FiniteGreedyWord β r,∑ n∈range N,
          if finiteGreedyWord β r n x=w then F w else 0 := by rw [sum_comm]
      _ = _ := by
        apply sum_congr rfl
        intro w hw
        simp [C,←sum_filter,mul_comm]
  have hh := tendsto_finsetSum (univ:Finset (FiniteGreedyWord β r))
    (fun w _=>(hf w).const_mul (F w))
  simpa only [←he] using hh

/-- The genuine finite-window reference mean under Parry's word law. -/
def torusWindowReference (hβ : IsPisot β) (R r : ℕ)
    (F : UnitAddTorus (Fin (pisotDegree β))→ℂ) : ℂ :=
  ∑ w:FiniteGreedyWord β (R+r),F (finiteTorusWindow β R r w)*
    ((parryWordLaw hβ (R+r)).mass w:ℂ)

/-- A genuine Haar-generic orbit identifies its finite-window Parry mean.
No independent stationary symbolic process or substitute digit law is used. -/
theorem torusWindowReference_near_haar (hβ : IsPisot β) (hx : x∈Ico (0:ℝ) 1)
    (hhaar : HaarGeneric (torusPowerOrbit β x (pisotDegree β)))
    (R r : ℕ) (F : C(UnitAddTorus (Fin (pisotDegree β)),ℂ))
    (L : ℝ≥0) (hF : LipschitzWith L F) {ε : ℝ}
    (hw : ∀ m:ℕ,dist (torusPowerOrbit β x (pisotDegree β) (m+R))
      (finiteTorusWindow β R r (finiteGreedyWord β (R+r) m x))≤ε) :
    ‖torusWindowReference hβ R r F-
      ∫ z,F z ∂LambertDigits.Averages.jointTorusHaar (Fin (pisotDegree β))‖≤(L:ℝ)*ε := by
  have hg := greedyGeneric_of_haarGeneric_unit hβ hx hhaar
  have hlimW := finiteGreedy_cesaro_tendsto hβ hx hg (R+r)
    (fun w=>F (finiteTorusWindow β R r w))
  have hlimA := ((haarGeneric_shift_iff
    (torusPowerOrbit β x (pisotDegree β)) R).mpr hhaar) F
  have hlim := (hlimW.sub hlimA).norm
  apply le_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  apply norm_cesaro_sub_le_of_pointwise _ _ _ _ hN
  intro m
  have hb:=hF.dist_le_mul (finiteTorusWindow β R r (finiteGreedyWord β (R+r) m x))
    (torusPowerOrbit β x (pisotDegree β) (m+R))
  rw [dist_eq_norm] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (by simpa only [dist_comm] using hw m) L.coe_nonneg)

/-- The window estimate with its actual Haar reference and an exponential
past/future error. The qualitative input is the already proved orbit genericity. -/
theorem exists_torusWindowReference_error (hβ : IsPisot β) (hx : x∈Ico (0:ℝ) 1)
    (hhaar : HaarGeneric (torusPowerOrbit β x (pisotDegree β))) :
    ∃ C : ℝ,0<C ∧ ∃ ρ : ℝ,0<ρ ∧ ρ<1 ∧
      ∀ R r : ℕ,∀ F : C(UnitAddTorus (Fin (pisotDegree β)),ℂ),∀ L:ℝ≥0,
        LipschitzWith L F →
        ‖torusWindowReference hβ R r F-
          ∫ z,F z ∂LambertDigits.Averages.jointTorusHaar (Fin (pisotDegree β))‖≤
          (L:ℝ)*(C*ρ^R+‖powerVector (pisotDegree β) β‖/β^r) := by
  obtain ⟨C,hC,ρ,hρ,hρ1,hw⟩:=exists_greedyTorusWindow_error hβ
  refine ⟨C,hC,ρ,hρ,hρ1,?_⟩
  intro R r F L hF
  apply torusWindowReference_near_haar hβ hx hhaar R r F L hF
  intro m
  rw [finiteTorusWindow_actual (le_trans zero_le_one hβ.1.le) hx]
  exact hw x ⟨hx.1,hx.2.le⟩ m R r

#print axioms exists_torusWindowReference_error
end LambertDigits.Rates.Pisot
