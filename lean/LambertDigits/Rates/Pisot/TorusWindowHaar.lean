import LambertDigits.Rates.Pisot.TorusWindowReference
import LambertDigits.Normality.Divergence.PisotEndpoints

/-! Haar identification of the actual finite Parry windows, with no remaining witness hypothesis. -/
noncomputable section
open Finset Set Real MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Parry
open scoped Classical NNReal
namespace LambertDigits.Rates.Pisot
variable {β : ℝ}

/-- One pair of constants controls all actual windows
and their actual Haar reference. The established Lambert orbit supplies the
qualitative witness used only to identify the reference measure. -/
theorem exists_torusWindow_constants (hβ : IsPisot β) (hq : 2≤pisotDegree β) :
    ∃ C : ℝ,0<C ∧ ∃ ρ : ℝ,0<ρ ∧ ρ<1 ∧
      (∀ x : ℝ,x∈Ico (0:ℝ) 1 → ∀ m R r : ℕ,
        dist (torusPowerOrbit β x (pisotDegree β) (m+R))
          (finiteTorusWindow β R r (finiteGreedyWord β (R+r) m x))≤
          C*ρ^R+‖powerVector (pisotDegree β) β‖/β^r) ∧
      (∀ R r : ℕ,∀ F : C(UnitAddTorus (Fin (pisotDegree β)),ℂ),∀ L:ℝ≥0,
        LipschitzWith L F →
        ‖torusWindowReference hβ R r F-
          ∫ z,F z ∂LambertDigits.Averages.jointTorusHaar (Fin (pisotDegree β))‖≤
          (L:ℝ)*(C*ρ^R+‖powerVector (pisotDegree β) β‖/β^r)) := by
  obtain ⟨C,hC,ρ,hρ,hρ1,hw⟩:=exists_greedyTorusWindow_error hβ
  have hw' (x:ℝ) (hx:x∈Ico (0:ℝ) 1) (m R r:ℕ) :
      dist (torusPowerOrbit β x (pisotDegree β) (m+R))
        (finiteTorusWindow β R r (finiteGreedyWord β (R+r) m x))≤
        C*ρ^R+‖powerVector (pisotDegree β) β‖/β^r := by
    rw [finiteTorusWindow_actual (le_trans zero_le_one hβ.1.le) hx]
    exact hw x ⟨hx.1,hx.2.le⟩ m R r
  refine ⟨C,hC,ρ,hρ,hρ1,hw',?_⟩
  let t:=LambertDigits.Pisot.Transfer.erdosBorweinBeta β
  let x:=normalizedValue β t
  have hx:x∈Ico (0:ℝ) 1:=normalizedValue_mem_Ico hβ.1 t
  have hh:HaarGeneric (torusPowerOrbit β x (pisotDegree β)) :=
    (haarGeneric_normalizedValue_iff hβ.1 t (pisotDegree β)).mpr
      (LambertDigits.Normality.Divergence.pisotLambertTorus β hβ hq)
  intro R r F L hF
  exact torusWindowReference_near_haar hβ hx hh R r F L hF (fun m=>hw' x hx m R r)

#print axioms exists_torusWindow_constants
end LambertDigits.Rates.Pisot
