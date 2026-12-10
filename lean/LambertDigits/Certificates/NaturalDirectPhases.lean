import LambertDigits.Certificates.NaturalDirectWindowData

/-! Exact phase extraction on the original starts, before de-dilation. -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates.PureDirectNatural
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits LambertDigits.Digits.Laws
open LambertDigits.Binary PureDirectModel PureDirectTargets
open LambertDigits.Binary.ProxyPhaseJensen

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {a r t : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ)

def selectedWindow (hr : 0 < r) (Y η : ℝ) (R : ℕ)
    (v : {v // v ∈ words Y η}) (x : {x // x ∈ Ioc (x0 Y) (ell Y-R)}) :
    Fin (r*R*size (r:=r) (t:=t) d sites k₀) →
      Fin (cellCount r Y η*size (r:=r) (t:=t) d sites k₀) :=
  windowWithMarks (windowFromPair (words Y η) (r*x0 Y) (r*ell Y) (r*R)
    v (scaledStart hr Y R x))

theorem target_selected_cell (hr : 0 < r) (Y η : ℝ) (R : ℕ) (s : Fin (Q Y))
    (v : {v // v ∈ words Y η}) (x : {x // x ∈ Ioc (x0 Y) (ell Y-R)})
    (j : Fin (r*R)) (γ : Fin (size (r:=r) (t:=t) d sites k₀)) :
    target d sites k₀ Y η s
      (selectedWindow d sites k₀ hr Y η R v x (finProdFinEquiv (j,γ))) =
      if Int.ModEq (t : ℤ) ((r : ℤ)*(coverIndex v.val s.val+x.val)+j.val+1)
          ((r : ℤ)*((Fintype.equivFin
            (FiniteProxyLabel d sites k₀ (phasePeriod r t))).symm γ).2.val)
        then (t : ℝ)/r*finiteProxyDensity d sites k₀ (phasePeriod r t)
          ((Fintype.equivFin (FiniteProxyLabel d sites k₀ (phasePeriod r t))).symm γ)
        else 0 := by
  simp only [selectedWindow,target,cellLabel,physicalCell,windowFromPair,
    window_with_marks_pair,marksCellProjection,Equiv.symm_apply_apply,
    encodedWindow,windowCell,scaledStart,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  congr 2 <;> ring

theorem targetKernel_selected_window (hr : 0 < r) (Y η : ℝ) {R : ℕ}
    (θ : Fin (r*R) → FiniteProxyLabel d sites k₀ (phasePeriod r t) → ℝ)
    (s : Fin (Q Y)) (v : {v // v ∈ words Y η})
    (x : {x // x ∈ Ioc (x0 Y) (ell Y-R)}) :
    PureDirectWindows.targetKernel d sites k₀ Y η s
      (selectedWindow d sites k₀ hr Y η R v x) (windowTheta d sites k₀ θ) =
      rectangleLimit d sites k₀ θ (coverIndex v.val s.val+x.val) := by
  unfold PureDirectWindows.targetKernel rectangleLimit
  congr 1
  calc
    _ = ∑ z : Fin (r*R) × Fin (size (r:=r) (t:=t) d sites k₀),
        (target d sites k₀ Y η s
          (selectedWindow d sites k₀ hr Y η R v x (finProdFinEquiv z)) : ℂ)*
            (Complex.exp (Complex.I*(windowTheta d sites k₀ θ (finProdFinEquiv z) : ℂ))-1) :=
      (Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro j _
      rw [show (∑ γ : Fin (size (r:=r) (t:=t) d sites k₀), _) =
          ∑ γ : FiniteProxyLabel d sites k₀ (phasePeriod r t),
            (target d sites k₀ Y η s
              (selectedWindow d sites k₀ hr Y η R v x
                (finProdFinEquiv (j,(Fintype.equivFin _) γ))) : ℂ)*
              (Complex.exp (Complex.I*(windowTheta d sites k₀ θ
                (finProdFinEquiv (j,(Fintype.equivFin _) γ)) : ℂ))-1) from
        (Fintype.sum_equiv (Fintype.equivFin (FiniteProxyLabel d sites k₀ (phasePeriod r t)))
          _ _ (fun _ => rfl)).symm]
      apply sum_congr rfl
      intro γ _
      rw [target_selected_cell]
      simp only [Equiv.symm_apply_apply,windowTheta,ProxyPhaseCharacteristic.windowTheta,
        phaseChar,Nat.cast_add]
      split_ifs <;> push_cast <;> rfl

theorem fullWindowChar_selected_phase (hr : 0 < r)
    (hq : 0 < phasePeriod r t) (Y : ℝ) {R : ℕ}
    (θ : Fin (r*R) → FiniteProxyLabel d sites k₀ (phasePeriod r t) → ℝ)
    (s : Fin (Q Y)) (v : {v // v ∈ words Y (1/2)})
    (x : {x // x ∈ Ioc (x0 Y) (ell Y-R)}) (ψ : Fin (phasePeriod r t))
    (hdQ : v.val ∣ Q Y) (hqQ : phasePeriod r t ∣ Q Y/v.val) :
    (if startPhase hq Y s v.val x.val = ψ then
      PureDirectWindows.fullWindowChar d sites k₀ Y (1/2) s
        (selectedWindow d sites k₀ hr Y (1/2) R v x) (windowTheta d sites k₀ θ)
      else 0) =
      ∑ n ∈ probe Y, (sampleWeight Y s n : ℂ)*
        phaseTest d sites k₀ θ ψ.val (coverIndex v.val n+x.val) := by
  have hp (n : ℕ) : (sampleWeight Y s n : ℂ)*
      phaseTest d sites k₀ θ ψ.val (coverIndex v.val n+x.val) =
      if startPhase hq Y s v.val x.val = ψ then
        (sampleWeight Y s n : ℂ)*rectangleTest d sites k₀ θ (coverIndex v.val n+x.val)
      else 0 := by
    by_cases hz : sampleWeight Y s n = 0
    · simp only [hz,Complex.ofReal_zero,zero_mul,ite_self]
    · have hn : n % Q Y = s.val := by
        by_contra hnot
        exact hz (by simp [sampleWeight,classSample,hnot])
      have he := source_phase_restored hq Y s n v.val x.val
        (dilations_pos v.property) hdQ hqQ hn
      simp only [phaseTest,he,Fin.ext_iff,mul_ite,mul_zero]
  simp_rw [hp]
  split_ifs
  · unfold PureDirectWindows.fullWindowChar
    apply sum_congr rfl
    intro n _
    congr 1
    exact fullCellTest_scaled_window d sites k₀ hr Y (1/2) θ n v x
  · simp only [sum_const_zero]

theorem phaseStartMean_selected_eq (hr : 0 < r)
    (hq : 0 < phasePeriod r t) (Y : ℝ) {R : ℕ}
    (θ : Fin (r*R) → FiniteProxyLabel d sites k₀ (phasePeriod r t) → ℝ)
    (v : {v // v ∈ words Y (1/2)}) (ψ : Fin (phasePeriod r t))
    (hdQ : v.val ∣ Q Y) (hqQ : phasePeriod r t ∣ Q Y/v.val) :
    (∑ s : Fin (Q Y), (initialWeight Y s : ℂ)*
      ((∑ x : {x // x ∈ Ioc (x0 Y) (ell Y-R)},
        if startPhase hq Y s v.val x.val = ψ then
          PureDirectWindows.fullWindowChar d sites k₀ Y (1/2) s
            (selectedWindow d sites k₀ hr Y (1/2) R v x) (windowTheta d sites k₀ θ)
        else 0) / ((ell Y-R-x0 Y : ℕ) : ℂ))) =
      sourcesStartMeanC Y R (phaseTest d sites k₀ θ ψ.val) v.val := by
  unfold sourcesStartMeanC
  simp_rw [← mul_div_assoc,← sum_div]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp_rw [fullWindowChar_selected_phase d sites k₀ hr hq Y θ _ v x ψ hdQ hqQ]
  exact class_mean_c_eq_assembly Y
    (fun n => phaseTest d sites k₀ θ ψ.val (coverIndex v.val n+x.val))

end LambertDigits.Certificates.PureDirectNatural

#print axioms LambertDigits.Certificates.PureDirectNatural.targetKernel_selected_window
#print axioms LambertDigits.Certificates.PureDirectNatural.phaseStartMean_selected_eq
