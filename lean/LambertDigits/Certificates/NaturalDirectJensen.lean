import LambertDigits.Certificates.NaturalDirectPhases

/-! Phasewise Jensen on the selected original-height starts. -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates.PureDirectNatural
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits LambertDigits.Digits.Laws
open LambertDigits.Binary PureDirectModel PureDirectTargets
open LambertDigits.Binary.ProxyPhaseJensen

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {a r t : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ)

theorem targetKernel_selected_phase (hr : 0 < r) (hq : 0 < phasePeriod r t)
    (Y : ℝ) {R : ℕ}
    (θ : Fin (r*R) → FiniteProxyLabel d sites k₀ (phasePeriod r t) → ℝ)
    (s : Fin (Q Y)) (v : {v // v ∈ words Y (1/2)})
    (x : {x // x ∈ Ioc (x0 Y) (ell Y-R)}) :
    PureDirectWindows.targetKernel d sites k₀ Y (1/2) s
      (selectedWindow d sites k₀ hr Y (1/2) R v x) (windowTheta d sites k₀ θ) =
      rectangleLimit d sites k₀ θ (startPhase hq Y s v.val x.val).val := by
  rw [targetKernel_selected_window]
  exact (rectangleLimit_mod d sites k₀ θ (coverIndex v.val s.val+x.val)).symm

/-- Selecting starts divisible by r costs precisely the fixed factor r.
All absolute errors are taken before the selection and subsequent averages. -/
theorem selected_error_le (hr : 0 < r) (hq : 0 < phasePeriod r t)
    (Y : ℝ) (R : ℕ) (hR : 0 < R) (hX : x0 Y < ell Y-R)
    (θ : Fin (r*R) → FiniteProxyLabel d sites k₀ (phasePeriod r t) → ℝ) :
    (∑ s : Fin (Q Y), initialWeight Y s *
      ((∑ v : {v // v ∈ words Y (1/2)},
        ∑ x : {x // x ∈ Ioc (x0 Y) (ell Y-R)},
          ‖PureDirectWindows.fullWindowChar d sites k₀ Y (1/2) s
              (selectedWindow d sites k₀ hr Y (1/2) R v x) (windowTheta d sites k₀ θ)-
            PureDirectWindows.targetKernel d sites k₀ Y (1/2) s
              (selectedWindow d sites k₀ hr Y (1/2) R v x) (windowTheta d sites k₀ θ)‖) /
        ((M Y (1/2) : ℝ)*(ell Y-R-x0 Y : ℕ)))) ≤
      (r : ℝ)*PureDirectWindows.sourceError d sites k₀ Y (r*R) (windowTheta d sites k₀ θ) := by
  have hG : 0 < size (r:=r) (t:=t) d sites k₀ := Fintype.card_pos_iff.mpr
    ⟨ProxyMarkTargets.periodicLabel d sites k₀ hq 0⟩
  have hrR : 0 < r*R := Nat.mul_pos hr hR
  let E := fun (s : Fin (Q Y)) (v : {v // v ∈ words Y (1/2)})
      (z : {z // z ∈ Ioc (r*x0 Y) (r*ell Y-r*R)}) =>
    ‖PureDirectWindows.fullWindowChar d sites k₀ Y (1/2) s
        (windowWithMarks (windowFromPair (words Y (1/2)) (r*x0 Y) (r*ell Y) (r*R) v z))
        (windowTheta d sites k₀ θ)-
      PureDirectWindows.targetKernel d sites k₀ Y (1/2) s
        (windowWithMarks (windowFromPair (words Y (1/2)) (r*x0 Y) (r*ell Y) (r*R) v z))
        (windowTheta d sites k₀ θ)‖
  have hsum (s : Fin (Q Y)) (v : {v // v ∈ words Y (1/2)}) :
      (∑ x : {x // x ∈ Ioc (x0 Y) (ell Y-R)}, E s v (scaledStart hr Y R x)) ≤
        ∑ z : {z // z ∈ Ioc (r*x0 Y) (r*ell Y-r*R)}, E s v z := by
    calc
      _ = ∑ z ∈ univ.image (scaledStart hr Y R), E s v z :=
        (sum_image (scaledStart_injective hr Y R).injOn).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm_nonneg _)
  have hxR : (0 : ℝ) < (ell Y-R-x0 Y : ℕ) := by
    exact_mod_cast Nat.sub_pos_of_lt hX
  have hrReal : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hratio (A : ℝ) :
      A/((M Y (1/2) : ℝ)*(ell Y-R-x0 Y : ℕ)) =
        (r : ℝ)*(A/((M Y (1/2) : ℝ)*((r : ℝ)*(ell Y-R-x0 Y : ℕ)))) := by
    by_cases hM : M Y (1/2) = 0
    · simp only [hM,Nat.cast_zero,zero_mul,div_zero,mul_zero]
    · have hMReal : (M Y (1/2) : ℝ) ≠ 0 := by exact_mod_cast hM
      field_simp
  unfold PureDirectWindows.sourceError PureDirectWindows.windows
  rw [mul_sum]
  apply sum_le_sum
  intro s _
  erw [sum_marked_window_family (words Y (1/2)) (r*x0 Y) (r*ell Y) (r*R)
      (size (r:=r) (t:=t) d sites k₀) hG,
    card_marked_window_family _ _ _ _ _ hG,
    sum_window_family _ _ _ _ hrR,card_window_family _ _ _ _ hrR]
  rw [physicalStartCard,Nat.cast_mul,Nat.cast_mul]
  change initialWeight Y s *
      ((∑ v : {v // v ∈ words Y (1/2)},
        ∑ x : {x // x ∈ Ioc (x0 Y) (ell Y-R)}, E s v (scaledStart hr Y R x)) /
          ((M Y (1/2) : ℝ)*(ell Y-R-x0 Y : ℕ))) ≤
    (r : ℝ)*(initialWeight Y s *
      ((∑ v : {v // v ∈ words Y (1/2)},
        ∑ z : {z // z ∈ Ioc (r*x0 Y) (r*ell Y-r*R)}, E s v z) /
          ((M Y (1/2) : ℝ)*((r : ℝ)*(ell Y-R-x0 Y : ℕ)))))
  calc
    _ ≤ initialWeight Y s *
        ((∑ v : {v // v ∈ words Y (1/2)},
          ∑ z : {z // z ∈ Ioc (r*x0 Y) (r*ell Y-r*R)}, E s v z) /
          ((M Y (1/2) : ℝ)*(ell Y-R-x0 Y : ℕ))) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sum_le_sum fun v _ => hsum s v) (by positivity))
        (initial_weight_nonneg Y s)
    _ = _ := by rw [hratio]; ring

/-- Fixed-phase error without averaging or refining the original phase law. -/
theorem phase_sourceStart_error_le (hr : 0 < r) (hq : 0 < phasePeriod r t)
    (Y : ℝ) (R : ℕ) (hR : 0 < R) (hX : x0 Y < ell Y-R)
    (hphase : ∀ ξ : Fin (phasePeriod r t), ∀ v : ℕ, 0 < v → v ≤ D Y → ∀ j : ℕ,
      (∑ s : Fin (Q Y), initialWeight Y s *
        (if ξ.val = (coverIndex v s.val+j) % phasePeriod r t then 1 else 0)) =
          1/(phasePeriod r t : ℝ))
    (hdQ : ∀ v ∈ words Y (1/2), v ∣ Q Y)
    (hqQ : ∀ v ∈ words Y (1/2), phasePeriod r t ∣ Q Y/v)
    (θ : Fin (r*R) → FiniteProxyLabel d sites k₀ (phasePeriod r t) → ℝ)
    (ψ : Fin (phasePeriod r t)) :
    (∑ v : {v // v ∈ words Y (1/2)},
      ‖sourcesStartMeanC Y R (phaseTest d sites k₀ θ ψ.val) v.val-
        rectangleLimit d sites k₀ θ ψ.val/(phasePeriod r t : ℂ)‖) / M Y (1/2) ≤
      (r : ℝ)*PureDirectWindows.sourceError d sites k₀ Y (r*R) (windowTheta d sites k₀ θ) := by
  have hXc : 0 < Fintype.card {x // x ∈ Ioc (x0 Y) (ell Y-R)} := by
    simpa only [Fintype.card_coe,Nat.card_Ioc] using Nat.sub_pos_of_lt hX
  let chars := fun (s : Fin (Q Y)) (v : {v // v ∈ words Y (1/2)})
      (x : {x // x ∈ Ioc (x0 Y) (ell Y-R)}) =>
    PureDirectWindows.fullWindowChar d sites k₀ Y (1/2) s
      (selectedWindow d sites k₀ hr Y (1/2) R v x) (windowTheta d sites k₀ θ)
  have hj := ProxyPhaseCharacteristic.phase_jensen hq hXc
    (initialWeight Y) (initial_weight_nonneg Y) (initial_weight_sum Y)
    (fun (s : Fin (Q Y)) (v : {v // v ∈ words Y (1/2)})
      (x : {x // x ∈ Ioc (x0 Y) (ell Y-R)}) => startPhase hq Y s v.val x.val)
    chars (fun ξ => rectangleLimit d sites k₀ θ ξ.val) ψ
    (fun v x => by
      simpa only [startPhase,Fin.ext_iff,eq_comm] using
        hphase ψ v.val (dilations_pos v.property) (dilations_le v.property) x.val)
  have hmeans (v : {v // v ∈ words Y (1/2)}) :=
    phaseStartMean_selected_eq d sites k₀ hr hq Y θ v ψ
      (hdQ v.val v.property) (hqQ v.val v.property)
  simp only [chars,Fintype.card_coe,Nat.card_Ioc] at hj
  simp_rw [hmeans] at hj
  apply hj.trans
  simpa only [M,← targetKernel_selected_phase d sites k₀ hr hq] using
    selected_error_le d sites k₀ hr hq Y R hR hX θ

end LambertDigits.Certificates.PureDirectNatural

#print axioms LambertDigits.Certificates.PureDirectNatural.selected_error_le
#print axioms LambertDigits.Certificates.PureDirectNatural.phase_sourceStart_error_le
