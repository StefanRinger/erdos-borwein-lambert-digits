import LambertDigits.Foundations.Canonical.Binary.ProxyPhaseJensen

/-!
# Finer starting progressions for the actual finite proxy law

The height multiplier and finite source labels remain q. Only the selected
starting progression is refined to a fixed positive multiple L of q.
The original initial-class weights give mass exactly 1/L, and periodicity
of the genuine Poisson target identifies its value on each refined phase.
The arithmetic pair excess and the selected scale filter are unchanged.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary.ProxyFinePhases
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
open ProxyMarkTargets ProxyArithmetic ProxyPhaseCharacteristic ProxyFullCount
open ProxySourceBound ProxyWindowKernel ProxyPhaseJensen FiniteEncoding
set_option backward.isDefEq.respectTransparency false

variable {a q : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ) (hq : 0 < q)

def progressionTest {R : ℕ} (θ : Fin R → FiniteProxyLabel d sites k₀ q → ℝ)
    (L ψ m : ℕ) : ℂ :=
  if m % L = ψ then rectangleTest d sites k₀ hq θ m else 0

theorem progressionTest_norm_le {R : ℕ}
    (θ : Fin R → FiniteProxyLabel d sites k₀ q → ℝ) (L ψ m : ℕ) :
    ‖progressionTest d sites k₀ hq θ L ψ m‖ ≤ 1 := by
  unfold progressionTest rectangleTest
  split_ifs <;> simp

theorem fullWindowChar_progression (Y : ℝ) {R : ℕ}
    (θ : Fin R → FiniteProxyLabel d sites k₀ q → ℝ) (L : ℕ) (hL : 0 < L)
    (s : Fin (Q Y)) (v : {v // v ∈ words Y (1 / 2)})
    (x : {x // x ∈ Ioc (x0 Y) (ell Y - R)}) (ψ : Fin L)
    (hdQ : v.val ∣ Q Y) (hLQ : L ∣ Q Y / v.val) :
    (if startPhase hL Y s v.val x.val = ψ then
      fullWindowChar d sites k₀ hq Y (1 / 2) s
        (windowWithMarks (windowFromPair (words Y (1 / 2)) (x0 Y) (ell Y) R v x))
        (windowTheta d sites k₀ θ) else 0) =
      ∑ n ∈ probe Y, (sampleWeight Y s n : ℂ) *
        progressionTest d sites k₀ hq θ L ψ.val (coverIndex v.val n + x.val) := by
  have hpoint (n : ℕ) : (sampleWeight Y s n : ℂ) *
      progressionTest d sites k₀ hq θ L ψ.val (coverIndex v.val n + x.val) =
      if startPhase hL Y s v.val x.val = ψ then
        (sampleWeight Y s n : ℂ) * rectangleTest d sites k₀ hq θ (coverIndex v.val n + x.val)
      else 0 := by
    by_cases hz : sampleWeight Y s n = 0
    · simp only [hz, Complex.ofReal_zero, zero_mul, ite_self]
    · have hn : n % Q Y = s.val := by
        by_contra hnot
        exact hz (by simp [sampleWeight, classSample, hnot])
      have he := source_phase_restored hL Y s n v.val x.val
        (dilations_pos v.property) hdQ hLQ hn
      simp only [progressionTest, he, Fin.ext_iff, mul_ite, mul_zero]
  simp_rw [hpoint]
  split_ifs with h
  · unfold fullWindowChar
    apply sum_congr rfl
    intro n _
    congr 1
    exact fullCellTest_at_window d sites k₀ hq Y (1 / 2) θ n
      ⟨(v.val, x.val), mem_product.mpr ⟨v.property, x.property⟩⟩
  · simp only [sum_const_zero]

theorem progressionStartMean_eq (Y : ℝ) {R : ℕ}
    (θ : Fin R → FiniteProxyLabel d sites k₀ q → ℝ) (L : ℕ) (hL : 0 < L)
    (v : {v // v ∈ words Y (1 / 2)}) (ψ : Fin L)
    (hdQ : v.val ∣ Q Y) (hLQ : L ∣ Q Y / v.val) :
    (∑ s : Fin (Q Y), (initialWeight Y s : ℂ) *
      ((∑ x : {x // x ∈ Ioc (x0 Y) (ell Y - R)},
        if startPhase hL Y s v.val x.val = ψ then
          fullWindowChar d sites k₀ hq Y (1 / 2) s
            (windowWithMarks (windowFromPair (words Y (1 / 2)) (x0 Y) (ell Y) R v x))
            (windowTheta d sites k₀ θ) else 0) /
          ((ell Y - R - x0 Y : ℕ) : ℂ))) =
      sourcesStartMeanC Y R (progressionTest d sites k₀ hq θ L ψ.val) v.val := by
  unfold sourcesStartMeanC
  simp_rw [← mul_div_assoc, ← sum_div]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp_rw [fullWindowChar_progression d sites k₀ hq Y θ L hL _ v x ψ hdQ hLQ]
  exact class_mean_c_eq_assembly Y
    (fun n => progressionTest d sites k₀ hq θ L ψ.val (coverIndex v.val n + x.val))

/-- Refining the selector does not change the height-q Poisson law. -/
theorem targetKernel_at_progression_window (Y : ℝ) {R : ℕ}
    (θ : Fin R → FiniteProxyLabel d sites k₀ q → ℝ)
    (L : ℕ) (hL : 0 < L) (hqL : q ∣ L) (s : Fin (Q Y))
    (v : {v // v ∈ words Y (1 / 2)})
    (x : {x // x ∈ Ioc (x0 Y) (ell Y - R)}) :
    targetKernel d sites k₀ hq Y (1 / 2) s
      (windowWithMarks (windowFromPair (words Y (1 / 2)) (x0 Y) (ell Y) R v x))
      (windowTheta d sites k₀ θ) =
      rectangleLimit d sites k₀ θ (startPhase hL Y s v.val x.val).val := by
  rw [targetKernel_at_window d sites k₀ hq Y θ s v x]
  change rectangleLimit d sites k₀ θ ((coverIndex v.val s.val + x.val) % q) =
    rectangleLimit d sites k₀ θ ((coverIndex v.val s.val + x.val) % L)
  have hh := rectangleLimit_mod d sites k₀ θ ((coverIndex v.val s.val + x.val) % L)
  simpa only [Nat.mod_mod_of_dvd _ hqL] using hh

theorem progression_sourceStart_error_le (Y : ℝ) (R : ℕ) (hR : 0 < R)
    (hX : x0 Y < ell Y - R) (L : ℕ) (hL : 0 < L) (hqL : q ∣ L)
    (hphase : ∀ ξ : Fin L, ∀ v : ℕ, 0 < v → v ≤ D Y → ∀ j : ℕ,
      (∑ s : Fin (Q Y), initialWeight Y s *
        (if ξ.val = (coverIndex v s.val + j) % L then 1 else 0)) = 1 / (L : ℝ))
    (hdQ : ∀ v ∈ words Y (1 / 2), v ∣ Q Y)
    (hLQ : ∀ v ∈ words Y (1 / 2), L ∣ Q Y / v)
    (θ : Fin R → FiniteProxyLabel d sites k₀ q → ℝ) (ψ : Fin L) :
    (∑ v : {v // v ∈ words Y (1 / 2)},
      ‖sourcesStartMeanC Y R (progressionTest d sites k₀ hq θ L ψ.val) v.val -
        rectangleLimit d sites k₀ θ ψ.val / (L : ℂ)‖) / M Y (1 / 2) ≤
      sourceError d sites k₀ hq Y R (windowTheta d sites k₀ θ) := by
  have hXc : 0 < Fintype.card {x // x ∈ Ioc (x0 Y) (ell Y - R)} := by
    simpa only [Fintype.card_coe, Nat.card_Ioc] using Nat.sub_pos_of_lt hX
  let chars := fun (s : Fin (Q Y)) (v : {v // v ∈ words Y (1 / 2)})
    (x : {x // x ∈ Ioc (x0 Y) (ell Y - R)}) =>
      fullWindowChar d sites k₀ hq Y (1 / 2) s
        (windowWithMarks (windowFromPair (words Y (1 / 2)) (x0 Y) (ell Y) R v x))
        (windowTheta d sites k₀ θ)
  have hj := phase_jensen hL hXc (initialWeight Y) (initial_weight_nonneg Y)
    (initial_weight_sum Y)
    (fun (s : Fin (Q Y)) (v : {v // v ∈ words Y (1 / 2)})
      (x : {x // x ∈ Ioc (x0 Y) (ell Y - R)}) => startPhase hL Y s v.val x.val) chars
    (fun ξ => rectangleLimit d sites k₀ θ ξ.val) ψ
    (fun v x => by
      simpa only [startPhase, Fin.ext_iff, eq_comm] using
        hphase ψ v.val (dilations_pos v.property) (dilations_le v.property) x.val)
  have hmeans (v : {v // v ∈ words Y (1 / 2)}) :=
    progressionStartMean_eq d sites k₀ hq Y θ L hL v ψ
      (hdQ v.val v.property) (hLQ v.val v.property)
  simp only [chars, Fintype.card_coe, Nat.card_Ioc] at hj
  simp_rw [hmeans] at hj
  apply hj.trans_eq
  unfold sourceError
  apply sum_congr rfl
  intro s _
  congr 1
  have hG : 0 < size (q := q) d sites k₀ := Fintype.card_pos_iff.mpr
    ⟨periodicLabel d sites k₀ hq 0⟩
  unfold windows
  erw [sum_marked_window_family (words Y (1 / 2)) (x0 Y) (ell Y) R
      (size (q := q) d sites k₀) hG,
    card_marked_window_family _ _ _ _ _ hG,
    sum_window_family _ _ _ _ hR, card_window_family _ _ _ _ hR, Nat.cast_mul]
  simp_rw [targetKernel_at_progression_window d sites k₀ hq Y θ L hL hqL]

theorem progression_dilatations_error_tendsto (h26 : modelLemma26)
    (hprime : ∀ p ∈ sites, Nat.Prime p) {l : Filter ℝ} (hl : l ≤ atTop)
    (hex : Tendsto (ProxyPairClosure.classExcessMean (q := q) d sites k₀) l (𝓝 0))
    (R : ℕ) (hR : 0 < R) (θ : Fin R → FiniteProxyLabel d sites k₀ q → ℝ)
    (L : ℕ) (hL : 0 < L) (hqL : q ∣ L) (ψ : Fin L) :
    Tendsto (fun Y => LambertDigits.Probability.dilationError (progressionTest d sites k₀ hq θ L ψ.val)
      (D Y) Y (rectangleLimit d sites k₀ θ ψ.val / (L : ℂ))) l (𝓝 0) := by
  have hs := sourceError_tendsto d sites k₀ hq h26 hprime hl hex R hR
    (fun _ => windowTheta d sites k₀ θ)
  have hp := positions_error_full_tendsto.mono_left hl
  apply squeeze_zero' (Eventually.of_forall fun Y => LambertDigits.Probability.dilation_error_nonneg _ _ _ _)
    ?_ (by simpa only [add_zero] using hs.add hp)
  filter_upwards [(eventually_ge_atTop (1 : ℝ)).filter_mono hl,
    eventually_four_Q_le_N.filter_mono hl, (minus_window_width_eventually R).filter_mono hl,
    (initial_phase_mean_eventually d sites k₀ (q := L) hL hprime).filter_mono hl,
    (fixedPeriod_dvd_quotient_eventually L hL).filter_mono hl,
    (lambda_tendsto.eventually_ge_atTop 1).filter_mono hl,
    (nu_tendsto.eventually_ge_atTop 1).filter_mono hl]
    with Y hY hN hwide hphase hperiod hlam hnu
  have hX : x0 Y < ell Y - R := by omega
  apply (dilation_error_le_sources_start_error (progressionTest d sites k₀ hq θ L ψ.val)
    (progressionTest_norm_le d sites k₀ hq θ L ψ.val) hY
    (by linarith [Nat.cast_nonneg (α := ℝ) (Q Y)]) R hX _).trans
  apply add_le_add _ le_rfl
  apply progression_sourceStart_error_le d sites k₀ hq Y R hR hX L hL hqL hphase _ _ θ ψ
  · intro v hv
    exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos hv)
      ((dilations_le hv).trans (by nlinarith [D_pos Y]))
  · intro v hv
    exact hperiod v (dilations_pos hv) (dilations_le hv)

/-- The positive rectangular finite-code law on every fixed finer starting
progression, using the same genuine pair-error scale filter. -/
theorem rectangle_progression_scale_tendsto (h26 : modelLemma26)
    (hprime : ∀ p ∈ sites, Nat.Prime p) {Ys : Set ℝ}
    (hex : Tendsto (ProxyPairClosure.classExcessMean (q := q) d sites k₀)
      (atTop ⊓ 𝓟 Ys) (𝓝 0))
    (R : ℕ) (hR : 0 < R) (θ : Fin R → FiniteProxyLabel d sites k₀ q → ℝ)
    (L : ℕ) (hL : 0 < L) (hqL : q ∣ L) (ψ : Fin L) :
    Tendsto (LambertDigits.Digits.Laws.scaleMean (fun m => if m % L = ψ.val then
      rectangleTest d sites k₀ hq θ m else 0))
      (atTop ⊓ 𝓟 Ys) (𝓝 (rectangleLimit d sites k₀ θ ψ.val / (L : ℂ))) :=
  undilation_on (progressionTest d sites k₀ hq θ L ψ.val)
    (progressionTest_norm_le d sites k₀ hq θ L ψ.val) Ys _
    (progression_dilatations_error_tendsto d sites k₀ hq h26 hprime inf_le_left hex
      R hR θ L hL hqL ψ)

#print axioms fullWindowChar_progression
#print axioms targetKernel_at_progression_window
#print axioms progression_sourceStart_error_le
#print axioms rectangle_progression_scale_tendsto

end LambertDigits.Binary.ProxyFinePhases
