import LambertDigits.Foundations.Canonical.Binary.ProxySourceBound

/-!
# Fixed-phase Jensen and de-dilation for the actual marked proxy law

The initial phase is retained inside each conditional characteristic
function. Its exact original class mass is 1/q. Thus the unnormalized
phase test has limit (1/q) times its own Poisson law, rather than an
average of different phase laws.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary.ProxyPhaseJensen
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
open ProxyMarkTargets ProxyArithmetic ProxyPhaseCharacteristic ProxyFullCount
open ProxySourceBound ProxyWindowKernel FiniteEncoding
set_option backward.isDefEq.respectTransparency false

variable {a q : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ) (hq : 0 < q)

def startPhase (hq : 0 < q) (Y : ℝ) (s : Fin (Q Y)) (v x : ℕ) : Fin q :=
  ⟨(coverIndex v s.val + x) % q, Nat.mod_lt _ hq⟩

theorem source_phase_restored (Y : ℝ) (s : Fin (Q Y)) (n v x : ℕ)
    (hv : 0 < v) (hdQ : v ∣ Q Y) (hqQ : q ∣ Q Y / v)
    (hn : n % Q Y = s.val) :
    (coverIndex v n + x) % q = (startPhase hq Y s v x).val := by
  have hnmod : Nat.ModEq (Q Y) n s.val := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt s.isLt] using hn
  exact (ceiling_source_modEq hv hdQ hnmod x).of_dvd hqQ

theorem fullWindowChar_phase (Y : ℝ) {R : ℕ}
    (θ : Fin R → FiniteProxyLabel d sites k₀ q → ℝ)
    (s : Fin (Q Y)) (v : {v // v ∈ words Y (1 / 2)})
    (x : {x // x ∈ Ioc (x0 Y) (ell Y - R)}) (ψ : Fin q)
    (hdQ : v.val ∣ Q Y) (hqQ : q ∣ Q Y / v.val) :
    (if startPhase hq Y s v.val x.val = ψ then
      fullWindowChar d sites k₀ hq Y (1 / 2) s
        (windowWithMarks (windowFromPair (words Y (1 / 2)) (x0 Y) (ell Y) R v x))
        (windowTheta d sites k₀ θ) else 0) =
      ∑ n ∈ probe Y, (sampleWeight Y s n : ℂ) *
        phaseTest d sites k₀ hq θ ψ.val (coverIndex v.val n + x.val) := by
  have hpoint (n : ℕ) : (sampleWeight Y s n : ℂ) *
      phaseTest d sites k₀ hq θ ψ.val (coverIndex v.val n + x.val) =
      if startPhase hq Y s v.val x.val = ψ then
        (sampleWeight Y s n : ℂ) * rectangleTest d sites k₀ hq θ (coverIndex v.val n + x.val)
      else 0 := by
    by_cases hz : sampleWeight Y s n = 0
    · simp only [hz, Complex.ofReal_zero, zero_mul, ite_self]
    · have hn : n % Q Y = s.val := by
        by_contra hnot
        exact hz (by simp [sampleWeight, classSample, hnot])
      have he := source_phase_restored hq Y s n v.val x.val
        (dilations_pos v.property) hdQ hqQ hn
      simp only [phaseTest, he, Fin.ext_iff, mul_ite, mul_zero]
  simp_rw [hpoint]
  split_ifs with h
  · unfold fullWindowChar
    apply sum_congr rfl
    intro n _
    congr 1
    exact fullCellTest_at_window d sites k₀ hq Y (1 / 2) θ n
      ⟨(v.val, x.val), mem_product.mpr ⟨v.property, x.property⟩⟩
  · simp only [sum_const_zero]

theorem phaseStartMean_eq (Y : ℝ) {R : ℕ}
    (θ : Fin R → FiniteProxyLabel d sites k₀ q → ℝ)
    (v : {v // v ∈ words Y (1 / 2)}) (ψ : Fin q)
    (hdQ : v.val ∣ Q Y) (hqQ : q ∣ Q Y / v.val) :
    (∑ s : Fin (Q Y), (initialWeight Y s : ℂ) *
      ((∑ x : {x // x ∈ Ioc (x0 Y) (ell Y - R)},
        if startPhase hq Y s v.val x.val = ψ then
          fullWindowChar d sites k₀ hq Y (1 / 2) s
            (windowWithMarks (windowFromPair (words Y (1 / 2)) (x0 Y) (ell Y) R v x))
            (windowTheta d sites k₀ θ) else 0) /
          ((ell Y - R - x0 Y : ℕ) : ℂ))) =
      sourcesStartMeanC Y R (phaseTest d sites k₀ hq θ ψ.val) v.val := by
  unfold sourcesStartMeanC
  simp_rw [← mul_div_assoc, ← sum_div]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp_rw [fullWindowChar_phase d sites k₀ hq Y θ _ v x ψ hdQ hqQ]
  exact class_mean_c_eq_assembly Y
    (fun n => phaseTest d sites k₀ hq θ ψ.val (coverIndex v.val n + x.val))

theorem targetKernel_at_window (Y : ℝ) {R : ℕ}
    (θ : Fin R → FiniteProxyLabel d sites k₀ q → ℝ) (s : Fin (Q Y))
    (v : {v // v ∈ words Y (1 / 2)})
    (x : {x // x ∈ Ioc (x0 Y) (ell Y - R)}) :
    targetKernel d sites k₀ hq Y (1 / 2) s
      (windowWithMarks (windowFromPair (words Y (1 / 2)) (x0 Y) (ell Y) R v x))
      (windowTheta d sites k₀ θ) =
      rectangleLimit d sites k₀ θ (startPhase hq Y s v.val x.val).val := by
  rw [show (startPhase hq Y s v.val x.val).val =
    (coverIndex v.val s.val + x.val) % q from rfl, rectangleLimit_mod]
  exact poissonKernel_window d sites k₀ hq Y (1 / 2) R s
    (arithToKernel (nullField (size (q := q) d sites k₀) Y))
    ⟨(v.val, x.val), mem_product.mpr ⟨v.property, x.property⟩⟩ θ

theorem phase_sourceStart_error_le (Y : ℝ) (R : ℕ) (hR : 0 < R)
    (hX : x0 Y < ell Y - R)
    (hphase : ∀ ξ : Fin q, ∀ v : ℕ, 0 < v → v ≤ D Y → ∀ j : ℕ,
      (∑ s : Fin (Q Y), initialWeight Y s *
        (if ξ.val = (coverIndex v s.val + j) % q then 1 else 0)) = 1 / (q : ℝ))
    (hdQ : ∀ v ∈ words Y (1 / 2), v ∣ Q Y)
    (hqQ : ∀ v ∈ words Y (1 / 2), q ∣ Q Y / v)
    (θ : Fin R → FiniteProxyLabel d sites k₀ q → ℝ) (ψ : Fin q) :
    (∑ v : {v // v ∈ words Y (1 / 2)},
      ‖sourcesStartMeanC Y R (phaseTest d sites k₀ hq θ ψ.val) v.val -
        rectangleLimit d sites k₀ θ ψ.val / (q : ℂ)‖) / M Y (1 / 2) ≤
      sourceError d sites k₀ hq Y R (windowTheta d sites k₀ θ) := by
  have hXc : 0 < Fintype.card {x // x ∈ Ioc (x0 Y) (ell Y - R)} := by
    simpa only [Fintype.card_coe, Nat.card_Ioc] using Nat.sub_pos_of_lt hX
  let chars := fun (s : Fin (Q Y)) (v : {v // v ∈ words Y (1 / 2)})
    (x : {x // x ∈ Ioc (x0 Y) (ell Y - R)}) =>
      fullWindowChar d sites k₀ hq Y (1 / 2) s
        (windowWithMarks (windowFromPair (words Y (1 / 2)) (x0 Y) (ell Y) R v x))
        (windowTheta d sites k₀ θ)
  have hj := phase_jensen hq hXc (initialWeight Y) (initial_weight_nonneg Y)
    (initial_weight_sum Y)
    (fun (s : Fin (Q Y)) (v : {v // v ∈ words Y (1 / 2)})
      (x : {x // x ∈ Ioc (x0 Y) (ell Y - R)}) => startPhase hq Y s v.val x.val) chars
    (fun ξ => rectangleLimit d sites k₀ θ ξ.val) ψ
    (fun v x => by
      simpa only [startPhase, Fin.ext_iff, eq_comm] using
        hphase ψ v.val (dilations_pos v.property) (dilations_le v.property) x.val)
  have hmeans (v : {v // v ∈ words Y (1 / 2)}) :=
    phaseStartMean_eq d sites k₀ hq Y θ v ψ (hdQ v.val v.property) (hqQ v.val v.property)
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
  simp_rw [targetKernel_at_window]

theorem phase_dilatations_error_tendsto (h26 : modelLemma26)
    (hprime : ∀ p ∈ sites, Nat.Prime p) {l : Filter ℝ} (hl : l ≤ atTop)
    (hex : Tendsto (ProxyPairClosure.classExcessMean (q := q) d sites k₀) l (𝓝 0))
    (R : ℕ) (hR : 0 < R)
    (θ : Fin R → FiniteProxyLabel d sites k₀ q → ℝ) (ψ : Fin q) :
    Tendsto (fun Y => LambertDigits.Probability.dilationError (phaseTest d sites k₀ hq θ ψ.val)
      (D Y) Y (rectangleLimit d sites k₀ θ ψ.val / (q : ℂ))) l (𝓝 0) := by
  have hs := sourceError_tendsto d sites k₀ hq h26 hprime hl hex R hR
    (fun _ => windowTheta d sites k₀ θ)
  have hp := positions_error_full_tendsto.mono_left hl
  apply squeeze_zero' (Eventually.of_forall fun Y => LambertDigits.Probability.dilation_error_nonneg _ _ _ _)
    ?_ (by simpa only [add_zero] using hs.add hp)
  filter_upwards [(eventually_ge_atTop (1 : ℝ)).filter_mono hl,
    eventually_four_Q_le_N.filter_mono hl, (minus_window_width_eventually R).filter_mono hl,
    (initial_phase_mean_eventually d sites k₀ hq hprime).filter_mono hl,
    (fixedPeriod_dvd_quotient_eventually q hq).filter_mono hl,
    (lambda_tendsto.eventually_ge_atTop 1).filter_mono hl,
    (nu_tendsto.eventually_ge_atTop 1).filter_mono hl]
    with Y hY hN hwide hphase hperiod hlam hnu
  have hX : x0 Y < ell Y - R := by omega
  apply (dilation_error_le_sources_start_error (phaseTest d sites k₀ hq θ ψ.val)
    (phaseTest_norm_le d sites k₀ hq θ ψ.val) hY
    (by linarith [Nat.cast_nonneg (α := ℝ) (Q Y)]) R hX _).trans
  apply add_le_add _ le_rfl
  apply phase_sourceStart_error_le d sites k₀ hq Y R hR hX hphase _ _ θ ψ
  · intro v hv
    exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos hv)
      ((dilations_le hv).trans (by nlinarith [D_pos Y]))
  · intro v hv
    exact hperiod v (dilations_pos hv) (dilations_le hv)

/-- Positive rectangular windows with a fixed phase, on the same scale set. -/
theorem rectangle_phase_scale_tendsto (h26 : modelLemma26)
    (hprime : ∀ p ∈ sites, Nat.Prime p) {Ys : Set ℝ}
    (hex : Tendsto (ProxyPairClosure.classExcessMean (q := q) d sites k₀)
      (atTop ⊓ 𝓟 Ys) (𝓝 0))
    (R : ℕ) (hR : 0 < R)
    (θ : Fin R → FiniteProxyLabel d sites k₀ q → ℝ) (ψ : Fin q) :
    Tendsto (LambertDigits.Digits.Laws.scaleMean (phaseTest d sites k₀ hq θ ψ.val))
      (atTop ⊓ 𝓟 Ys) (𝓝 (rectangleLimit d sites k₀ θ ψ.val / (q : ℂ))) :=
  undilation_on (phaseTest d sites k₀ hq θ ψ.val)
    (phaseTest_norm_le d sites k₀ hq θ ψ.val) Ys _
    (phase_dilatations_error_tendsto d sites k₀ hq h26 hprime inf_le_left hex R hR θ ψ)

#print axioms fullWindowChar_phase
#print axioms phase_sourceStart_error_le
#print axioms rectangle_phase_scale_tendsto

end LambertDigits.Binary.ProxyPhaseJensen
