import LambertDigits.Certificates.NaturalConnection
import LambertDigits.Certificates.NaturalData
import LambertDigits.Foundations.Canonical.Binary.ProxyPhaseJensen
import LambertDigits.Binary.ProxyFiniteWindow

/-! Fixed and signed windows from the genuine aggregated r=1 excess. -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology NNReal

namespace LambertDigits.Certificates
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
open LambertDigits.Binary LambertDigits.Binary.ProxyMarkTargets LambertDigits.Binary.ProxyArithmetic
open LambertDigits.Binary.ProxyPhaseCharacteristic LambertDigits.Binary.ProxyFullCount
open LambertDigits.Binary.ProxyWindowKernel LambertDigits.Binary.ProxyPhaseJensen
open LambertDigits.Binary.ProxyFiniteWindow LambertDigits.Binary.FiniteEncoding LambertDigits.Digits.Laws

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {a q : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k : ℕ) (hq : 0 < q)

theorem phase_dilatations_error_of_aggregated (h26 : modelLemma26)
    (hprime : ∀ p ∈ sites, Nat.Prime p)
    (hex : Tendsto (aggregatedExcessMean d sites k q) atTop (𝓝 0))
    (R : ℕ) (hR : 0 < R)
    (θ : Fin R → FiniteProxyLabel d sites k q → ℝ) (ψ : Fin q) :
    Tendsto (fun Y => LambertDigits.Probability.dilationError (phaseTest d sites k hq θ ψ.val)
      (D Y) Y (rectangleLimit d sites k θ ψ.val / (q : ℂ))) atTop (𝓝 0) := by
  have hs := sourceError_tendsto_of_aggregated d sites k hq h26 hprime le_rfl hex R hR
    (fun _ => windowTheta d sites k θ)
  have hp := positions_error_full_tendsto
  apply squeeze_zero' (Eventually.of_forall fun Y => LambertDigits.Probability.dilation_error_nonneg _ _ _ _)
    ?_ (by simpa only [add_zero] using hs.add hp)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_four_Q_le_N,
    minus_window_width_eventually R,
    initial_phase_mean_eventually d sites k hq hprime,
    fixedPeriod_dvd_quotient_eventually q hq,
    lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1]
    with Y hY hN hwide hphase hperiod hlam hnu
  have hX : x0 Y < ell Y - R := by omega
  apply (dilation_error_le_sources_start_error (phaseTest d sites k hq θ ψ.val)
    (phaseTest_norm_le d sites k hq θ ψ.val) hY
    (by linarith [Nat.cast_nonneg (α := ℝ) (Q Y)]) R hX _).trans
  apply add_le_add _ le_rfl
  apply phase_sourceStart_error_le d sites k hq Y R hR hX hphase _ _ θ ψ
  · intro v hv
    exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos hv)
      ((dilations_le hv).trans (by nlinarith [D_pos Y]))
  · intro v hv
    exact hperiod v (dilations_pos hv) (dilations_le hv)

theorem rectangle_phase_all_scales_of_aggregated (h26 : modelLemma26)
    (hprime : ∀ p ∈ sites, Nat.Prime p)
    (hex : Tendsto (aggregatedExcessMean d sites k q) atTop (𝓝 0))
    (R : ℕ) (hR : 0 < R)
    (θ : Fin R → FiniteProxyLabel d sites k q → ℝ) (ψ : Fin q) :
    Tendsto (scaleMean (phaseTest d sites k hq θ ψ.val)) atTop
      (𝓝 (rectangleLimit d sites k θ ψ.val / (q : ℂ))) := by
  have h := undilation_on (phaseTest d sites k hq θ ψ.val)
    (phaseTest_norm_le d sites k hq θ ψ.val) Set.univ _
    (by simpa using phase_dilatations_error_of_aggregated d sites k hq h26 hprime hex R hR θ ψ)
  simpa using h

/-- All finite signed windows for r=1, with the original phase modulus and the
literal source counts. This theorem does not assert the r>1 case. -/
theorem finiteProxyHittingAllScales_rOne_of_aggregated {c t : ℕ}
    (d : GeneralLocalData (c ^ t)) (sites : Finset ℕ) (k : ℕ) (ht : 0 < t)
    (h26 : modelLemma26) (hprime : ∀ p ∈ sites, Nat.Prime p)
    (hex : Tendsto (aggregatedExcessMean d sites k t) atTop (𝓝 0)) :
    FiniteProxyHittingAllScales (r := 1) d sites k := by
  unfold FiniteProxyHittingAllScales finiteProxyWindowMean finiteProxyWindowArgument
    finiteProxyCount finiteProxyWindowLimit finiteProxyRate
  generalize hperiod : phasePeriod 1 t = q
  have hqt : q = t := hperiod.symm.trans (LambertDigits.Binary.ProxyFiniteWindow.phasePeriod_one t)
  clear hperiod
  subst q
  simp only [Fin.sum_univ_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero]
  intro ψ hψ J θ
  let θ₀ : J → FiniteProxyLabel d sites k t → ℝ := fun j γ => θ j 0 γ
  have hrect := rectangle_phase_all_scales_of_aggregated d sites k ht h26 hprime hex
  have hh := (finset_phase_scale_tendsto d sites k ht le_rfl hrect J θ₀ ⟨ψ, hψ⟩).const_mul (t : ℂ)
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hcancel : (t : ℂ) * (finsetLimit d sites k J θ₀ ψ / (t : ℂ)) =
      finsetLimit d sites k J θ₀ ψ := by field_simp
  rw [hcancel] at hh
  have hcount (m : ℕ) (j : J) (γ : FiniteProxyLabel d sites k t) :
      Nat.card {n : ℕ // 0 < n ∧ proxyHeight 1 t n = (m : ℤ) + j.val ∧
        proxySubcell 1 t n = 0 ∧ finiteProxyLabelHolds d sites k t n γ} =
      allCount d sites k ht ((m : ℤ) + j.val) γ := by
    unfold allCount
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro n
    simp only [proxySubcell, Nat.mod_one, true_and,
      finiteProxyLabelHolds_iff d sites k ht]
  have hrate (j : J) (γ : FiniteProxyLabel d sites k t) :
      ((if Int.ModEq (t : ℤ) ((0 : ℤ) - 1 * ((ψ : ℤ) + j.val)) (-1 * γ.2.val)
        then Real.toNNReal ((t : ℝ) / 1 * finiteProxyDensity d sites k t γ) else 0 : ℝ≥0) : ℂ) =
      (if Int.ModEq (t : ℤ) ((ψ : ℤ) + j.val) γ.2.val then
        ((t : ℝ) * finiteProxyDensity d sites k t γ : ℂ) else 0) := by
    simp only [binary_rate_congruence]
    split_ifs
    · simp only [div_one,
        Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) (finiteProxyDensity_nonneg _ _ _ _ _)),
        Complex.ofReal_mul, Complex.ofReal_natCast]
    · rfl
  have hmean (Y : ℝ) :
      (t : ℂ) / (Y : ℂ) * ∑ m ∈ phasePositions t ψ Y,
        phaseChar (∑ j : J, ∑ γ : FiniteProxyLabel d sites k t,
          θ j 0 γ * (allCount d sites k ht ((m : ℤ) + j.val) γ : ℝ)) =
      (t : ℂ) * scaleMean (finsetPhaseTest d sites k ht J θ₀ ψ) Y := by
    unfold scaleMean finsetPhaseTest finsetTest phasePositions
    rw [sum_filter]
    simp only [θ₀, ite_mul, zero_mul]
    ring
  simp only [hcount, hrate]
  simpa only [← hmean, finsetLimit, θ₀] using hh

#print axioms finiteProxyHittingAllScales_rOne_of_aggregated

end LambertDigits.Certificates
