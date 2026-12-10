import LambertDigits.Foundations.Canonical.Poisson_Hits.RecoveryTauInnerBound
import LambertDigits.Foundations.Canonical.Poisson_Hits.OutsideWindowTau

/-!
# Complete marked sources in absolute conditional mean

The entire fiber of hTau is restored, including all exterior sources.
The strong norm sum is controlled by the inner error and the exterior
window costs that have already been averaged.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

set_option backward.isDefEq.respectTransparency false

private theorem tau_sources_mean_sum_swap {W N : Type*}
    (V : Finset W) (T : Finset N) (p : N → ℝ) (f : N → W → ℝ) :
    (∑ w ∈ V, ∑ n ∈ T, p n * f n w) / V.card =
      ∑ n ∈ T, p n * ((∑ w ∈ V, f n w) / V.card) := by
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro n _
  rw [← mul_sum, mul_div_assoc]

def fullTauWindowChar (Y eta : ℝ) (R : ℕ) (s : Fin (Q Y))
    {r : ℕ} (v : Fin r → Fin (J Y eta * TauArray.G R)) (theta : Fin r → ℝ) : ℂ :=
  ∑ n ∈ probe Y, (sampleWeight Y s n : ℂ) *
    windowVectorTest theta (fun j => fullTauCount Y eta R n (v j))

def tauSourcesPoissonError (Y : ℝ) (R : ℕ) (_hR : 1 ≤ R)
    (theta : Fin R → LambertDigits.Digits.Laws.OddResidue R → ℝ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s *
    ((∑ v ∈ tauWindowFamily Y R,
      ‖fullTauWindowChar Y (1 / 2) R s v (tauWindowTheta R theta) -
        LambertDigits.Digits.Laws.poissonTau LambertDigits.Digits.Laws.elementaryMarkDensity R theta‖) /
      (tauWindowFamily Y R).card)

theorem tau_sources_poisson_error_nonneg (Y : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (theta : Fin R → LambertDigits.Digits.Laws.OddResidue R → ℝ) :
    0 ≤ tauSourcesPoissonError Y R hR theta := by
  apply sum_nonneg
  intro s _
  exact mul_nonneg (initial_weight_nonneg Y s)
    (div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _))

theorem tau_window_char_full_sources_le (Y : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (theta : Fin R → LambertDigits.Digits.Laws.OddResidue R → ℝ) (s : Fin (Q Y))
    (v : Fin (R * TauArray.G R) → Fin (J Y (1 / 2) * TauArray.G R)) :
    ‖fullTauWindowChar Y (1 / 2) R s v (tauWindowTheta R theta) -
      LambertDigits.Digits.Laws.poissonTau LambertDigits.Digits.Laws.elementaryMarkDensity R theta‖ ≤
      ‖fullInnerTauWindowChar Y (1 / 2) R hR s v (tauWindowTheta R theta) -
        LambertDigits.Digits.Laws.poissonTau LambertDigits.Digits.Laws.elementaryMarkDensity R theta‖ +
      ∑ n ∈ probe Y, sampleWeight Y s n *
        ‖windowVectorTest (tauWindowTheta R theta) (fun j =>
            ReadField.hits (TauArray.fullArithList Y (1 / 2) R hR s n) (v j)) -
          windowVectorTest (tauWindowTheta R theta) (fun j =>
            fullTauCount Y (1 / 2) R n (v j))‖ := by
  have hdiff := norm_sum_mul_sub_sum_mul_le (probe Y) (sampleWeight Y s)
    (fun n _ => sample_weight_nonneg Y s n)
    (fun n => windowVectorTest (tauWindowTheta R theta) (fun j =>
      ReadField.hits (TauArray.fullArithList Y (1 / 2) R hR s n) (v j)))
    (fun n => windowVectorTest (tauWindowTheta R theta) (fun j =>
      fullTauCount Y (1 / 2) R n (v j)))
  change ‖fullInnerTauWindowChar Y (1 / 2) R hR s v (tauWindowTheta R theta) -
    fullTauWindowChar Y (1 / 2) R s v (tauWindowTheta R theta)‖ ≤ _ at hdiff
  have ht := norm_sub_le_norm_sub_add_norm_sub
    (fullTauWindowChar Y (1 / 2) R s v (tauWindowTheta R theta))
    (fullInnerTauWindowChar Y (1 / 2) R hR s v (tauWindowTheta R theta))
    (LambertDigits.Digits.Laws.poissonTau LambertDigits.Digits.Laws.elementaryMarkDensity R theta)
  rw [norm_sub_rev (fullTauWindowChar Y (1 / 2) R s v (tauWindowTheta R theta))
    (fullInnerTauWindowChar Y (1 / 2) R hR s v (tauWindowTheta R theta))] at ht
  linarith

theorem tau_sources_poisson_error_le (Y : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (theta : Fin R → LambertDigits.Digits.Laws.OddResidue R → ℝ) :
    tauSourcesPoissonError Y R hR theta ≤
      tauInnerPoissonError Y R hR LambertDigits.Digits.Laws.elementaryMarkDensity theta +
      tauOutsideWindowMean Y (1 / 2) R hR (tauWindowTheta R theta) := by
  let V := tauWindowFamily Y R
  have hs (s : Fin (Q Y)) :
      (∑ v ∈ V, ‖fullTauWindowChar Y (1 / 2) R s v (tauWindowTheta R theta) -
        LambertDigits.Digits.Laws.poissonTau LambertDigits.Digits.Laws.elementaryMarkDensity R theta‖) / V.card ≤
      (∑ v ∈ V, ‖fullInnerTauWindowChar Y (1 / 2) R hR s v (tauWindowTheta R theta) -
        LambertDigits.Digits.Laws.poissonTau LambertDigits.Digits.Laws.elementaryMarkDensity R theta‖) / V.card +
      ∑ n ∈ probe Y, sampleWeight Y s n *
        tauOutsideWindowError Y (1 / 2) R hR (tauWindowTheta R theta) s n := by
    have hh := div_le_div_of_nonneg_right
      (sum_le_sum fun v (_hv : v ∈ V) => tau_window_char_full_sources_le Y R hR theta s v)
      (Nat.cast_nonneg V.card : (0 : ℝ) ≤ V.card)
    simp only [sum_add_distrib, add_div] at hh
    rw [tau_sources_mean_sum_swap] at hh
    simpa only [tauOutsideWindowError, V, tauWindowFamily, markedWindowFamily, J, M] using hh
  unfold tauSourcesPoissonError tauInnerPoissonError tauOutsideWindowMean
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro s _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hs s) (initial_weight_nonneg Y s)

#print axioms tau_window_char_full_sources_le
#print axioms tau_sources_poisson_error_le

end LambertDigits.Poisson.Hits
