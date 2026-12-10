import LambertDigits.Poisson.Hits.WindowTauDeletion
import LambertDigits.Poisson.Hits.CouplingTau

/-!
# Marked restoration of all inner sources

The original joint model is transferred to the complete inner
arithmetic list. Every absolute value precedes averaging over
windows and initial classes.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

set_option backward.isDefEq.respectTransparency false

private theorem tau_window_mean_sum_swap {W N : Type*}
    (V : Finset W) (T : Finset N) (p : N → ℝ) (f : N → W → ℝ) :
    (∑ w ∈ V, ∑ n ∈ T, p n * f n w) / V.card =
      ∑ n ∈ T, p n * ((∑ w ∈ V, f n w) / V.card) := by
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro n _
  rw [← mul_sum, mul_div_assoc]

def fullInnerTauWindowChar (Y eta : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (s : Fin (Q Y)) {r : ℕ} (v : Fin r → Fin (J Y eta * TauArray.G R))
    (theta : Fin r → ℝ) : ℂ :=
  ∑ n ∈ probe Y, (sampleWeight Y s n : ℂ) *
    windowVectorTest theta (fun j =>
      ReadField.hits (TauArray.fullArithList Y eta R hR s n) (v j))

def tauInnerWindowError (Y eta : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (F : LambertDigits.Arithmetic.Model.ReadField (Fin (Q Y)) (J Y eta * TauArray.G R) (k Y))
    (theta : Fin (R * TauArray.G R) → ℝ) : ℝ :=
  ∑ s : Fin (Q Y), F.π s *
    ((∑ v ∈ markedWindowFamily (words Y eta) (x0 Y) (ell Y) R (TauArray.G R),
      ‖(arithToKernel F).windowChar s v theta - fullInnerTauWindowChar Y eta R hR s v theta‖) /
      (markedWindowFamily (words Y eta) (x0 Y) (ell Y) R (TauArray.G R)).card)

theorem tau_inner_window_error_nonneg (Y eta : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (F : LambertDigits.Arithmetic.Model.ReadField (Fin (Q Y)) (J Y eta * TauArray.G R) (k Y))
    (theta : Fin (R * TauArray.G R) → ℝ) :
    0 ≤ tauInnerWindowError Y eta R hR F theta := by
  apply sum_nonneg
  intro s _
  exact mul_nonneg (F.π_nonneg s)
    (div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _))

theorem tau_window_char_inner_sources_le (Y eta : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y eta, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y eta, d ≤ P Y)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (s : Fin (Q Y)) {r : ℕ} (v : Fin r → Fin (J Y eta * TauArray.G R))
    (theta : Fin r → ℝ) :
    ‖(arithToKernel (TauArray.kernelField Y eta R hR (goodClass Y) K)).windowChar s v theta -
      fullInnerTauWindowChar Y eta R hR s v theta‖ ≤
      2 * TauArray.classesError Y s +
      ∑ n ∈ probe Y, sampleWeight Y s n *
        ‖windowVectorTest theta (fun j =>
            ReadField.hits (TauArray.arithList Y eta R hR (goodClass Y) s n) (v j)) -
          windowVectorTest theta (fun j =>
            ReadField.hits (TauArray.fullArithList Y eta R hR s n) (v j))‖ := by
  have h1 := tau_window_char_coupling_le Y eta R hR K hdQ hdP hPU s v theta
  have h2 := norm_sum_mul_sub_sum_mul_le (probe Y) (sampleWeight Y s)
    (fun n _ => sample_weight_nonneg Y s n)
    (fun n => windowVectorTest theta (fun j =>
      ReadField.hits (TauArray.arithList Y eta R hR (goodClass Y) s n) (v j)))
    (fun n => windowVectorTest theta (fun j =>
      ReadField.hits (TauArray.fullArithList Y eta R hR s n) (v j)))
  have ht := norm_sub_le_norm_sub_add_norm_sub
    ((arithToKernel (TauArray.kernelField Y eta R hR (goodClass Y) K)).windowChar s v theta)
    (retainedTauWindowChar Y eta R hR s v theta)
    (fullInnerTauWindowChar Y eta R hR s v theta)
  change ‖retainedTauWindowChar Y eta R hR s v theta -
    fullInnerTauWindowChar Y eta R hR s v theta‖ ≤ _ at h2
  linarith

theorem tau_inner_window_error_le_transfer (Y eta : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y eta, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y eta, d ≤ P Y)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hV : 0 < (markedWindowFamily (words Y eta) (x0 Y) (ell Y) R (TauArray.G R)).card)
    (theta : Fin (R * TauArray.G R) → ℝ) :
    tauInnerWindowError Y eta R hR (TauArray.kernelField Y eta R hR (goodClass Y) K) theta ≤
      2 * TauArray.comparisonError Y + tauDeletionMean Y eta R hR (windowVectorTest theta) := by
  let V := markedWindowFamily (words Y eta) (x0 Y) (ell Y) R (TauArray.G R)
  have hVne : (V.card : ℝ) ≠ 0 := by exact_mod_cast hV.ne'
  have hs (s : Fin (Q Y)) :
      (∑ v ∈ V,
        ‖(arithToKernel (TauArray.kernelField Y eta R hR (goodClass Y) K)).windowChar s v theta -
          fullInnerTauWindowChar Y eta R hR s v theta‖) / V.card ≤
      2 * TauArray.classesError Y s +
      ∑ n ∈ probe Y, sampleWeight Y s n *
        tauDeletionWindowError Y eta R hR (windowVectorTest theta) s n := by
    have hh := div_le_div_of_nonneg_right
      (sum_le_sum fun v (_hv : v ∈ V) =>
        tau_window_char_inner_sources_le Y eta R hR K hdQ hdP hPU s v theta)
      (Nat.cast_nonneg V.card : (0 : ℝ) ≤ V.card)
    simp only [sum_add_distrib, add_div] at hh
    rw [tau_window_mean_sum_swap] at hh
    simpa only [sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hVne,
      tauDeletionWindowError, V] using hh
  have hc : (∑ s : Fin (Q Y), initialWeight Y s * (2 * TauArray.classesError Y s)) =
      2 * TauArray.comparisonError Y := by
    calc
      _ = 2 * ∑ s : Fin (Q Y), initialWeight Y s * TauArray.classesError Y s := by
        rw [mul_sum]
        apply sum_congr rfl
        intro s _
        ring
      _ = _ := by rw [TauArray.classes_error_mean]
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s *
        (2 * TauArray.classesError Y s +
          ∑ n ∈ probe Y, sampleWeight Y s n *
            tauDeletionWindowError Y eta R hR (windowVectorTest theta) s n) := by
      exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hs s) (initial_weight_nonneg Y s)
    _ = _ := by
      simp only [mul_add, sum_add_distrib]
      rw [hc]
      rfl

theorem tau_inner_window_error_le (Y eta : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y eta, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y eta, d ≤ P Y)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hJ : 0 < J Y eta) (hbreit : 2 * R ≤ ell Y - x0 Y)
    (theta : Fin (R * TauArray.G R) → ℝ) :
    tauInnerWindowError Y eta R hR (TauArray.kernelField Y eta R hR (goodClass Y) K) theta ≤
      2 * TauArray.comparisonError Y + 2 * badClassMass Y + 4 * R * deletionMass Y eta := by
  have hd := window_family_density (words Y eta) (x0 Y) (ell Y) R hR hbreit
  have hJr : (0 : ℝ) < J Y eta := by exact_mod_cast hJ
  have hV : 0 < (markedWindowFamily (words Y eta) (x0 Y) (ell Y) R (TauArray.G R)).card := by
    rw [card_marked_window_family _ _ _ _ _ (TauArray.G_pos R hR)]
    have hh : (0 : ℝ) < (windowFamily (words Y eta) (x0 Y) (ell Y) R).card :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * J Y eta) hd
    exact_mod_cast hh
  have ht := tau_inner_window_error_le_transfer Y eta R hR K hdQ hdP hPU hV theta
  have hl := tau_deletion_mean_le Y eta R hR hJ hbreit K (windowVectorTest theta)
    (fun v => (norm_window_vector_test theta v).le)
  linarith

#print axioms tau_window_char_inner_sources_le
#print axioms tau_inner_window_error_le

end LambertDigits.Poisson.Hits
