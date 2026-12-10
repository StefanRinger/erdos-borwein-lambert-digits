import LambertDigits.Poisson.Hits.WindowPlusMean
import LambertDigits.Poisson.Hits.CouplingPlus
import LambertDigits.Foundations.Canonical.Poisson_Hits.OutsideWindowPlus

/-!
# From the coupled plus model to all arithmetic sources

The norm is taken for each initial class and each window before averaging.
Coupling errors, deleted incidences, bad classes and exterior sources are
paid for separately. All original classes and all dilations in the half
interval retain their weights.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

private theorem window_mean_sum_swap {W N : Type*}
    (V : Finset W) (T : Finset N) (p : N → ℝ) (f : N → W → ℝ) :
    (∑ w ∈ V, ∑ n ∈ T, p n * f n w) / V.card =
      ∑ n ∈ T, p n * ((∑ w ∈ V, f n w) / V.card) := by
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro n _
  rw [← mul_sum, mul_div_assoc]

/-- Conditional arithmetic characteristic function of all positive sources. -/
def fullPlusWindowChar (Y eta : ℝ) (s : Fin (Q Y)) {R : ℕ}
    (v : Fin R → Fin (J Y eta)) (theta : Fin R → ℝ) : ℂ :=
  ∑ n ∈ probe Y, (sampleWeight Y s n : ℂ) *
    windowVectorTest theta (fun j => fullPlusCount Y eta n (v j))

/-- The strong original class- and window-weighted restoration error. -/
def plusSourcesWindowError (Y eta : ℝ)
    (F : LambertDigits.Arithmetic.Model.ReadField (Fin (Q Y)) (J Y eta) (k Y))
    (R : ℕ) (theta : Fin R → ℝ) : ℝ :=
  ∑ s : Fin (Q Y), F.π s *
    ((∑ v ∈ windowFamily (words Y eta) (x0 Y) (ell Y) R,
      ‖(arithToKernel F).windowChar s v theta - fullPlusWindowChar Y eta s v theta‖) /
      (windowFamily (words Y eta) (x0 Y) (ell Y) R).card)

theorem plus_sources_window_error_nonneg (Y eta : ℝ)
    (F : LambertDigits.Arithmetic.Model.ReadField (Fin (Q Y)) (J Y eta) (k Y))
    (R : ℕ) (theta : Fin R → ℝ) : 0 ≤ plusSourcesWindowError Y eta F R theta := by
  apply sum_nonneg
  intro s _
  exact mul_nonneg (F.π_nonneg s)
    (div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _))

/-- Per-window comparison before either class or window averaging. -/
theorem plus_window_char_sources_le (Y eta : ℝ)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y eta, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y eta, d ≤ P Y)
    (hcover : ∀ d ∈ words Y eta, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (s : Fin (Q Y)) {R : ℕ} (v : Fin R → Fin (J Y eta)) (theta : Fin R → ℝ) :
    ‖(arithToKernel (PaperArray.kernelField Y eta (goodClass Y) K)).windowChar s v theta -
      fullPlusWindowChar Y eta s v theta‖ ≤
      2 * (4 / lambda Y ^ 4 +
        ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0)) +
      (∑ n ∈ probe Y, sampleWeight Y s n *
        ‖windowVectorTest theta (fun j =>
            ReadField.hits (PaperArray.arithList Y eta (goodClass Y) s n) (v j)) -
          windowVectorTest theta (fun j =>
            ReadField.hits (PaperArray.fullArithList Y eta s n) (v j))‖) +
      ∑ n ∈ probe Y, sampleWeight Y s n *
        ‖windowVectorTest theta (fun j =>
            ReadField.hits (PaperArray.fullArithList Y eta s n) (v j)) -
          windowVectorTest theta (fun j => fullPlusCount Y eta n (v j))‖ := by
  let a := (arithToKernel (PaperArray.kernelField Y eta (goodClass Y) K)).windowChar s v theta
  let b := retainedPlusWindowChar Y eta (goodClass Y) s v theta
  let c := ∑ n ∈ probe Y, (sampleWeight Y s n : ℂ) *
    windowVectorTest theta (fun j =>
      ReadField.hits (PaperArray.fullArithList Y eta s n) (v j))
  let e := fullPlusWindowChar Y eta s v theta
  have h1 := plus_window_char_coupling_le Y eta (goodClass Y) K
    hdQ hdP hcover hPU s v theta
  have h2 := norm_sum_mul_sub_sum_mul_le (probe Y) (sampleWeight Y s)
    (fun n _ => sample_weight_nonneg Y s n)
    (fun n => windowVectorTest theta (fun j =>
      ReadField.hits (PaperArray.arithList Y eta (goodClass Y) s n) (v j)))
    (fun n => windowVectorTest theta (fun j =>
      ReadField.hits (PaperArray.fullArithList Y eta s n) (v j)))
  have h3 := norm_sum_mul_sub_sum_mul_le (probe Y) (sampleWeight Y s)
    (fun n _ => sample_weight_nonneg Y s n)
    (fun n => windowVectorTest theta (fun j =>
      ReadField.hits (PaperArray.fullArithList Y eta s n) (v j)))
    (fun n => windowVectorTest theta (fun j => fullPlusCount Y eta n (v j)))
  have ht1 := norm_sub_le_norm_sub_add_norm_sub a b c
  have ht2 := norm_sub_le_norm_sub_add_norm_sub a c e
  change ‖a - b‖ ≤ _ at h1
  change ‖b - c‖ ≤ _ at h2
  change ‖c - e‖ ≤ _ at h3
  change ‖a - e‖ ≤ _
  linarith

/-- Averaging the conditional errors creates exactly the original
exceptional-class mass, never a factor equal to the number of words. -/
theorem plus_sources_window_error_le_transfer (Y eta : ℝ)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y eta, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y eta, d ≤ P Y)
    (hcover : ∀ d ∈ words Y eta, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (R : ℕ) (hV : 0 < (windowFamily (words Y eta) (x0 Y) (ell Y) R).card)
    (theta : Fin R → ℝ) :
    plusSourcesWindowError Y eta (PaperArray.kernelField Y eta (goodClass Y) K) R theta ≤
      2 * (4 / lambda Y ^ 4 + restCapMass Y) +
      plusDeletionMean Y eta R (windowVectorTest theta) +
      plusOutsideWindowMean Y eta R theta := by
  let V := windowFamily (words Y eta) (x0 Y) (ell Y) R
  have hVne : (V.card : ℝ) ≠ 0 := by exact_mod_cast hV.ne'
  have hs (s : Fin (Q Y)) :
      (∑ v ∈ V,
        ‖(arithToKernel (PaperArray.kernelField Y eta (goodClass Y) K)).windowChar s v theta -
          fullPlusWindowChar Y eta s v theta‖) / V.card ≤
      2 * (4 / lambda Y ^ 4 +
        ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0)) +
      (∑ n ∈ probe Y, sampleWeight Y s n *
        plusDeletionWindowError Y eta R (windowVectorTest theta) s n) +
      ∑ n ∈ probe Y, sampleWeight Y s n * plusOutsideWindowError Y eta R theta s n := by
    have hh := div_le_div_of_nonneg_right
      (sum_le_sum fun v (_hv : v ∈ V) =>
        plus_window_char_sources_le Y eta K hdQ hdP hcover hPU s v theta)
      (Nat.cast_nonneg V.card : (0 : ℝ) ≤ V.card)
    simp only [sum_add_distrib, add_div] at hh
    rw [window_mean_sum_swap, window_mean_sum_swap] at hh
    simpa only [sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hVne,
      plusDeletionWindowError, plusOutsideWindowError, V] using hh
  have hrest : (∑ s : Fin (Q Y), initialWeight Y s *
      ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then (1 : ℝ) else 0)) =
      restCapMass Y := by
    rw [class_mean_eq_assembly]
    unfold restCapMass
    apply sum_congr rfl
    intro n _
    congr 1
    by_cases h : remainderCapping Y n <;>
      simp only [remainderCapping] at h <;>
      simp only [remainderCapping, h, if_true, if_false]
  have hc : (∑ s : Fin (Q Y), initialWeight Y s *
      (2 * (4 / lambda Y ^ 4 +
        ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0)))) =
      2 * (4 / lambda Y ^ 4 + restCapMass Y) := by
    calc
      _ = ∑ s : Fin (Q Y), 2 * (initialWeight Y s * (4 / lambda Y ^ 4) +
          initialWeight Y s *
            ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0)) := by
        apply sum_congr rfl
        intro s _
        ring
      _ = 2 * ((∑ s : Fin (Q Y), initialWeight Y s) * (4 / lambda Y ^ 4) +
          ∑ s : Fin (Q Y), initialWeight Y s *
            ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0)) := by
        rw [← mul_sum, sum_add_distrib, ← sum_mul]
      _ = _ := by rw [initial_weight_sum, one_mul, hrest]
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s *
        (2 * (4 / lambda Y ^ 4 +
          ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0)) +
        (∑ n ∈ probe Y, sampleWeight Y s n *
          plusDeletionWindowError Y eta R (windowVectorTest theta) s n) +
        ∑ n ∈ probe Y, sampleWeight Y s n * plusOutsideWindowError Y eta R theta s n) := by
      exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hs s) (initial_weight_nonneg Y s)
    _ = _ := by
      simpa only [mul_add, sum_add_distrib, plusDeletionMean,
        plusOutsideWindowMean] using
        congrArg (fun z : ℝ => z + plusDeletionMean Y eta R (windowVectorTest theta) +
          plusOutsideWindowMean Y eta R theta) hc

/-- Complete finite restoration bound for every positive window length. -/
theorem plus_sources_window_error_le (Y eta : ℝ)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y eta, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y eta, d ≤ P Y)
    (hcover : ∀ d ∈ words Y eta, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (R : ℕ) (hR : 0 < R) (hJ : 0 < J Y eta)
    (hbreit : 2 * R ≤ ell Y - x0 Y) (theta : Fin R → ℝ) :
    plusSourcesWindowError Y eta (PaperArray.kernelField Y eta (goodClass Y) K) R theta ≤
      2 * (4 / lambda Y ^ 4 + restCapMass Y) + 2 * badClassMass Y +
        4 * R * deletionMass Y eta + 4 * R * PaperArray.outsideMean Y eta := by
  have hd := window_family_density (words Y eta) (x0 Y) (ell Y) R hR hbreit
  have hJr : (0 : ℝ) < J Y eta := by exact_mod_cast hJ
  have hV : 0 < (windowFamily (words Y eta) (x0 Y) (ell Y) R).card := by
    have hh : (0 : ℝ) < (windowFamily (words Y eta) (x0 Y) (ell Y) R).card :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * J Y eta) hd
    exact_mod_cast hh
  have ht := plus_sources_window_error_le_transfer Y eta K hdQ hdP hcover hPU R hV theta
  have hl := plus_deletion_mean_le Y eta R hR hJ hbreit K (windowVectorTest theta)
    (fun v => (norm_window_vector_test theta v).le)
  have ha := plus_outside_window_mean_le Y eta R hR hJ hbreit theta
  linarith

#print axioms plus_window_char_sources_le
#print axioms plus_sources_window_error_le

end LambertDigits.Poisson.Hits
