import LambertDigits.Certificates.PureExcessRestorationInner

/-! Norm-first transfer from the coupled field to all actual sources. -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates.PureDirectRestoration
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
open LambertDigits.Binary PureDirectTargets PureDirectLoss PureDirectArithmetic PureDirectModel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {a r t : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ)
  (ht : 0 < t) (hq : 0 < phasePeriod r t)

def outsideWindowError (Y η : ℝ) (R : ℕ)
    (θ : Fin (R*size (r:=r) (t:=t) d sites k₀) → ℝ)
    (s : Fin (Q Y)) (n : ℕ) : ℝ :=
  (∑ v ∈ markedWindowFamily (words Y η) (r*x0 Y) (r*ell Y) R
      (size (r:=r) (t:=t) d sites k₀),
    ‖windowVectorTest θ (fun j =>
        ReadField.hits (fullArithList d sites k₀ hq Y η s n) (v j))-
      windowVectorTest θ (fun j => PureDirectWindows.fullCellCount d sites k₀ Y η n (v j))‖) /
    (markedWindowFamily (words Y η) (r*x0 Y) (r*ell Y) R
      (size (r:=r) (t:=t) d sites k₀)).card

def outsideWindowMean (Y η : ℝ) (R : ℕ)
    (θ : Fin (R*size (r:=r) (t:=t) d sites k₀) → ℝ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s * ∑ n ∈ probe Y,
    sampleWeight Y s n * outsideWindowError d sites k₀ hq Y η R θ s n

private theorem window_mean_swap {W N : Type*}
    (V : Finset W) (T : Finset N) (p : N → ℝ) (f : N → W → ℝ) :
    (∑ w ∈ V, ∑ n ∈ T, p n * f n w) / V.card =
      ∑ n ∈ T, p n * ((∑ w ∈ V, f n w) / V.card) := by
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro n _
  rw [← mul_sum, mul_div_assoc]

theorem fullWindowChar_difference_le (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hdQ : ∀ v ∈ words Y η, v ∣ Q Y)
    (hdP : ∀ v ∈ words Y η, v ≤ P Y)
    (hcover : ∀ v ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / v)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) (s : Fin (Q Y)) {R : ℕ}
    (v : Fin R → Fin (cellCount r Y η * size (r := r) (t := t) d sites k₀)) (θ : Fin R → ℝ) :
    ‖(arithToKernel (field d sites k₀ ht hq Y η (goodClass Y) K)).windowChar s v θ -
      PureDirectWindows.fullWindowChar d sites k₀ Y η s v θ‖ ≤
      2 * (4 / lambda Y ^ 4 + ∑ n ∈ probe Y,
        sampleWeight Y s n * (if remainderCapping Y n then 1 else 0)) +
      (∑ n ∈ probe Y, sampleWeight Y s n *
        ‖windowVectorTest θ (fun j =>
            ReadField.hits (arithList d sites k₀ hq Y η (goodClass Y) s n) (v j)) -
          windowVectorTest θ (fun j =>
            ReadField.hits (fullArithList d sites k₀ hq Y η s n) (v j))‖) +
      ∑ n ∈ probe Y, sampleWeight Y s n *
        ‖windowVectorTest θ (fun j =>
            ReadField.hits (fullArithList d sites k₀ hq Y η s n) (v j)) -
          windowVectorTest θ (fun j => PureDirectWindows.fullCellCount d sites k₀ Y η n (v j))‖ := by
  let a := (arithToKernel (field d sites k₀ ht hq Y η (goodClass Y) K)).windowChar s v θ
  let b := keptWindowChar d sites k₀ hq Y η (goodClass Y) s v θ
  let c := fullInnerWindowChar d sites k₀ hq Y η s v θ
  let e := PureDirectWindows.fullWindowChar d sites k₀ Y η s v θ
  have h1 := window_char_coupling_le d sites k₀ ht hq Y η (goodClass Y) K
    hdQ hdP hcover hPU s v θ
  have h2 := norm_sum_mul_sub_sum_mul_le (probe Y) (sampleWeight Y s)
    (fun n _ => sample_weight_nonneg Y s n)
    (fun n => windowVectorTest θ (fun j =>
      ReadField.hits (arithList d sites k₀ hq Y η (goodClass Y) s n) (v j)))
    (fun n => windowVectorTest θ (fun j =>
      ReadField.hits (fullArithList d sites k₀ hq Y η s n) (v j)))
  have h3 := norm_sum_mul_sub_sum_mul_le (probe Y) (sampleWeight Y s)
    (fun n _ => sample_weight_nonneg Y s n)
    (fun n => windowVectorTest θ (fun j =>
      ReadField.hits (fullArithList d sites k₀ hq Y η s n) (v j)))
    (fun n => windowVectorTest θ (fun j => PureDirectWindows.fullCellCount d sites k₀ Y η n (v j)))
  have ht1 := norm_sub_le_norm_sub_add_norm_sub a b c
  have ht2 := norm_sub_le_norm_sub_add_norm_sub a c e
  change ‖a - b‖ ≤ _ at h1
  change ‖b - c‖ ≤ _ at h2
  change ‖c - e‖ ≤ _ at h3
  change ‖a - e‖ ≤ _
  linarith

theorem restorationError_transfer (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hdQ : ∀ v ∈ words Y η, v ∣ Q Y)
    (hdP : ∀ v ∈ words Y η, v ≤ P Y)
    (hcover : ∀ v ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / v)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) (R : ℕ)
    (hV : 0 < (markedWindowFamily (words Y η) (r*x0 Y) (r*ell Y) R (size (r := r) (t := t) d sites k₀)).card)
    (θ : Fin (R * size (r := r) (t := t) d sites k₀) → ℝ) :
    PureDirectWindows.restorationError d sites k₀ Y η (field d sites k₀ ht hq Y η (goodClass Y) K) R θ ≤
      2 * (4 / lambda Y ^ 4 + restCapMass Y) +
        deletionMean d sites k₀ hq Y η R (windowVectorTest θ) +
        outsideWindowMean d sites k₀ hq Y η R θ := by
  let V := markedWindowFamily (words Y η) (r*x0 Y) (r*ell Y) R (size (r := r) (t := t) d sites k₀)
  have hVne : (V.card : ℝ) ≠ 0 := by exact_mod_cast hV.ne'
  have hs (s : Fin (Q Y)) :
      (∑ v ∈ V,
        ‖(arithToKernel (field d sites k₀ ht hq Y η (goodClass Y) K)).windowChar s v θ -
          PureDirectWindows.fullWindowChar d sites k₀ Y η s v θ‖) / V.card ≤
      2 * (4 / lambda Y ^ 4 +
        ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0)) +
      (∑ n ∈ probe Y, sampleWeight Y s n *
        deletionWindowError d sites k₀ hq Y η R (windowVectorTest θ) s n) +
      ∑ n ∈ probe Y, sampleWeight Y s n * outsideWindowError d sites k₀ hq Y η R θ s n := by
    have hh := div_le_div_of_nonneg_right
      (sum_le_sum fun v (_hv : v ∈ V) =>
        fullWindowChar_difference_le d sites k₀ ht hq Y η K hdQ hdP hcover hPU s v θ)
      (Nat.cast_nonneg V.card : (0 : ℝ) ≤ V.card)
    simp only [sum_add_distrib, add_div] at hh
    rw [window_mean_swap, window_mean_swap] at hh
    simpa only [sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hVne,
      deletionWindowError, outsideWindowError, V] using hh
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
          deletionWindowError d sites k₀ hq Y η R (windowVectorTest θ) s n) +
        ∑ n ∈ probe Y, sampleWeight Y s n * outsideWindowError d sites k₀ hq Y η R θ s n) := by
      exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hs s) (initial_weight_nonneg Y s)
    _ = _ := by
      simpa only [mul_add, sum_add_distrib, deletionMean, outsideWindowMean] using
        congrArg (fun z : ℝ => z + deletionMean d sites k₀ hq Y η R (windowVectorTest θ) +
          outsideWindowMean d sites k₀ hq Y η R θ) hc

#print axioms fullWindowChar_difference_le
#print axioms restorationError_transfer

end LambertDigits.Certificates.PureDirectRestoration
