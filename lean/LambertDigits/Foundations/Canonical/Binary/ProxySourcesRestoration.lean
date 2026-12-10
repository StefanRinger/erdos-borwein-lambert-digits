import LambertDigits.Foundations.Canonical.Binary.ProxyRecovery
import LambertDigits.Foundations.Canonical.Binary.ProxyFullCount
import LambertDigits.Foundations.Canonical.Poisson_Hits.RecoveryMinusBound

/-!
# The full finite-mark proxy law before de-dilation

Every source is restored in the original weighted initial classes. The
norm precedes both class and window averaging. The target still depends
on the initial phase of each height window.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary.ProxySourceBound
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
open ProxyMarkTargets ProxyMarkLoss ProxyArithmetic ProxyRecovery
open ProxyFullCount ProxyOutsideSources ProxyWindowKernel
set_option backward.isDefEq.respectTransparency false

variable {a q : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ) (hq : 0 < q)

def fullWindowChar (Y η : ℝ) (s : Fin (Q Y)) {R : ℕ}
    (v : Fin R → Fin (J Y η * size (q := q) d sites k₀)) (θ : Fin R → ℝ) : ℂ :=
  ∑ n ∈ probe Y, (sampleWeight Y s n : ℂ) *
    windowVectorTest θ (fun j => fullCellCount d sites k₀ hq Y η n (v j))

def restorationError (Y η : ℝ)
    (F : ReadField (Fin (Q Y)) (J Y η * size (q := q) d sites k₀) (k Y))
    (R : ℕ) (θ : Fin (R * size (q := q) d sites k₀) → ℝ) : ℝ :=
  ∑ s : Fin (Q Y), F.π s *
    ((∑ v ∈ markedWindowFamily (words Y η) (x0 Y) (ell Y) R (size (q := q) d sites k₀),
      ‖(arithToKernel F).windowChar s v θ - fullWindowChar d sites k₀ hq Y η s v θ‖) /
      (markedWindowFamily (words Y η) (x0 Y) (ell Y) R (size (q := q) d sites k₀)).card)

theorem restorationError_nonneg (Y η : ℝ)
    (F : ReadField (Fin (Q Y)) (J Y η * size (q := q) d sites k₀) (k Y))
    (R : ℕ) (θ : Fin (R * size (q := q) d sites k₀) → ℝ) :
    0 ≤ restorationError d sites k₀ hq Y η F R θ :=
  sum_nonneg fun s _ => mul_nonneg (F.π_nonneg s)
    (div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _))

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
    (v : Fin R → Fin (J Y η * size (q := q) d sites k₀)) (θ : Fin R → ℝ) :
    ‖(arithToKernel (field d sites k₀ hq Y η (goodClass Y) K)).windowChar s v θ -
      fullWindowChar d sites k₀ hq Y η s v θ‖ ≤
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
          windowVectorTest θ (fun j => fullCellCount d sites k₀ hq Y η n (v j))‖ := by
  let a := (arithToKernel (field d sites k₀ hq Y η (goodClass Y) K)).windowChar s v θ
  let b := keptWindowChar d sites k₀ hq Y η (goodClass Y) s v θ
  let c := fullInnerWindowChar d sites k₀ hq Y η s v θ
  let e := fullWindowChar d sites k₀ hq Y η s v θ
  have h1 := window_char_coupling_le d sites k₀ hq Y η (goodClass Y) K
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
    (fun n => windowVectorTest θ (fun j => fullCellCount d sites k₀ hq Y η n (v j)))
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
    (hV : 0 < (markedWindowFamily (words Y η) (x0 Y) (ell Y) R (size (q := q) d sites k₀)).card)
    (θ : Fin (R * size (q := q) d sites k₀) → ℝ) :
    restorationError d sites k₀ hq Y η (field d sites k₀ hq Y η (goodClass Y) K) R θ ≤
      2 * (4 / lambda Y ^ 4 + restCapMass Y) +
        deletionMean d sites k₀ hq Y η R (windowVectorTest θ) +
        outsideWindowMean d sites k₀ hq Y η R θ := by
  let V := markedWindowFamily (words Y η) (x0 Y) (ell Y) R (size (q := q) d sites k₀)
  have hVne : (V.card : ℝ) ≠ 0 := by exact_mod_cast hV.ne'
  have hs (s : Fin (Q Y)) :
      (∑ v ∈ V,
        ‖(arithToKernel (field d sites k₀ hq Y η (goodClass Y) K)).windowChar s v θ -
          fullWindowChar d sites k₀ hq Y η s v θ‖) / V.card ≤
      2 * (4 / lambda Y ^ 4 +
        ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0)) +
      (∑ n ∈ probe Y, sampleWeight Y s n *
        deletionWindowError d sites k₀ hq Y η R (windowVectorTest θ) s n) +
      ∑ n ∈ probe Y, sampleWeight Y s n * outsideWindowError d sites k₀ hq Y η R θ s n := by
    have hh := div_le_div_of_nonneg_right
      (sum_le_sum fun v (_hv : v ∈ V) =>
        fullWindowChar_difference_le d sites k₀ hq Y η K hdQ hdP hcover hPU s v θ)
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

def restorationMajorant (q R : ℕ) (Y : ℝ) : ℝ :=
  2 * (4 / lambda Y ^ 4 + restCapMass Y) + 2 * badClassMass Y +
    4 * R * deletionMass Y (1 / 2) + 4 * R * proxyOutsideMean q Y (1 / 2)

theorem restorationMajorant_tendsto (q R : ℕ) :
    Tendsto (restorationMajorant q R) atTop (𝓝 0) := by
  unfold restorationMajorant
  have hd := deletion_mass_tendsto_half (1 / 2) (by norm_num) (by norm_num)
  simpa only [add_zero, mul_zero] using
    ((((coupling_error_tendsto.add restCapMass_tendsto).const_mul 2).add
      (badClassMass_tendsto.const_mul 2)).add
        (hd.const_mul (4 * (R : ℝ)))).add
          ((outsideMean_full_tendsto q).const_mul (4 * (R : ℝ)))

theorem restorationError_eventually_le (hprime : ∀ p ∈ sites, Nat.Prime p)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, ReadField (Fin (Q Y)) (J Y (1 / 2) * size (q := q) d sites k₀) (k Y))
    (hF : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      F Y = field d sites k₀ hq Y (1 / 2) (goodClass Y) K)
    (R : ℕ) (hR : 0 < R) (θ : ℝ → Fin (R * size (q := q) d sites k₀) → ℝ) :
    ∀ᶠ Y in l, restorationError d sites k₀ hq Y (1 / 2) (F Y) R (θ Y) ≤
      restorationMajorant q R Y := by
  have hper := fixedPeriod_dvd_quotient_eventually (FiniteEncoding.finiteLabelPeriod sites k₀ q)
    (Nat.mul_pos hq (FiniteEncoding.valuationPeriod_pos k₀ hprime))
  filter_upwards [hF, (lambda_tendsto.eventually_ge_atTop 1).filter_mono hl,
    (nu_tendsto.eventually_ge_atTop 1).filter_mono hl,
    eventually_p_le_window_upper.filter_mono hl, minus_cell_incidence_pos.filter_mono hl,
    (minus_window_width_eventually R).filter_mono hl, hper.filter_mono hl]
    with Y hFY hlam hnu hPU hJ hb hp
  obtain ⟨K, hK⟩ := hFY
  rw [hK]
  have hdsq : D Y ≤ D Y ^ 2 := by nlinarith [D_pos Y]
  have hdQ : ∀ v ∈ words Y (1 / 2), v ∣ Q Y := fun v hv =>
    dvd_Q_of_le_D_sq hlam hnu (dilations_pos hv) ((dilations_le hv).trans hdsq)
  have hdP : ∀ v ∈ words Y (1 / 2), v ≤ P Y := fun v hv =>
    (dilations_le hv).trans (hdsq.trans (D_sq_le_P hlam hnu))
  have hcover : ∀ v ∈ words Y (1 / 2), ∀ p : ℕ,
      p.Prime → p ≤ P Y → p ∣ Q Y / v := by
    intro v hv p hpp hpP
    exact prime_dvd_Q_div hlam hnu (dilations_pos hv) (dilations_le hv)
      (Nat.mem_primesLE.mpr ⟨hpP, hpp⟩)
  have hperiod : ∀ v ∈ words Y (1 / 2),
      FiniteEncoding.finiteLabelPeriod sites k₀ q ∣ Q Y / v :=
    fun v hv => hp v (dilations_pos hv) (dilations_le hv)
  have hG : 0 < size (q := q) d sites k₀ := Fintype.card_pos_iff.mpr
    ⟨periodicLabel d sites k₀ hq 0⟩
  have hV : 0 < (markedWindowFamily (words Y (1 / 2)) (x0 Y) (ell Y) R
      (size (q := q) d sites k₀)).card := by
    rw [card_marked_window_family _ _ _ _ _ hG]
    have hd := window_family_density (words Y (1 / 2)) (x0 Y) (ell Y) R hR hb
    have hJr : (0 : ℝ) < J Y (1 / 2) := by exact_mod_cast hJ.1
    have hh : (0 : ℝ) < (windowFamily (words Y (1 / 2)) (x0 Y) (ell Y) R).card :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * J Y (1 / 2)) hd
    exact_mod_cast hh
  have ht := restorationError_transfer d sites k₀ hq Y (1 / 2) K hdQ hdP hcover hPU R hV (θ Y)
  have hdel := deletionMean_le d sites k₀ hq Y (1 / 2) R hR hJ.1 hb K
    (windowVectorTest (θ Y)) (fun v => (norm_window_vector_test (θ Y) v).le)
  have hout := outsideWindowMean_le d sites k₀ hq hprime Y (1 / 2) R hR hJ.1 hb (θ Y) hdQ hperiod
  dsimp only [restorationMajorant]
  linarith

theorem restorationError_tendsto (hprime : ∀ p ∈ sites, Nat.Prime p)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, ReadField (Fin (Q Y)) (J Y (1 / 2) * size (q := q) d sites k₀) (k Y))
    (hF : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      F Y = field d sites k₀ hq Y (1 / 2) (goodClass Y) K)
    (R : ℕ) (hR : 0 < R) (θ : ℝ → Fin (R * size (q := q) d sites k₀) → ℝ) :
    Tendsto (fun Y => restorationError d sites k₀ hq Y (1 / 2) (F Y) R (θ Y)) l (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun Y =>
    restorationError_nonneg d sites k₀ hq Y (1 / 2) (F Y) R (θ Y))
    (restorationError_eventually_le d sites k₀ hq hprime hl F hF R hR θ)
    ((restorationMajorant_tendsto q R).mono_left hl)

def targetKernel (Y η : ℝ) (s : Fin (Q Y)) {R : ℕ}
    (v : Fin R → Fin (J Y η * size (q := q) d sites k₀)) (θ : Fin R → ℝ) : ℂ :=
  Complex.exp (∑ j, (target d sites k₀ hq Y η s (v j) : ℂ) *
    (Complex.exp (Complex.I * (θ j : ℂ)) - 1))

def sourceError (Y : ℝ) (R : ℕ) (θ : Fin (R * size (q := q) d sites k₀) → ℝ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s *
    ((∑ v ∈ windows (size (q := q) d sites k₀) R Y,
      ‖fullWindowChar d sites k₀ hq Y (1 / 2) s v θ -
        targetKernel d sites k₀ hq Y (1 / 2) s v θ‖) /
      (windows (size (q := q) d sites k₀) R Y).card)

theorem sourceError_nonneg (Y : ℝ) (R : ℕ)
    (θ : Fin (R * size (q := q) d sites k₀) → ℝ) :
    0 ≤ sourceError d sites k₀ hq Y R θ :=
  sum_nonneg fun s _ => mul_nonneg (initial_weight_nonneg Y s)
    (div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _))

theorem sourceError_le (Y : ℝ)
    (F : ReadField (Fin (Q Y)) (J Y (1 / 2) * size (q := q) d sites k₀) (k Y))
    (hp : ∀ s, F.π s = initialWeight Y s) (R : ℕ)
    (θ : Fin (R * size (q := q) d sites k₀) → ℝ) :
    sourceError d sites k₀ hq Y R θ ≤
      restorationError d sites k₀ hq Y (1 / 2) F R θ +
      windowErrorFamily (arithToKernel F) (fun _ => windows (size (q := q) d sites k₀) R Y)
        (target d sites k₀ hq Y (1 / 2)) θ := by
  have hp' (s : Fin (Q Y)) : (arithToKernel F).π s = initialWeight Y s := hp s
  unfold sourceError restorationError windowErrorFamily
  simp only [hp, hp']
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro s _
  change initialWeight Y s *
      ((∑ v ∈ windows (size (q := q) d sites k₀) R Y,
        ‖fullWindowChar d sites k₀ hq Y (1 / 2) s v θ -
          targetKernel d sites k₀ hq Y (1 / 2) s v θ‖) /
        (windows (size (q := q) d sites k₀) R Y).card) ≤
    initialWeight Y s *
      ((∑ v ∈ windows (size (q := q) d sites k₀) R Y,
        ‖(arithToKernel F).windowChar s v θ - fullWindowChar d sites k₀ hq Y (1 / 2) s v θ‖) /
        (windows (size (q := q) d sites k₀) R Y).card) +
    initialWeight Y s *
      ((∑ v ∈ windows (size (q := q) d sites k₀) R Y,
        ‖(arithToKernel F).windowChar s v θ - targetKernel d sites k₀ hq Y (1 / 2) s v θ‖) /
        (windows (size (q := q) d sites k₀) R Y).card)
  rw [← mul_add, ← add_div, ← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro v _
  have ht := norm_sub_le_norm_sub_add_norm_sub
    (fullWindowChar d sites k₀ hq Y (1 / 2) s v θ)
    ((arithToKernel F).windowChar s v θ) (targetKernel d sites k₀ hq Y (1 / 2) s v θ)
  simpa only [norm_sub_rev (fullWindowChar d sites k₀ hq Y (1 / 2) s v θ)
    ((arithToKernel F).windowChar s v θ)] using ht

#print axioms restorationError_transfer
#print axioms restorationError_tendsto

end LambertDigits.Binary.ProxySourceBound
