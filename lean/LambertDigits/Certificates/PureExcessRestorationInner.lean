import LambertDigits.Certificates.PureExcessArithmetic
import LambertDigits.Certificates.PureExcessWindowData
import LambertDigits.Poisson.Hits.WindowTauDeletion

/-!
# Coupling and deletion costs for the original rational-slope windows

The norm is taken before class and window averages. The bound is uniform
in all Fourier parameters. It therefore also controls a fixed phase
indicator multiplied into the later conditional characteristic function.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates.PureDirectRestoration
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
open LambertDigits.Binary PureDirectTargets PureDirectLoss PureDirectArithmetic PureDirectModel
set_option backward.isDefEq.respectTransparency false

variable {a r t : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ)
  (ht : 0 < t) (hq : 0 < phasePeriod r t)

theorem model_window_char (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) (s : Fin (Q Y))
    {vlen : ℕ} (v : Fin vlen → Fin (cellCount r Y η * size (r := r) (t := t) d sites k₀)) (theta : Fin vlen → ℝ) :
    (arithToKernel (field d sites k₀ ht hq Y η good K)).windowChar s v theta =
      meanC (K s).law (fun nz => windowVectorTest theta
        (fun j => ReadField.hits (modelPath d sites k₀ hq Y η good s nz) (v j))) := by
  rw [kernel_window_char_eq_vector_test]
  change (∑ x, ((field d sites k₀ ht hq Y η good K).P s x : ℂ) *
    windowVectorTest theta (fun j => ReadField.hits x (v j))) = _
  have hP (x : Fin (k Y) → Finset (Fin (cellCount r Y η * size (r := r) (t := t) d sites k₀))) :
      (field d sites k₀ ht hq Y η good K).P s x =
      ((K s).law.image (modelPath d sites k₀ hq Y η good s)).mass x := by
    change ((((K s).law.image (fun nz =>
      (poissonPathEquiv Y nz.2, remainderPath Y η good s nz.1))).image
        (fun zw i => zw.1 i + zw.2 i)).image
          (fun y i => marked d sites k₀ hq Y η good s i (y i))).mass x = _
    rw [DiscreteDistribution.image_composition_mass,
      DiscreteDistribution.image_composition_mass]
    rfl
  simp_rw [hP]
  exact mean_c_image_fintype (K s).law (modelPath d sites k₀ hq Y η good s)
    (fun x => windowVectorTest theta (fun j => ReadField.hits x (v j)))

def keptWindowChar (Y η : ℝ) (good : Fin (Q Y) → Prop) (s : Fin (Q Y))
    {vlen : ℕ} (v : Fin vlen → Fin (cellCount r Y η * size (r := r) (t := t) d sites k₀)) (theta : Fin vlen → ℝ) : ℂ :=
  ∑ n ∈ probe Y, (sampleWeight Y s n : ℂ) *
    windowVectorTest theta (fun j => ReadField.hits (arithList d sites k₀ hq Y η good s n) (v j))

def fullInnerWindowChar (Y η : ℝ) (s : Fin (Q Y))
    {vlen : ℕ} (v : Fin vlen → Fin (cellCount r Y η * size (r := r) (t := t) d sites k₀)) (theta : Fin vlen → ℝ) : ℂ :=
  ∑ n ∈ probe Y, (sampleWeight Y s n : ℂ) *
    windowVectorTest theta (fun j => ReadField.hits (fullArithList d sites k₀ hq Y η s n) (v j))

theorem window_char_coupling_le (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hdQ : ∀ v ∈ words Y η, v ∣ Q Y)
    (hdP : ∀ v ∈ words Y η, v ≤ P Y)
    (hcover : ∀ v ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / v)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (s : Fin (Q Y)) {vlen : ℕ} (v : Fin vlen → Fin (cellCount r Y η * size (r := r) (t := t) d sites k₀))
    (theta : Fin vlen → ℝ) :
    ‖(arithToKernel (field d sites k₀ ht hq Y η good K)).windowChar s v theta -
      keptWindowChar d sites k₀ hq Y η good s v theta‖ ≤
      2 * (4 / lambda Y ^ 4 +
        ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0)) := by
  rw [model_window_char]
  exact model_coupling_test d sites k₀ hq Y η good s (K s) hdQ hdP hcover hPU
    (fun x => windowVectorTest theta (fun j => ReadField.hits x (v j)))
    (fun _ => (norm_window_vector_test theta _).le)

def deletionWindowError (Y η : ℝ) (R : ℕ)
    (Psi : (Fin (R * size (r := r) (t := t) d sites k₀) → ℕ) → ℂ)
    (s : Fin (Q Y)) (n : ℕ) : ℝ :=
  (∑ v ∈ markedWindowFamily (words Y η) (r*x0 Y) (r*ell Y) R (size (r := r) (t := t) d sites k₀),
    ‖Psi (fun j => ReadField.hits (arithList d sites k₀ hq Y η (goodClass Y) s n) (v j)) -
      Psi (fun j => ReadField.hits (fullArithList d sites k₀ hq Y η s n) (v j))‖) /
    (markedWindowFamily (words Y η) (r*x0 Y) (r*ell Y) R (size (r := r) (t := t) d sites k₀)).card

theorem deletionWindowError_nonneg (Y η : ℝ) (R : ℕ)
    (Psi : (Fin (R * size (r := r) (t := t) d sites k₀) → ℕ) → ℂ) (s : Fin (Q Y)) (n : ℕ) :
    0 ≤ deletionWindowError d sites k₀ hq Y η R Psi s n :=
  div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)

theorem deletionWindowError_le (hr : 0 < r) (Y η : ℝ) (R : ℕ) (hR : 0 < R)
    (hJ : 0 < J Y η) (hwide : 2 * R ≤ ell Y - x0 Y)
    (Psi : (Fin (R * size (r := r) (t := t) d sites k₀) → ℕ) → ℂ) (hPsi : ∀ v, ‖Psi v‖ ≤ 1)
    (s : Fin (Q Y)) (n : ℕ) :
    deletionWindowError d sites k₀ hq Y η R Psi s n ≤
      2 * (if ¬goodClass Y s then 1 else 0) + 4 * R * deletionSum Y η s / J Y η := by
  have hG : 0 < size (r := r) (t := t) d sites k₀ := Fintype.card_pos_iff.mpr
    ⟨ProxyMarkTargets.periodicLabel d sites k₀ hq 0⟩
  have hJr : (0 : ℝ) < J Y η := by exact_mod_cast hJ
  have hJC : J Y η ≤ cellCount r Y η := by
    rw [cellCount_eq]
    exact Nat.le_mul_of_pos_left _ hr
  have hwide' : 2*R ≤ r*ell Y-r*x0 Y := by
    rw [← Nat.mul_sub_left_distrib]
    exact hwide.trans (Nat.le_mul_of_pos_left _ hr)
  have hd0 : (1 / 2 : ℝ)*cellCount r Y η ≤
      ((windowFamily (words Y η) (r*x0 Y) (r*ell Y) R).card : ℝ) :=
    window_family_density _ _ _ _ hR hwide'
  have hd : (1 / 2 : ℝ) * J Y η ≤
      ((windowFamily (words Y η) (r*x0 Y) (r*ell Y) R).card : ℝ) :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hJC) (by norm_num : (0:ℝ)≤1/2)).trans hd0
  have hV : (0 : ℝ) < (windowFamily (words Y η) (r*x0 Y) (r*ell Y) R).card :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * J Y η) hd
  have hds := deletionSum_nonneg Y η s
  by_cases hs : goodClass Y s
  · simp only [hs, not_true_eq_false, if_false, mul_zero, zero_add]
    have hsum : (∑ i : Fin (k Y),
        ((fullArithList d sites k₀ hq Y η s n i \ arithList d sites k₀ hq Y η (goodClass Y) s n i).card : ℝ)) ≤
        deletionSum Y η s := by
      calc
        _ ≤ ∑ i : Fin (k Y), if retained Y (goodClass Y) s i.val then 0 else
            ((shiftIncidences (words Y η) (LPrime Y) s.val i.val).card : ℝ) := by
          apply sum_le_sum
          intro i _
          exact_mod_cast arithList_difference_le d sites k₀ hq Y η (goodClass Y) s n i
        _ = _ := by
          simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero] using
            deletion_sum_eq_on_good_class Y η s hs
    have ht := marked_window_deletion_cost (words Y η) (r*x0 Y) (r*ell Y) R
      (size (r := r) (t := t) d sites k₀) (k Y) hR hG
      (arithList d sites k₀ hq Y η (goodClass Y) s n)
      (fullArithList d sites k₀ hq Y η s n)
      (arithList_subset_full d sites k₀ hq Y η (goodClass Y) s n) Psi 1 (by norm_num) hPsi
    simp only [mul_one] at ht
    have hb : deletionWindowError d sites k₀ hq Y η R Psi s n ≤
        2 * R * deletionSum Y η s /
          (windowFamily (words Y η) (r*x0 Y) (r*ell Y) R).card :=
      ht.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum (by positivity)) (Nat.cast_nonneg _))
    apply hb.trans
    apply (div_le_div_iff₀ hV hJr).mpr
    have hm := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 4 * (R : ℝ) * deletionSum Y η s)
    nlinarith
  · simp only [hs, not_false_eq_true, if_true, mul_one]
    have hh := window_test_deviation_mean_le_two
      (markedWindowFamily (words Y η) (r*x0 Y) (r*ell Y) R (size (r := r) (t := t) d sites k₀))
      (ReadField.hits (arithList d sites k₀ hq Y η (goodClass Y) s n))
      (ReadField.hits (fullArithList d sites k₀ hq Y η s n)) Psi hPsi
    have hdel : 0 ≤ 4 * (R : ℝ) * deletionSum Y η s / J Y η :=
      div_nonneg (mul_nonneg (by positivity) hds) (Nat.cast_nonneg _)
    exact hh.trans (by linarith)

def deletionMean (Y η : ℝ) (R : ℕ)
    (Psi : (Fin (R * size (r := r) (t := t) d sites k₀) → ℕ) → ℂ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s * ∑ n ∈ probe Y,
    sampleWeight Y s n * deletionWindowError d sites k₀ hq Y η R Psi s n

theorem deletionMean_le (hr : 0 < r) (Y η : ℝ) (R : ℕ) (hR : 0 < R)
    (hJ : 0 < J Y η) (hwide : 2 * R ≤ ell Y - x0 Y)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (Psi : (Fin (R * size (r := r) (t := t) d sites k₀) → ℕ) → ℂ) (hPsi : ∀ v, ‖Psi v‖ ≤ 1) :
    deletionMean d sites k₀ hq Y η R Psi ≤ 2 * badClassMass Y + 4 * R * deletionMass Y η := by
  have hnorm (s : Fin (Q Y)) : (∑ n ∈ probe Y, sampleWeight Y s n) = 1 :=
    model_coupling_sample_sum Y s (K s)
  unfold deletionMean
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s * ∑ n ∈ probe Y, sampleWeight Y s n *
        (2 * (if ¬goodClass Y s then 1 else 0) + 4 * R * deletionSum Y η s / J Y η) := by
      exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
          (deletionWindowError_le d sites k₀ hq hr Y η R hR hJ hwide Psi hPsi s n)
          (sample_weight_nonneg Y s n)) (initial_weight_nonneg Y s)
    _ = _ := by
      simp_rw [← sum_mul, hnorm, one_mul, mul_add, sum_add_distrib]
      congr 1
      · unfold badClassMass
        simp_rw [mul_ite, mul_one, mul_zero]
        rw [mul_sum]
        apply sum_congr rfl
        intro s _
        split_ifs <;> ring
      · unfold deletionMass
        rw [sum_div, mul_sum]
        apply sum_congr rfl
        intro s _
        ring

#print axioms model_window_char
#print axioms window_char_coupling_le
#print axioms deletionWindowError_le
#print axioms deletionMean_le

end LambertDigits.Certificates.PureDirectRestoration
