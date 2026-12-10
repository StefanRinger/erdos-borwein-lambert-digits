import LambertDigits.Foundations.Canonical.Binary.ProxyPhaseCharacteristic
import LambertDigits.Binary.ProxyOutsideFull
import LambertDigits.Foundations.Canonical.Poisson_Hits.CountTau

/-!
# Restoring every actual source in the finite marked proxy windows

The complete counters are literal finite height fibres. A changed height
cell pays once for all finite marks; the error does not acquire an extra
factor equal to the number of labels.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary.ProxyFullCount
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
open ProxyMarkTargets ProxyArithmetic ProxyPhaseCharacteristic ProxyOutsideSources
set_option backward.isDefEq.respectTransparency false

variable {a q : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ) (hq : 0 < q)

theorem innerCount_eq_allCount (m L x : ℕ) (γ : FiniteProxyLabel d sites k₀ q)
    (h : ¬outsideHit q m L x) :
    innerCount q d sites k₀ hq m L x γ = allCount d sites k₀ hq ((m : ℤ) + x) γ := by
  let T := (Ioc m (m + L)).filter (fun n => proxyHeight 1 q n = (m : ℤ) + x ∧
    finiteProxySourceLabel d sites k₀ hq n = γ)
  have hs (n : ℕ) : n ∈ T ↔ 0 < n ∧ proxyHeight 1 q n = (m : ℤ) + x ∧
      finiteProxySourceLabel d sites k₀ hq n = γ := by
    simp only [T, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨hn, _⟩, hh, hγ⟩
      exact ⟨by omega, hh, hγ⟩
    · rintro ⟨hn, hh, hγ⟩
      have hi : n ∈ Ioc m (m + L) := by
        by_contra hnot
        exact h ⟨n, hn, hnot, by simpa only [Nat.cast_add] using hh⟩
      exact ⟨mem_Ioc.mp hi, hh, hγ⟩
  change T.card = Nat.card {n : ℕ // _}
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight hs)

def fullCellCount (Y η : ℝ) (n : ℕ)
    (v : Fin (J Y η * size (q := q) d sites k₀)) : ℕ :=
  let c := heightCell Y η (marksCellProjection v)
  allCount d sites k₀ hq ((coverIndex c.1 n : ℤ) + c.2) (cellLabel d sites k₀ v)

def outsideCells (q : ℕ) (Y η : ℝ) (n : ℕ) : Finset (Fin (J Y η)) :=
  univ.filter fun v =>
    let c := heightCell Y η v
    outsideHit q (coverIndex c.1 n) (LPrime Y) c.2

theorem fullArithList_hit_eq_fullCellCount (hprime : ∀ p ∈ sites, Nat.Prime p)
    (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ v ∈ words Y η, v ∣ Q Y)
    (hperiod : ∀ v ∈ words Y η, FiniteEncoding.finiteLabelPeriod sites k₀ q ∣ Q Y / v)
    (v : Fin (J Y η * size (q := q) d sites k₀))
    (hv : marksCellProjection v ∉ outsideCells q Y η n) :
    ReadField.hits (fullArithList d sites k₀ hq Y η s n) v =
      fullCellCount d sites k₀ hq Y η n v := by
  rw [fullArithList_hit_eq_innerCount d sites k₀ hq hprime Y η s n hn hdQ hperiod]
  exact innerCount_eq_allCount d sites k₀ hq _ _ _ _
    (by simpa only [outsideCells, mem_filter, mem_univ, true_and] using hv)

theorem fullCellCount_at_window (Y η : ℝ) {R : ℕ} (n : ℕ)
    (v : {v // v ∈ windowStarts (words Y η) (x0 Y) (ell Y) R})
    (j : Fin (R * size (q := q) d sites k₀)) :
    fullCellCount d sites k₀ hq Y η n
      (windowWithMarks (encodedWindow (words Y η) (x0 Y) (ell Y) R v) j) =
      allCount d sites k₀ hq
        ((coverIndex v.val.1 n + v.val.2 : ℕ) +
          (finProdFinEquiv.symm j).1.val + 1 : ℤ)
        ((Fintype.equivFin (FiniteProxyLabel d sites k₀ q)).symm (finProdFinEquiv.symm j).2) := by
  simp only [fullCellCount, heightCell, cellLabel, marks_projection_window,
    windowWithMarks, marksCellProjection, Equiv.symm_apply_apply, encodedWindow, windowCell,
    Nat.cast_add, Nat.cast_one]
  congr 1 <;> omega

theorem fullCellTest_at_window (Y η : ℝ) {R : ℕ}
    (θ : Fin R → FiniteProxyLabel d sites k₀ q → ℝ) (n : ℕ)
    (v : {v // v ∈ windowStarts (words Y η) (x0 Y) (ell Y) R}) :
    windowVectorTest (windowTheta d sites k₀ θ) (fun j =>
      fullCellCount d sites k₀ hq Y η n
        (windowWithMarks (encodedWindow (words Y η) (x0 Y) (ell Y) R v) j)) =
      rectangleTest d sites k₀ hq θ (coverIndex v.val.1 n + v.val.2) := by
  simp only [fullCellCount_at_window]
  exact vectorTest_coordinates d sites k₀ θ
    (fun j γ => allCount d sites k₀ hq
      ((coverIndex v.val.1 n + v.val.2 : ℕ) + j.val + 1 : ℤ) γ)

def outsideWindowError (Y η : ℝ) (R : ℕ)
    (θ : Fin (R * size (q := q) d sites k₀) → ℝ)
    (s : Fin (Q Y)) (n : ℕ) : ℝ :=
  (∑ w ∈ markedWindowFamily (words Y η) (x0 Y) (ell Y) R (size (q := q) d sites k₀),
    ‖windowVectorTest θ (fun j =>
        ReadField.hits (fullArithList d sites k₀ hq Y η s n) (w j)) -
      windowVectorTest θ (fun j => fullCellCount d sites k₀ hq Y η n (w j))‖) /
    (markedWindowFamily (words Y η) (x0 Y) (ell Y) R (size (q := q) d sites k₀)).card

theorem outsideWindowError_le (hprime : ∀ p ∈ sites, Nat.Prime p)
    (Y η : ℝ) (R : ℕ) (hR : 0 < R) (hJ : 0 < J Y η)
    (hwide : 2 * R ≤ ell Y - x0 Y)
    (θ : Fin (R * size (q := q) d sites k₀) → ℝ)
    (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ v ∈ words Y η, v ∣ Q Y)
    (hperiod : ∀ v ∈ words Y η, FiniteEncoding.finiteLabelPeriod sites k₀ q ∣ Q Y / v) :
    outsideWindowError d sites k₀ hq Y η R θ s n ≤
      4 * R * (outsideCells q Y η n).card / J Y η := by
  have hG : 0 < size (q := q) d sites k₀ := Fintype.card_pos_iff.mpr
    ⟨periodicLabel d sites k₀ hq 0⟩
  have hJr : (0 : ℝ) < J Y η := by exact_mod_cast hJ
  have hd : (1 / 2 : ℝ) * J Y η ≤
      ((windowFamily (words Y η) (x0 Y) (ell Y) R).card : ℝ) :=
    window_family_density _ _ _ _ hR hwide
  have hV : (0 : ℝ) < (windowFamily (words Y η) (x0 Y) (ell Y) R).card :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * J Y η) hd
  have hb : outsideWindowError d sites k₀ hq Y η R θ s n ≤
      2 * R * (outsideCells q Y η n).card /
        (windowFamily (words Y η) (x0 Y) (ell Y) R).card := by
    unfold outsideWindowError
    rw [sum_marked_window_family _ _ _ _ _ hG,
      card_marked_window_family _ _ _ _ _ hG]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa only [mul_one] using marks_window_norm_differences_le
      (windowFamily (words Y η) (x0 Y) (ell Y) R) (outsideCells q Y η n) R
      (fun v _ => window_family_overlap _ _ _ _ hR v)
      (ReadField.hits (fullArithList d sites k₀ hq Y η s n))
      (fullCellCount d sites k₀ hq Y η n) (windowVectorTest θ) 1 (by norm_num)
      (fun v => (norm_window_vector_test θ v).le)
      (fun v hv => fullArithList_hit_eq_fullCellCount d sites k₀ hq hprime
        Y η s n hn hdQ hperiod v hv)
  apply hb.trans
  apply (div_le_div_iff₀ hV hJr).mpr
  have hm := mul_le_mul_of_nonneg_left hd
    (by positivity : (0 : ℝ) ≤ 4 * R * (outsideCells q Y η n).card)
  nlinarith

theorem card_outsideCells (Y η : ℝ) (n : ℕ) :
    ((outsideCells q Y η n).card : ℝ) =
      ∑ v ∈ words Y η, ∑ x ∈ Ioc (x0 Y) (ell Y),
        if outsideHit q (coverIndex v n) (LPrime Y) x then (1 : ℝ) else 0 := by
  simp only [outsideCells, card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  have he := sum_cells_encoding (words Y η) (x0 Y) (ell Y)
    (fun c => if outsideHit q (coverIndex c.1 n) (LPrime Y) c.2 then (1 : ℝ) else 0)
  simpa only [heightCell, cells, sum_product, J, M] using he

theorem outsideCells_mean (Y η : ℝ) :
    (∑ s : Fin (Q Y), initialWeight Y s *
      ∑ n ∈ probe Y, sampleWeight Y s n *
        ((outsideCells q Y η n).card : ℝ) / J Y η) = proxyOutsideMean q Y η := by
  simp_rw [mul_div_assoc]
  rw [class_mean_eq_assembly]
  simp_rw [card_outsideCells]
  unfold proxyOutsideMean physicalOutsideCellTest
  simp only [J, M, Nat.cast_mul]
  simp_rw [← mul_div_assoc, ← sum_div, div_div, mul_sum]
  rw [sum_comm]
  congr 1
  ring

def outsideWindowMean (Y η : ℝ) (R : ℕ)
    (θ : Fin (R * size (q := q) d sites k₀) → ℝ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s *
    ∑ n ∈ probe Y, sampleWeight Y s n * outsideWindowError d sites k₀ hq Y η R θ s n

theorem outsideWindowMean_nonneg (Y η : ℝ) (R : ℕ)
    (θ : Fin (R * size (q := q) d sites k₀) → ℝ) :
    0 ≤ outsideWindowMean d sites k₀ hq Y η R θ := by
  apply sum_nonneg
  intro s _
  apply mul_nonneg (initial_weight_nonneg Y s)
  apply sum_nonneg
  intro n _
  apply mul_nonneg (sample_weight_nonneg Y s n)
  exact div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)

theorem outsideWindowMean_le (hprime : ∀ p ∈ sites, Nat.Prime p)
    (Y η : ℝ) (R : ℕ) (hR : 0 < R) (hJ : 0 < J Y η)
    (hwide : 2 * R ≤ ell Y - x0 Y)
    (θ : Fin (R * size (q := q) d sites k₀) → ℝ)
    (hdQ : ∀ v ∈ words Y η, v ∣ Q Y)
    (hperiod : ∀ v ∈ words Y η, FiniteEncoding.finiteLabelPeriod sites k₀ q ∣ Q Y / v) :
    outsideWindowMean d sites k₀ hq Y η R θ ≤ 4 * R * proxyOutsideMean q Y η := by
  unfold outsideWindowMean
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s * ∑ n ∈ probe Y,
        sampleWeight Y s n * (4 * R * (outsideCells q Y η n).card / J Y η) := by
      apply sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
      apply sum_le_sum
      intro n _
      by_cases hz : sampleWeight Y s n = 0
      · simp only [hz, zero_mul, le_refl]
      · have hn : n % Q Y = s.val := by
          by_contra hnot
          exact hz (by simp [sampleWeight, classSample, hnot])
        exact mul_le_mul_of_nonneg_left
          (outsideWindowError_le d sites k₀ hq hprime Y η R hR hJ hwide θ s n hn hdQ hperiod)
          (sample_weight_nonneg Y s n)
    _ = 4 * R * (∑ s : Fin (Q Y), initialWeight Y s *
        ∑ n ∈ probe Y, sampleWeight Y s n * ((outsideCells q Y η n).card : ℝ) / J Y η) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro s _
      apply sum_congr rfl
      intro n _
      ring
    _ = _ := by rw [outsideCells_mean]

#print axioms innerCount_eq_allCount
#print axioms fullCellTest_at_window
#print axioms outsideWindowMean_le

end LambertDigits.Binary.ProxyFullCount
