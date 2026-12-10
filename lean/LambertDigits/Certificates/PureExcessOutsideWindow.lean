import LambertDigits.Certificates.PureExcessOutsideData
import LambertDigits.Certificates.PureExcessRestorationTransfer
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

namespace LambertDigits.Certificates.PureDirectRestoration
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
open LambertDigits.Binary PureDirectTargets PureDirectArithmetic PureDirectOutside PureDirectPairs PureDirectModel
set_option backward.isDefEq.respectTransparency false

variable {a r t : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ) (hq : 0 < phasePeriod r t)

theorem innerCount_eq_allCount (m L x : ℕ) (γ : FiniteProxyLabel d sites k₀ (phasePeriod r t))
    (h : ¬outsideHit r t m L x) :
    innerCount r t d sites k₀ hq m L x γ = PureDirectWindows.allCount d sites k₀ ((r : ℤ)*m + x) γ := by
  let T := (Ioc m (m + L)).filter (fun n => pureHeight r t n = (r : ℤ)*m + x ∧
    finiteProxySourceLabel d sites k₀ hq n = γ)
  have hs (n : ℕ) : n ∈ T ↔ 0 < n ∧ pureHeight r t n = (r : ℤ)*m + x ∧
      finiteProxySourceLabel d sites k₀ hq n = γ := by
    simp only [T, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨hn, _⟩, hh, hγ⟩
      exact ⟨by omega, hh, hγ⟩
    · rintro ⟨hn, hh, hγ⟩
      have hi : n ∈ Ioc m (m + L) := by
        by_contra hnot
        exact h ⟨n, hn, hnot, hh⟩
      exact ⟨mem_Ioc.mp hi, hh, hγ⟩
  change T.card=Nat.card {n : ℕ // 0<n ∧ pureHeight r t n=(r : ℤ)*m+x ∧
    finiteProxyLabelHolds d sites k₀ (phasePeriod r t) n γ}
  simp only [finiteProxyLabelHolds_iff d sites k₀ hq]
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight hs)

def outsideCells (r t : ℕ) (Y η : ℝ) (n : ℕ) : Finset (Fin (cellCount r Y η)) :=
  univ.filter fun v =>
    let c := physicalCell Y η v
    outsideHit r t (coverIndex c.1 n) (LPrime Y) c.2

theorem fullArithList_hit_eq_fullCellCount (hprime : ∀ p ∈ sites, Nat.Prime p)
    (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ v ∈ words Y η, v ∣ Q Y)
    (hperiod : ∀ v ∈ words Y η, FiniteEncoding.finiteLabelPeriod sites k₀ (phasePeriod r t) ∣ Q Y / v)
    (v : Fin (cellCount r Y η * size (r := r) (t := t) d sites k₀))
    (hv : marksCellProjection v ∉ outsideCells r t Y η n) :
    ReadField.hits (fullArithList d sites k₀ hq Y η s n) v =
      PureDirectWindows.fullCellCount d sites k₀ Y η n v := by
  rw [fullArithList_hit_eq_innerCount d sites k₀ hq hprime Y η s n hn hdQ hperiod]
  exact innerCount_eq_allCount d sites k₀ hq _ _ _ _
    (by simpa only [outsideCells, mem_filter, mem_univ, true_and] using hv)

theorem outsideWindowError_le (hprime : ∀ p ∈ sites, Nat.Prime p)
    (Y η : ℝ) (R : ℕ) (hR : 0 < R) (hJ : 0 < cellCount r Y η)
    (hwide : 2 * R ≤ r*ell Y-r*x0 Y)
    (θ : Fin (R * size (r := r) (t := t) d sites k₀) → ℝ)
    (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ v ∈ words Y η, v ∣ Q Y)
    (hperiod : ∀ v ∈ words Y η, FiniteEncoding.finiteLabelPeriod sites k₀ (phasePeriod r t) ∣ Q Y / v) :
    outsideWindowError d sites k₀ hq Y η R θ s n ≤
      4 * R * (outsideCells r t Y η n).card / cellCount r Y η := by
  have hG : 0 < size (r := r) (t := t) d sites k₀ := Fintype.card_pos_iff.mpr
    ⟨ProxyMarkTargets.periodicLabel d sites k₀ hq 0⟩
  have hJr : (0 : ℝ) < cellCount r Y η := by exact_mod_cast hJ
  have hd : (1 / 2 : ℝ) * cellCount r Y η ≤
      ((windowFamily (words Y η) (r*x0 Y) (r*ell Y) R).card : ℝ) :=
    window_family_density _ _ _ _ hR hwide
  have hV : (0 : ℝ) < (windowFamily (words Y η) (r*x0 Y) (r*ell Y) R).card :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * cellCount r Y η) hd
  have hb : outsideWindowError d sites k₀ hq Y η R θ s n ≤
      2 * R * (outsideCells r t Y η n).card /
        (windowFamily (words Y η) (r*x0 Y) (r*ell Y) R).card := by
    unfold outsideWindowError
    rw [sum_marked_window_family _ _ _ _ _ hG,
      card_marked_window_family _ _ _ _ _ hG]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa only [mul_one] using marks_window_norm_differences_le
      (windowFamily (words Y η) (r*x0 Y) (r*ell Y) R) (outsideCells r t Y η n) R
      (fun v _ => window_family_overlap _ _ _ _ hR v)
      (ReadField.hits (fullArithList d sites k₀ hq Y η s n))
      (PureDirectWindows.fullCellCount d sites k₀ Y η n) (windowVectorTest θ) 1 (by norm_num)
      (fun v => (norm_window_vector_test θ v).le)
      (fun v hv => fullArithList_hit_eq_fullCellCount d sites k₀ hq hprime
        Y η s n hn hdQ hperiod v hv)
  apply hb.trans
  apply (div_le_div_iff₀ hV hJr).mpr
  have hm := mul_le_mul_of_nonneg_left hd
    (by positivity : (0 : ℝ) ≤ 4 * R * (outsideCells r t Y η n).card)
  nlinarith

theorem card_outsideCells (Y η : ℝ) (n : ℕ) :
    ((outsideCells r t Y η n).card : ℝ) =
      ∑ v ∈ words Y η, ∑ x ∈ Ioc (r*x0 Y) (r*ell Y),
        if outsideHit r t (coverIndex v n) (LPrime Y) x then (1 : ℝ) else 0 := by
  simp only [outsideCells, card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  have he := sum_cells_encoding (words Y η) (r*x0 Y) (r*ell Y)
    (fun c => if outsideHit r t (coverIndex c.1 n) (LPrime Y) c.2 then (1 : ℝ) else 0)
  simpa only [physicalCell, cells, sum_product,cellCount] using he

theorem outsideWindowMean_nonneg (Y η : ℝ) (R : ℕ)
    (θ : Fin (R*size (r := r) (t := t) d sites k₀) → ℝ) :
    0≤outsideWindowMean d sites k₀ hq Y η R θ := by
  unfold outsideWindowMean outsideWindowError
  exact sum_nonneg fun s _ => mul_nonneg (initial_weight_nonneg Y s)
    (sum_nonneg fun n _ => mul_nonneg (sample_weight_nonneg Y s n)
      (div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)))

end LambertDigits.Certificates.PureDirectRestoration

#print axioms LambertDigits.Certificates.PureDirectRestoration.innerCount_eq_allCount
#print axioms LambertDigits.Certificates.PureDirectRestoration.outsideWindowError_le
