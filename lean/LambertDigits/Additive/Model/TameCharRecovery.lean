import LambertDigits.Additive.Model.TameCharCoupling
import LambertDigits.Additive.Model.TamePairLists
import LambertDigits.Additive.Model.TameOutsideSourcesHalf
import LambertDigits.Additive.Model.TameDeletionCost
import LambertDigits.Additive.Model.TameExceptionRates
import LambertDigits.Additive.Model.TamePoissonFamily
import LambertDigits.Poisson.Hits.WindowRecovery
import LambertDigits.Poisson.Hits.WindowMinusMean

/-!
# Complete characteristic-function restoration for f

The norm is taken before the original class and window averages.
The model is compared with all positive sources of n+f(n). Coupling,
large prime squares, deleted incidences, and outer sources are paid
for by their already established masses.
-/

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped Topology BigOperators Classical

namespace LambertDigits.Additive.Model.TameModel

open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

def fullCountF (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ) (n : ℕ)
    (a : Fin (TameParameters.J C Y η)) : ℕ :=
  let c := ((cellsEncoding (words Y η) (TameParameters.x0 C Y) (ell Y)).symm a).val
  H f (coverIndex c.1 n + c.2)

def outsideCellsF (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ) (n : ℕ) :
    Finset (Fin (TameParameters.J C Y η)) :=
  univ.filter fun a =>
    let c := ((cellsEncoding (words Y η) (TameParameters.x0 C Y) (ell Y)).symm a).val
    outsideHits f (coverIndex c.1 n) (TameParameters.LPrime C Y) c.2

theorem full_count_f_eq_outside (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (s : Fin (Q Y)) (n : ℕ) (a : Fin (TameParameters.J C Y η))
    (ha : a ∉ outsideCellsF f C Y η n) :
    ReadField.hits (fullArithList f C Y η s n) a = fullCountF f C Y η n a := by
  rw [full_arith_list_hits_eq]
  let c := ((cellsEncoding (words Y η) (TameParameters.x0 C Y) (ell Y)).symm a).val
  have hout : ¬outsideHits f (coverIndex c.1 n) (TameParameters.LPrime C Y) c.2 := by
    simpa only [outsideCellsF, mem_filter, mem_univ, true_and] using ha
  change ((Ioc (coverIndex c.1 n) (coverIndex c.1 n + TameParameters.LPrime C Y)).filter
    fun q => shift f q = coverIndex c.1 n + c.2).card =
    ((Icc 1 (coverIndex c.1 n + c.2)).filter
      fun q => shift f q = coverIndex c.1 n + c.2).card
  congr 1
  ext q
  simp only [mem_filter, mem_Ioc, mem_Icc]
  constructor
  · rintro ⟨⟨hq, _⟩, he⟩
    exact ⟨⟨by omega, he ▸ source_le_height f q⟩, he⟩
  · rintro ⟨⟨hq, _⟩, he⟩
    have hi : q ∈ Ioc (coverIndex c.1 n)
        (coverIndex c.1 n + TameParameters.LPrime C Y) := by
      by_contra hn
      exact hout ⟨q, hq, hn, he⟩
    exact ⟨mem_Ioc.mp hi, he⟩

theorem full_count_f_window (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ) (R : ℕ) (n : ℕ)
    (d : {d // d ∈ words Y η})
    (x : {x // x ∈ Ioc (TameParameters.x0 C Y) (ell Y - R)}) (j : Fin R) :
    fullCountF f C Y η n
      (windowFromPair (words Y η) (TameParameters.x0 C Y) (ell Y) R d x j) =
      H f (coverIndex d.val n + x.val + (j.val + 1)) := by
  simp only [fullCountF, windowFromPair, encodedWindow,
    Equiv.symm_apply_apply, windowCell, Nat.add_assoc]

theorem card_outside_cells_f (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ) (n : ℕ) :
    ((outsideCellsF f C Y η n).card : ℝ) =
      ∑ d ∈ words Y η, ∑ x ∈ Ioc (TameParameters.x0 C Y) (ell Y),
        if outsideHits f (coverIndex d n) (TameParameters.LPrime C Y) x then 1 else 0 := by
  simp only [outsideCellsF, card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  have he := sum_cells_encoding (words Y η) (TameParameters.x0 C Y) (ell Y)
    (fun c => if outsideHits f (coverIndex c.1 n) (TameParameters.LPrime C Y) c.2
      then (1 : ℝ) else 0)
  simpa only [cells, sum_product, TameParameters.J, M] using he

theorem outside_cells_f_assembly (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ) :
    (∑ s : Fin (Q Y), initialWeight Y s *
      ∑ n ∈ probe Y, sampleWeight Y s n *
        ((outsideCellsF f C Y η n).card : ℝ) / TameParameters.J C Y η) =
      outsideMean f C Y η := by
  simp_rw [mul_div_assoc]
  rw [class_mean_eq_assembly]
  simp_rw [card_outside_cells_f]
  unfold outsideMean outsideCellTest
  simp only [TameParameters.J, M, Nat.cast_mul]
  simp_rw [← mul_div_assoc, ← sum_div, div_div, mul_sum]
  rw [sum_comm]
  congr 1
  ring

def fullWindowCharF (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) {R : ℕ}
    (v : Fin R → Fin (TameParameters.J C Y η)) (theta : Fin R → ℝ) : ℂ :=
  ∑ n ∈ probe Y, (sampleWeight Y s n : ℂ) *
    windowVectorTest theta (fun j => fullCountF f C Y η n (v j))

def sourcesWindowErrorF (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (F : ReadField (Fin (Q Y)) (TameParameters.J C Y η) (k C Y))
    (R : ℕ) (theta : Fin R → ℝ) : ℝ :=
  ∑ s : Fin (Q Y), F.π s *
    ((∑ v ∈ windowFamily (words Y η) (TameParameters.x0 C Y) (ell Y) R,
      ‖(arithToKernel F).windowChar s v theta - fullWindowCharF f C Y η s v theta‖) /
      (windowFamily (words Y η) (TameParameters.x0 C Y) (ell Y) R).card)

theorem sources_window_error_f_nonneg (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (F : ReadField (Fin (Q Y)) (TameParameters.J C Y η) (k C Y))
    (R : ℕ) (theta : Fin R → ℝ) : 0 ≤ sourcesWindowErrorF f C Y η F R theta := by
  exact sum_nonneg fun s _ => mul_nonneg (F.π_nonneg s)
    (div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _))

def deletionWindowErrorF (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ) (R : ℕ)
    (theta : Fin R → ℝ) (s : Fin (Q Y)) (n : ℕ) : ℝ :=
  (∑ v ∈ windowFamily (words Y η) (TameParameters.x0 C Y) (ell Y) R,
    ‖windowVectorTest theta (fun j =>
        ReadField.hits (arithList f C Y η (goodClass C Y) s n) (v j)) -
      windowVectorTest theta (fun j =>
        ReadField.hits (fullArithList f C Y η s n) (v j))‖) /
    (windowFamily (words Y η) (TameParameters.x0 C Y) (ell Y) R).card

theorem deletion_window_error_f_le (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (R : ℕ) (hR : 0 < R) (hJ : 0 < TameParameters.J C Y η)
    (hbreit : 2 * R ≤ ell Y - TameParameters.x0 C Y)
    (theta : Fin R → ℝ) (s : Fin (Q Y)) (n : ℕ) :
    deletionWindowErrorF f C Y η R theta s n ≤
      2 * (if ¬goodClass C Y s then 1 else 0) +
        4 * R * deletionSum C Y η s / TameParameters.J C Y η := by
  have hJr : (0 : ℝ) < TameParameters.J C Y η := by exact_mod_cast hJ
  have hd : (1 / 2 : ℝ) * TameParameters.J C Y η ≤
      ((windowFamily (words Y η) (TameParameters.x0 C Y) (ell Y) R).card : ℝ) :=
    window_family_density _ _ _ _ hR hbreit
  have hV : (0 : ℝ) < (windowFamily (words Y η) (TameParameters.x0 C Y) (ell Y) R).card :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * TameParameters.J C Y η) hd
  have hds := deletionSum_nonneg C Y η s
  by_cases hs : goodClass C Y s
  · simp only [hs, not_true_eq_false, if_false, mul_zero, zero_add]
    have ht := window_test_deviation_mean_lists_recovery
      (windowFamily (words Y η) (TameParameters.x0 C Y) (ell Y) R) R
      (fun a => window_family_overlap _ _ _ _ hR a)
      (arithList f C Y η (goodClass C Y) s n) (fullArithList f C Y η s n)
      (arith_list_subset_full f C Y η (goodClass C Y) s n)
      (windowVectorTest theta) 1 (by norm_num) (fun v => (norm_window_vector_test theta v).le)
    have hdiff (i : Fin (k C Y)) :
        ((fullArithList f C Y η s n i \ arithList f C Y η (goodClass C Y) s n i).card : ℝ) ≤
          if retained Y (goodClass C Y) s i.val then 0 else
            ((shiftIncidences (words Y η) (TameParameters.LPrime C Y) s.val i.val).card : ℝ) := by
      unfold arithList fullArithList
      rw [plus_list_eq_ite f _ _ _ _ _ _ (retained Y (goodClass C Y) s) i.val]
      by_cases hi : retained Y (goodClass C Y) s i.val
      · simp [hi]
      · simp only [if_neg hi, sdiff_empty]
        exact_mod_cast card_plus_list_le f (words Y η) (TameParameters.x0 C Y)
          (ell Y) (TameParameters.LPrime C Y) s.val n (fun _ => True) i.val
    have he : (∑ i : Fin (k C Y), if retained Y (goodClass C Y) s i.val then 0 else
        ((shiftIncidences (words Y η) (TameParameters.LPrime C Y) s.val i.val).card : ℝ)) =
        deletionSum C Y η s := by
      simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero] using
        deletion_sum_eq_on_good_class C Y η s hs
    have hh : (∑ i : Fin (k C Y),
        ((fullArithList f C Y η s n i \ arithList f C Y η (goodClass C Y) s n i).card : ℝ)) ≤
        deletionSum C Y η s := by
      rw [← he]
      exact sum_le_sum fun i _ => hdiff i
    have hb := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * (R : ℝ))) hV.le
    simp only [mul_one] at ht
    apply (ht.trans hb).trans
    apply (div_le_div_iff₀ hV hJr).mpr
    have hm := mul_le_mul_of_nonneg_left hd
      (by positivity : (0 : ℝ) ≤ 4 * R * deletionSum C Y η s)
    nlinarith
  · simp only [hs, not_false_eq_true, if_true, mul_one]
    have ht := window_test_deviation_mean_le_two
      (windowFamily (words Y η) (TameParameters.x0 C Y) (ell Y) R)
      (ReadField.hits (arithList f C Y η (goodClass C Y) s n))
      (ReadField.hits (fullArithList f C Y η s n))
      (windowVectorTest theta) (fun v => (norm_window_vector_test theta v).le)
    have hdel : 0 ≤ 4 * (R : ℝ) * deletionSum C Y η s / TameParameters.J C Y η := by
      positivity
    exact ht.trans (by linarith)

def outsideWindowErrorF (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ) (R : ℕ)
    (theta : Fin R → ℝ) (s : Fin (Q Y)) (n : ℕ) : ℝ :=
  (∑ v ∈ windowFamily (words Y η) (TameParameters.x0 C Y) (ell Y) R,
    ‖windowVectorTest theta (fun j => ReadField.hits (fullArithList f C Y η s n) (v j)) -
      windowVectorTest theta (fun j => fullCountF f C Y η n (v j))‖) /
    (windowFamily (words Y η) (TameParameters.x0 C Y) (ell Y) R).card

theorem outside_window_error_f_le (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (R : ℕ) (hR : 0 < R) (hJ : 0 < TameParameters.J C Y η)
    (hbreit : 2 * R ≤ ell Y - TameParameters.x0 C Y)
    (theta : Fin R → ℝ) (s : Fin (Q Y)) (n : ℕ) :
    outsideWindowErrorF f C Y η R theta s n ≤
      4 * R * (outsideCellsF f C Y η n).card / TameParameters.J C Y η := by
  have hJr : (0 : ℝ) < TameParameters.J C Y η := by exact_mod_cast hJ
  have hd : (1 / 2 : ℝ) * TameParameters.J C Y η ≤
      ((windowFamily (words Y η) (TameParameters.x0 C Y) (ell Y) R).card : ℝ) :=
    window_family_density _ _ _ _ hR hbreit
  have hV : (0 : ℝ) < (windowFamily (words Y η) (TameParameters.x0 C Y) (ell Y) R).card :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * TameParameters.J C Y η) hd
  have ht := window_test_deviation_mean_le
    (windowFamily (words Y η) (TameParameters.x0 C Y) (ell Y) R)
    (outsideCellsF f C Y η n) R
    (fun a _ => window_family_overlap _ _ _ _ hR a)
    (ReadField.hits (fullArithList f C Y η s n))
    (fullCountF f C Y η n) (windowVectorTest theta) 1 (by norm_num)
    (fun v => (norm_window_vector_test theta v).le)
    (fun a ha => full_count_f_eq_outside f C Y η s n a ha)
  simp only [mul_one] at ht
  apply ht.trans
  apply (div_le_div_iff₀ hV hJr).mpr
  have hm := mul_le_mul_of_nonneg_left hd
    (by positivity : (0 : ℝ) ≤ 4 * R * (outsideCellsF f C Y η n).card)
  nlinarith

def deletionWindowMeanF (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (R : ℕ) (theta : Fin R → ℝ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s *
    ∑ n ∈ probe Y, sampleWeight Y s n * deletionWindowErrorF f C Y η R theta s n

theorem deletion_window_mean_f_le (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (R : ℕ) (hR : 0 < R) (hJ : 0 < TameParameters.J C Y η)
    (hbreit : 2 * R ≤ ell Y - TameParameters.x0 C Y)
    (K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s) (theta : Fin R → ℝ) :
    deletionWindowMeanF f C Y η R theta ≤
      2 * badClassMass C Y + 4 * R * deletionMass C Y η := by
  have hnorm (s : Fin (Q Y)) : (∑ n ∈ probe Y, sampleWeight Y s n) = 1 :=
    model_coupling_sample_sum C Y s (K s)
  unfold deletionWindowMeanF
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s *
        ∑ n ∈ probe Y, sampleWeight Y s n *
          (2 * (if ¬goodClass C Y s then 1 else 0) +
            4 * R * deletionSum C Y η s / TameParameters.J C Y η) := by
      apply sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
      exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
        (deletion_window_error_f_le f C Y η R hR hJ hbreit theta s n)
        (sample_weight_nonneg Y s n)
    _ = _ := by
      simp only [← sum_mul, hnorm, one_mul]
      simp only [mul_add, sum_add_distrib, badClassMass, deletionMass, div_eq_mul_inv,
        mul_sum, sum_mul]
      congr 1 <;> apply sum_congr rfl <;> intro s _ <;> ring

def outsideWindowMeanF (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (R : ℕ) (theta : Fin R → ℝ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s *
    ∑ n ∈ probe Y, sampleWeight Y s n * outsideWindowErrorF f C Y η R theta s n

theorem outside_window_mean_f_le (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (R : ℕ) (hR : 0 < R) (hJ : 0 < TameParameters.J C Y η)
    (hbreit : 2 * R ≤ ell Y - TameParameters.x0 C Y) (theta : Fin R → ℝ) :
    outsideWindowMeanF f C Y η R theta ≤ 4 * R * outsideMean f C Y η := by
  unfold outsideWindowMeanF
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s *
        ∑ n ∈ probe Y, sampleWeight Y s n *
          (4 * R * (outsideCellsF f C Y η n).card / TameParameters.J C Y η) := by
      apply sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
      exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
        (outside_window_error_f_le f C Y η R hR hJ hbreit theta s n)
        (sample_weight_nonneg Y s n)
    _ = 4 * R * (∑ s : Fin (Q Y), initialWeight Y s *
        ∑ n ∈ probe Y, sampleWeight Y s n *
          ((outsideCellsF f C Y η n).card : ℝ) / TameParameters.J C Y η) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro s _
      apply sum_congr rfl
      intro n _
      ring
    _ = _ := by rw [outside_cells_f_assembly]

theorem model_window_char_sources_le {f : ℕ → ℕ} (hf : Class f)
    (C : ℕ) (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (s : Fin (Q Y)) {R : ℕ} (v : Fin R → Fin (TameParameters.J C Y η))
    (theta : Fin R → ℝ) :
    ‖(arithToKernel (modelField f C Y η (goodClass C Y) K)).windowChar s v theta -
      fullWindowCharF f C Y η s v theta‖ ≤
      2 * (4 / lambda Y ^ 4 +
        (∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping C Y n then 1 else 0)) +
        ∑ n ∈ probe Y, sampleWeight Y s n * (if squareError C Y n then 1 else 0)) +
      (∑ n ∈ probe Y, sampleWeight Y s n *
        ‖windowVectorTest theta (fun j =>
            ReadField.hits (arithList f C Y η (goodClass C Y) s n) (v j)) -
          windowVectorTest theta (fun j => ReadField.hits (fullArithList f C Y η s n) (v j))‖) +
      ∑ n ∈ probe Y, sampleWeight Y s n *
        ‖windowVectorTest theta (fun j => ReadField.hits (fullArithList f C Y η s n) (v j)) -
          windowVectorTest theta (fun j => fullCountF f C Y η n (v j))‖ := by
  let a := (arithToKernel (modelField f C Y η (goodClass C Y) K)).windowChar s v theta
  let b := retainedWindowCharF f C Y η s v theta
  let c := ∑ n ∈ probe Y, (sampleWeight Y s n : ℂ) *
    windowVectorTest theta (fun j => ReadField.hits (fullArithList f C Y η s n) (v j))
  let e := fullWindowCharF f C Y η s v theta
  have h1 := model_window_char_coupling_le hf C Y η K hdQ hdP hcover hPU s v theta
  have h2 := norm_sum_mul_sub_sum_mul_le (probe Y) (sampleWeight Y s)
    (fun n _ => sample_weight_nonneg Y s n)
    (fun n => windowVectorTest theta (fun j =>
      ReadField.hits (arithList f C Y η (goodClass C Y) s n) (v j)))
    (fun n => windowVectorTest theta (fun j => ReadField.hits (fullArithList f C Y η s n) (v j)))
  have h3 := norm_sum_mul_sub_sum_mul_le (probe Y) (sampleWeight Y s)
    (fun n _ => sample_weight_nonneg Y s n)
    (fun n => windowVectorTest theta (fun j => ReadField.hits (fullArithList f C Y η s n) (v j)))
    (fun n => windowVectorTest theta (fun j => fullCountF f C Y η n (v j)))
  have ht1 := norm_sub_le_norm_sub_add_norm_sub a b c
  have ht2 := norm_sub_le_norm_sub_add_norm_sub a c e
  change ‖a - b‖ ≤ _ at h1
  change ‖b - c‖ ≤ _ at h2
  change ‖c - e‖ ≤ _ at h3
  change ‖a - e‖ ≤ _
  linarith

private theorem window_mean_sum_swap_f {W N : Type*}
    (V : Finset W) (T : Finset N) (p : N → ℝ) (g : N → W → ℝ) :
    (∑ v ∈ V, ∑ n ∈ T, p n * g n v) / V.card =
      ∑ n ∈ T, p n * ((∑ v ∈ V, g n v) / V.card) := by
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro n _
  rw [← mul_sum, mul_div_assoc]

theorem sources_window_error_f_le_transfer {f : ℕ → ℕ} (hf : Class f)
    (C : ℕ) (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (R : ℕ) (hV : 0 < (windowFamily (words Y η) (TameParameters.x0 C Y) (ell Y) R).card)
    (theta : Fin R → ℝ) :
    sourcesWindowErrorF f C Y η (modelField f C Y η (goodClass C Y) K) R theta ≤
      2 * (4 / lambda Y ^ 4 + restCapMass C Y + squareMass C Y) +
      deletionWindowMeanF f C Y η R theta + outsideWindowMeanF f C Y η R theta := by
  let V := windowFamily (words Y η) (TameParameters.x0 C Y) (ell Y) R
  have hVne : (V.card : ℝ) ≠ 0 := by exact_mod_cast hV.ne'
  have hs (s : Fin (Q Y)) :
      (∑ v ∈ V,
        ‖(arithToKernel (modelField f C Y η (goodClass C Y) K)).windowChar s v theta -
          fullWindowCharF f C Y η s v theta‖) / V.card ≤
      2 * (4 / lambda Y ^ 4 +
        (∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping C Y n then 1 else 0)) +
        ∑ n ∈ probe Y, sampleWeight Y s n * (if squareError C Y n then 1 else 0)) +
      (∑ n ∈ probe Y, sampleWeight Y s n * deletionWindowErrorF f C Y η R theta s n) +
      ∑ n ∈ probe Y, sampleWeight Y s n * outsideWindowErrorF f C Y η R theta s n := by
    have hh := div_le_div_of_nonneg_right
      (sum_le_sum fun v (_hv : v ∈ V) =>
        model_window_char_sources_le hf C Y η K hdQ hdP hcover hPU s v theta)
      (Nat.cast_nonneg V.card : (0 : ℝ) ≤ V.card)
    simp only [sum_add_distrib, add_div] at hh
    rw [window_mean_sum_swap_f, window_mean_sum_swap_f] at hh
    simpa only [sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hVne,
      deletionWindowErrorF, outsideWindowErrorF, V] using hh
  have hrest : (∑ s : Fin (Q Y), initialWeight Y s *
      ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping C Y n then (1 : ℝ) else 0)) =
      restCapMass C Y := by
    rw [class_mean_eq_assembly]
    unfold restCapMass remainderCapping
    apply sum_congr rfl
    intro n _
    congr 1
    split_ifs <;> rfl
  have hsq : (∑ s : Fin (Q Y), initialWeight Y s *
      ∑ n ∈ probe Y, sampleWeight Y s n * (if squareError C Y n then (1 : ℝ) else 0)) =
      squareMass C Y := by
    rw [class_mean_eq_assembly]
    unfold squareMass squareError
    apply sum_congr rfl
    intro n _
    congr 1
    split_ifs <;> rfl
  have hc : (∑ s : Fin (Q Y), initialWeight Y s *
      (2 * (4 / lambda Y ^ 4 +
        (∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping C Y n then 1 else 0)) +
        ∑ n ∈ probe Y, sampleWeight Y s n * (if squareError C Y n then 1 else 0)))) =
      2 * (4 / lambda Y ^ 4 + restCapMass C Y + squareMass C Y) := by
    calc
      _ = ∑ s : Fin (Q Y), 2 * (initialWeight Y s * (4 / lambda Y ^ 4) +
          initialWeight Y s *
            (∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping C Y n then 1 else 0)) +
          initialWeight Y s *
            ∑ n ∈ probe Y, sampleWeight Y s n * (if squareError C Y n then 1 else 0)) := by
        apply sum_congr rfl
        intro s _
        ring
      _ = 2 * (((∑ s : Fin (Q Y), initialWeight Y s) * (4 / lambda Y ^ 4) +
          ∑ s : Fin (Q Y), initialWeight Y s *
            ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping C Y n then 1 else 0)) +
          ∑ s : Fin (Q Y), initialWeight Y s *
            ∑ n ∈ probe Y, sampleWeight Y s n * (if squareError C Y n then 1 else 0)) := by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul]
      _ = _ := by rw [initial_weight_sum, one_mul, hrest, hsq]
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s *
        (2 * (4 / lambda Y ^ 4 +
          (∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping C Y n then 1 else 0)) +
          ∑ n ∈ probe Y, sampleWeight Y s n * (if squareError C Y n then 1 else 0)) +
        (∑ n ∈ probe Y, sampleWeight Y s n * deletionWindowErrorF f C Y η R theta s n) +
        ∑ n ∈ probe Y, sampleWeight Y s n * outsideWindowErrorF f C Y η R theta s n) := by
      exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hs s) (initial_weight_nonneg Y s)
    _ = _ := by
      simpa only [mul_add, sum_add_distrib, deletionWindowMeanF,
        outsideWindowMeanF] using
        congrArg (fun z : ℝ => z + deletionWindowMeanF f C Y η R theta +
          outsideWindowMeanF f C Y η R theta) hc

theorem sources_window_error_f_le {f : ℕ → ℕ} (hf : Class f)
    (C : ℕ) (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (R : ℕ) (hR : 0 < R) (hJ : 0 < TameParameters.J C Y η)
    (hbreit : 2 * R ≤ ell Y - TameParameters.x0 C Y) (theta : Fin R → ℝ) :
    sourcesWindowErrorF f C Y η (modelField f C Y η (goodClass C Y) K) R theta ≤
      2 * (4 / lambda Y ^ 4 + restCapMass C Y + squareMass C Y) + 2 * badClassMass C Y +
        4 * R * deletionMass C Y η + 4 * R * outsideMean f C Y η := by
  have hd := window_family_density (words Y η) (TameParameters.x0 C Y) (ell Y) R hR hbreit
  have hJr : (0 : ℝ) < TameParameters.J C Y η := by exact_mod_cast hJ
  have hV : 0 < (windowFamily (words Y η) (TameParameters.x0 C Y) (ell Y) R).card := by
    have hh : (0 : ℝ) < (windowFamily (words Y η) (TameParameters.x0 C Y) (ell Y) R).card :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * TameParameters.J C Y η) hd
    exact_mod_cast hh
  have ht := sources_window_error_f_le_transfer hf C Y η K hdQ hdP hcover hPU R hV theta
  have hl := deletion_window_mean_f_le f C Y η R hR hJ hbreit K theta
  have ha := outside_window_mean_f_le f C Y η R hR hJ hbreit theta
  linarith

def sourcesErrorMajorantF (f : ℕ → ℕ) (C R : ℕ) (Y : ℝ) : ℝ :=
  2 * (4 / lambda Y ^ 4 + restCapMass C Y + squareMass C Y) + 2 * badClassMass C Y +
    4 * R * deletionMass C Y (1 / 2) + 4 * R * outsideMean f C Y (1 / 2)

theorem sources_error_majorant_f_tendsto {f : ℕ → ℕ} (hf : Class f)
    (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v) (R : ℕ) :
    Tendsto (sourcesErrorMajorantF f C R) atTop (𝓝 0) := by
  unfold sourcesErrorMajorantF
  have hd := deletionMass_tendsto C (1 / 2) (by norm_num) (by norm_num)
  have ha := outside_mean_half_tendsto hf.additive C hC1 hC
  simpa only [add_zero, mul_zero] using
    (((((coupling_error_tendsto.add (restCapMass_tendsto C)).add
      (squareMass_tendsto C)).const_mul 2).add
        ((badClassMass_tendsto C).const_mul 2)).add
          (hd.const_mul (4 * (R : ℝ)))).add (ha.const_mul (4 * (R : ℝ)))

theorem sources_window_error_f_eventually_le {f : ℕ → ℕ} (hf : Class f) (C : ℕ)
    {l : Filter ℝ} (hl : l ≤ atTop) (F : ∀ Y : ℝ, poissonField C Y)
    (hF : ∀ᶠ Y in l, isPoissonModel f C Y (F Y))
    (R : ℕ) (hR : 0 < R) (theta : ℝ → Fin R → ℝ) :
    ∀ᶠ Y in l, sourcesWindowErrorF f C Y (1 / 2) (F Y) R (theta Y) ≤
      sourcesErrorMajorantF f C R Y := by
  filter_upwards [hF, (lambda_tendsto.eventually_ge_atTop 1).filter_mono hl,
    (nu_tendsto.eventually_ge_atTop 1).filter_mono hl,
    eventually_p_le_window_upper.filter_mono hl,
    (poisson_cell_pos C).filter_mono hl,
    (poisson_window_width_eventually C R).filter_mono hl] with Y hFY hlam hnu hPU hJ hb
  obtain ⟨K, hK⟩ := hFY
  rw [hK]
  have hdsq : D Y ≤ D Y ^ 2 := by nlinarith [D_pos Y]
  apply sources_window_error_f_le hf C Y (1 / 2) K _ _ _ hPU R hR hJ hb (theta Y)
  · intro d hd
    exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos hd)
      ((dilations_le hd).trans hdsq)
  · intro d hd
    exact (dilations_le hd).trans (hdsq.trans (D_sq_le_P hlam hnu))
  · intro d hd p hp hpP
    exact prime_dvd_Q_div hlam hnu (dilations_pos hd) (dilations_le hd)
      (Nat.mem_primesLE.mpr ⟨hpP, hp⟩)

theorem sources_window_error_f_tendsto {f : ℕ → ℕ} (hf : Class f)
    (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {l : Filter ℝ} (hl : l ≤ atTop) (F : ∀ Y : ℝ, poissonField C Y)
    (hF : ∀ᶠ Y in l, isPoissonModel f C Y (F Y))
    (R : ℕ) (hR : 0 < R) (theta : ℝ → Fin R → ℝ) :
    Tendsto (fun Y => sourcesWindowErrorF f C Y (1 / 2) (F Y) R (theta Y)) l (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun Y =>
    sources_window_error_f_nonneg f C Y (1 / 2) (F Y) R (theta Y))
    (sources_window_error_f_eventually_le hf C hl F hF R hR theta)
    ((sources_error_majorant_f_tendsto hf C hC1 hC R).mono_left hl)

#print axioms full_count_f_eq_outside
#print axioms sources_window_error_f_le
#print axioms sources_window_error_f_tendsto

end LambertDigits.Additive.Model.TameModel
