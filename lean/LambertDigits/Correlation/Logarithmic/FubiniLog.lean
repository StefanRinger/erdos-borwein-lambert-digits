import LambertDigits.Foundations.Canonical.PrimeInputs.Assumptions
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Universal Fubini identity between the dyadic integral and the logarithmic sum

For every sequence `a: ℕ → ℂ` with `∀ n, ‖a n‖ ≤ 1`
and all real `1 ≤ U ≤ V` (including short intervals `V < 2U`):
`‖∫ u in Icc U V, ((1/u) * ∑_{u < n ≤ 2u} a n) / u - ∑_{U < n ≤ V} a n / n‖ ≤ 5`.

This verifies both the bridge `TaoTeraevainen31ii → hStar` and the signed
dilation reduction in the correlation appendix.
-/

noncomputable section
open Finset MeasureTheory
open scoped BigOperators Topology Classical

namespace LambertDigits.Correlation.Logarithmic

/-- The dyadic mean `(1/u) ∑_{u < n ≤ 2u} a(n)`. -/
def dyadicMean (a : ℕ → ℂ) (u : ℝ) : ℂ :=
  (1 / (u : ℂ)) * ∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊2 * u⌋₊, a n

/-- Exact integral `∫ u in Icc a b, 1 / u^2 = 1/a - 1/b` for `0 < a ≤ b`. -/
theorem setIntegral_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in Set.Icc a b, (1 : ℝ) / u ^ (2 : ℕ) = 1 / a - 1 / b := by
  have h1 : ∫ u in Set.Icc a b, (1 : ℝ) / u ^ (2 : ℕ) =
      ∫ u in a..b, u ^ (-2 : ℤ) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, one_div]
  rw [h1]
  have h0 : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    intro hmem
    linarith [hmem.1]
  rw [integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := (ha.trans_le hab).ne'
  norm_num
  field_simp
  ring

/-- Integrability of `u ↦ (1: ℝ) / u^2` on `Icc a b` for `0 < a`.
-/
theorem integrableOn_inv_sq {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => (1 : ℝ) / u ^ (2 : ℕ)) (Set.Icc a b) := by
  apply ContinuousOn.integrableOn_Icc
  intro u hu
  have hu0 : u ≠ 0 := (ha.trans_le hu.1).ne'
  exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)).continuousWithinAt

/-- Elementary bound `∑_{n ∈ Ioc ⌊U⌋₊ ⌊V⌋₊} 1/n ≤ (V - U + 1) / U` for `1 ≤ U ≤ V`. -/
theorem sum_inv_Ioc_le {U V : ℝ} (hU : 1 ≤ U) (hUV : U ≤ V) :
    ∑ n ∈ Finset.Ioc ⌊U⌋₊ ⌊V⌋₊, (1 : ℝ) / (n : ℝ) ≤ (V - U + 1) / U := by
  have hU0 : 0 < U := by linarith
  have hV0 : 0 ≤ V := by linarith
  have hterm : ∀ n ∈ Finset.Ioc ⌊U⌋₊ ⌊V⌋₊, (1 : ℝ) / (n : ℝ) ≤ 1 / U := by
    intro n hn
    have hlt : U < (n : ℝ) := (Nat.floor_lt (by linarith)).mp (mem_Ioc.mp hn).1
    exact one_div_le_one_div_of_le hU0 hlt.le
  calc
    ∑ n ∈ Finset.Ioc ⌊U⌋₊ ⌊V⌋₊, (1 : ℝ) / (n : ℝ)
      ≤ ∑ _n ∈ Finset.Ioc ⌊U⌋₊ ⌊V⌋₊, (1 : ℝ) / U := Finset.sum_le_sum hterm
    _ = ((Finset.Ioc ⌊U⌋₊ ⌊V⌋₊).card : ℝ) / U := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ (V - U + 1) / U := by
        apply div_le_div_of_nonneg_right _ hU0.le
        rw [Nat.card_Ioc]
        have hfl : ⌊U⌋₊ ≤ ⌊V⌋₊ := Nat.floor_mono hUV
        rw [Nat.cast_sub hfl]
        have h1 : (⌊V⌋₊ : ℝ) ≤ V := Nat.floor_le hV0
        have h2 : U < (⌊U⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one U
        linarith

/-- For `0 ≤ u`, one has `n ∈ Ioc ⌊u⌋₊ ⌊2*u⌋₊ ↔ u ∈ Ico (n/2) n`. -/
theorem mem_Ioc_floor_iff_mem_Ico {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    n ∈ Finset.Ioc ⌊u⌋₊ ⌊2 * u⌋₊ ↔ u ∈ Set.Ico ((n : ℝ) / 2) (n : ℝ) := by
  rw [Finset.mem_Ioc, Set.mem_Ico, Nat.floor_lt hu, Nat.le_floor_iff (by linarith)]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- For fixed `n`, the integral of `u ↦ 1_{u ∈ [n/2, n)} / u²` over `[U, V]`
equals `1 / max U (n/2) - 1 / min V n` if `max U (n/2) ≤ min V n`, and `0` otherwise. -/
theorem setIntegral_indicator_inv_sq {U V : ℝ} (hU : 1 ≤ U) (n : ℕ) :
    ∫ u in Set.Icc U V,
      Set.indicator (Set.Ico ((n : ℝ) / 2) (n : ℝ)) (fun u => (1 : ℝ) / u ^ (2 : ℕ)) u =
    if max U ((n : ℝ) / 2) ≤ min V (n : ℝ) then
      1 / max U ((n : ℝ) / 2) - 1 / min V (n : ℝ)
    else 0 := by
  rw [setIntegral_indicator measurableSet_Ico]
  let lo := max U ((n : ℝ) / 2)
  let hi := min V (n : ℝ)
  by_cases hle : lo ≤ hi
  · rw [if_pos hle]
    have hlo_pos : 0 < lo := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hset : ((Set.Icc U V ∩ Set.Ico ((n : ℝ) / 2) (n : ℝ)) : Set ℝ) =ᵐ[volume]
        (Set.Icc lo hi : Set ℝ) := by
      have hsub1 : Set.Ioo lo hi ⊆ Set.Icc U V ∩ Set.Ico ((n : ℝ) / 2) (n : ℝ) := by
        intro u hu
        refine ⟨⟨(le_max_left _ _).trans hu.1.le, hu.2.le.trans (min_le_left _ _)⟩,
                ⟨(le_max_right _ _).trans hu.1.le, hu.2.trans_le (min_le_right _ _)⟩⟩
      have hsub2 : Set.Icc U V ∩ Set.Ico ((n : ℝ) / 2) (n : ℝ) ⊆ Set.Icc lo hi := by
        intro u hu
        exact ⟨max_le hu.1.1 hu.2.1, le_min hu.1.2 hu.2.2.le⟩
      have h1 : (Set.Ioo lo hi : Set ℝ) =ᵐ[volume] (Set.Icc lo hi : Set ℝ) := Ioo_ae_eq_Icc
      filter_upwards [h1] with u hu
      exact propext ⟨fun h => hsub2 h, fun h => hsub1 (hu.mpr h)⟩
    rw [setIntegral_congr_set hset, setIntegral_inv_sq hlo_pos hle]
  · rw [if_neg hle]
    have hempty : Set.Icc U V ∩ Set.Ico ((n : ℝ) / 2) (n : ℝ) = ∅ := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ico, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hU', hV'⟩, ⟨hn1, hn2⟩⟩
      apply hle
      exact (max_le hU' hn1).trans (le_min hV' hn2.le)
    rw [hempty, setIntegral_empty]

/-- **Universal Fubini identity (Lemma, error `≤ 5`):**
for every 1-bounded sequence `a: ℕ → ℂ` and all real `1 ≤ U ≤ V`
(including short intervals `V < 2U`), one has
`‖∫ u in Icc U V, dyadicMean a u / u - ∑_{U < n ≤ V} a n / n‖ ≤ 5`.
-/
theorem norm_integral_dyadic_mean_sub_log_sum_le
    (a : ℕ → ℂ) (ha : ∀ n : ℕ, ‖a n‖ ≤ 1)
    {U V : ℝ} (hU : 1 ≤ U) (hUV : U ≤ V) :
    ‖(∫ u in Set.Icc U V, dyadicMean a u / (u : ℂ)) -
      ∑ n ∈ Finset.Ioc ⌊U⌋₊ ⌊V⌋₊, a n / (n : ℂ)‖ ≤ 5 := by
  have hU0 : 0 < U := by linarith
  have hV0 : 0 < V := by linarith
  
  let S_all := Finset.Ioc ⌊U⌋₊ ⌊2 * V⌋₊
  have hint_eq : ∀ u ∈ Set.Icc U V,
      dyadicMean a u / (u : ℂ) =
      ∑ n ∈ S_all,
        a n * ((Set.indicator (Set.Ico ((n : ℝ) / 2) (n : ℝ))
          (fun t : ℝ => (1 : ℝ) / t ^ (2 : ℕ)) u : ℝ) : ℂ) := by
    intro u hu
    have hu0 : 0 ≤ u := by linarith [hu.1]
    have hsub : Finset.Ioc ⌊u⌋₊ ⌊2 * u⌋₊ ⊆ S_all := by
      intro n hn
      rw [mem_Ioc] at hn ⊢
      exact ⟨(Nat.floor_mono hu.1).trans_lt hn.1,
             hn.2.trans (Nat.floor_mono (by linarith [hu.2]))⟩
    unfold dyadicMean
    have hrew : (1 / (u : ℂ)) * (∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊2 * u⌋₊, a n) / (u : ℂ) =
        ∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊2 * u⌋₊, a n * (((1 : ℝ) / u ^ (2 : ℕ) : ℝ) : ℂ) := by
      rw [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl; intro n _
      push_cast
      ring
    rw [hrew, ← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl; intro n hn
      rw [Set.indicator_of_mem ((mem_Ioc_floor_iff_mem_Ico hu0 n).mp hn)]
    · intro n _ hn
      rw [Set.indicator_of_notMem (mt (mem_Ioc_floor_iff_mem_Ico hu0 n).mpr hn)]
      simp
  have hint_sum :
      ∫ u in Set.Icc U V, dyadicMean a u / (u : ℂ) =
      ∑ n ∈ S_all,
        a n * ((if max U ((n : ℝ) / 2) ≤ min V (n : ℝ) then
                  1 / max U ((n : ℝ) / 2) - 1 / min V (n : ℝ)
                else 0 : ℝ) : ℂ) := by
    rw [setIntegral_congr_fun measurableSet_Icc hint_eq]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl; intro n _
      have hi : IntegrableOn (Set.indicator (Set.Ico ((n : ℝ) / 2) (n : ℝ))
          (fun t : ℝ => (1 : ℝ) / t ^ (2 : ℕ))) (Set.Icc U V) :=
        (integrableOn_inv_sq hU0).indicator measurableSet_Ico
      rw [integral_const_mul]
      change a n * ∫ u in Set.Icc U V, Complex.ofRealCLM (Set.indicator (Set.Ico ((n : ℝ) / 2) (n : ℝ))
          (fun t : ℝ => (1 : ℝ) / t ^ (2 : ℕ)) u) = _
      rw [Complex.ofRealCLM.integral_comp_comm hi]
      exact congrArg (fun r : ℝ => a n * (r : ℂ)) (setIntegral_indicator_inv_sq hU n)
    · intro n _
      have hi : IntegrableOn (Set.indicator (Set.Ico ((n : ℝ) / 2) (n : ℝ))
          (fun t : ℝ => (1 : ℝ) / t ^ (2 : ℕ))) (Set.Icc U V) :=
        (integrableOn_inv_sq hU0).indicator measurableSet_Ico
      exact (Complex.ofRealCLM.integrable_comp hi).const_mul (a n)
  rw [hint_sum]
  
  by_cases hshort : V ≤ 2 * U
  · 
    have hlog_part : ‖∑ n ∈ Finset.Ioc ⌊U⌋₊ ⌊V⌋₊, a n / (n : ℂ)‖ ≤ 2 := by
      calc
        ‖∑ n ∈ Finset.Ioc ⌊U⌋₊ ⌊V⌋₊, a n / (n : ℂ)‖
          ≤ ∑ n ∈ Finset.Ioc ⌊U⌋₊ ⌊V⌋₊, ‖a n / (n : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Ioc ⌊U⌋₊ ⌊V⌋₊, (1 : ℝ) / (n : ℝ) := by
            apply Finset.sum_le_sum; intro n _
            rw [norm_div, Complex.norm_natCast]
            exact div_le_div_of_nonneg_right (ha n) (Nat.cast_nonneg n)
        _ ≤ (V - U + 1) / U := sum_inv_Ioc_le hU hUV
        _ ≤ 2 := by
            rw [div_le_iff₀ hU0]; linarith
    have hint_part :
        ‖∑ n ∈ S_all,
          a n * ((if max U ((n : ℝ) / 2) ≤ min V (n : ℝ) then
                    1 / max U ((n : ℝ) / 2) - 1 / min V (n : ℝ)
                  else 0 : ℝ) : ℂ)‖ ≤ 3 := by
      calc
        ‖∑ n ∈ S_all,
            a n * ((if max U ((n : ℝ) / 2) ≤ min V (n : ℝ) then
                      1 / max U ((n : ℝ) / 2) - 1 / min V (n : ℝ)
                    else 0 : ℝ) : ℂ)‖
          ≤ ∑ n ∈ S_all,
              ‖a n * ((if max U ((n : ℝ) / 2) ≤ min V (n : ℝ) then
                        1 / max U ((n : ℝ) / 2) - 1 / min V (n : ℝ)
                      else 0 : ℝ) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ S_all, (1 : ℝ) / (2 * U) := by
            apply Finset.sum_le_sum; intro n _
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hw : |if max U ((n : ℝ) / 2) ≤ min V (n : ℝ) then
                        1 / max U ((n : ℝ) / 2) - 1 / min V (n : ℝ) else 0| ≤ 1 / (2 * U) := by
              split_ifs with hle
              · have hlo_pos : 0 < max U ((n : ℝ) / 2) := lt_of_lt_of_le hU0 (le_max_left _ _)
                have hhi_pos : 0 < min V (n : ℝ) := lt_of_lt_of_le hlo_pos hle
                have hnn : 0 ≤ 1 / max U ((n : ℝ) / 2) - 1 / min V (n : ℝ) :=
                  sub_nonneg.mpr (one_div_le_one_div_of_le hlo_pos hle)
                rw [abs_of_nonneg hnn]
                have h1 : 1 / max U ((n : ℝ) / 2) ≤ 1 / U :=
                  one_div_le_one_div_of_le hU0 (le_max_left _ _)
                have h2 : 1 / (2 * U) ≤ 1 / min V (n : ℝ) :=
                  one_div_le_one_div_of_le hhi_pos ((min_le_left _ _).trans hshort)
                have hhalf : 1 / U - 1 / (2 * U) = 1 / (2 * U) := by
                  field_simp [hU0.ne']; ring
                linarith
              · rw [abs_zero]; positivity
            calc
              ‖a n‖ * |if max U ((n : ℝ) / 2) ≤ min V (n : ℝ) then
                        1 / max U ((n : ℝ) / 2) - 1 / min V (n : ℝ) else 0|
                ≤ 1 * (1 / (2 * U)) := mul_le_mul (ha n) hw (abs_nonneg _) zero_le_one
              _ = 1 / (2 * U) := one_mul _
        _ = (S_all.card : ℝ) / (2 * U) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ 3 := by
            rw [div_le_iff₀ (by positivity : 0 < 2 * U)]
            dsimp [S_all]
            rw [Nat.card_Ioc]
            have hfl : ⌊U⌋₊ ≤ ⌊2 * V⌋₊ := Nat.floor_mono (by linarith)
            rw [Nat.cast_sub hfl]
            have h1 : (⌊2 * V⌋₊ : ℝ) ≤ 2 * V := Nat.floor_le (by linarith)
            have h2 : U < (⌊U⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one U
            linarith
    have htri := norm_sub_le
      (∑ n ∈ S_all,
        a n * ((if max U ((n : ℝ) / 2) ≤ min V (n : ℝ) then
                  1 / max U ((n : ℝ) / 2) - 1 / min V (n : ℝ)
                else 0 : ℝ) : ℂ))
      (∑ n ∈ Finset.Ioc ⌊U⌋₊ ⌊V⌋₊, a n / (n : ℂ))
    linarith
  · 
    push Not at hshort
    let w : ℕ → ℝ := fun n =>
      if max U ((n : ℝ) / 2) ≤ min V (n : ℝ) then
        1 / max U ((n : ℝ) / 2) - 1 / min V (n : ℝ)
      else 0
    let S₁ := Finset.Ioc ⌊U⌋₊ ⌊2 * U⌋₊
    let S₂ := Finset.Ioc ⌊2 * U⌋₊ ⌊V⌋₊
    let S₃ := Finset.Ioc ⌊V⌋₊ ⌊2 * V⌋₊
    have hfl1 : ⌊U⌋₊ ≤ ⌊2 * U⌋₊ := Nat.floor_mono (by linarith)
    have hfl2 : ⌊2 * U⌋₊ ≤ ⌊V⌋₊ := Nat.floor_mono hshort.le
    have hfl3 : ⌊V⌋₊ ≤ ⌊2 * V⌋₊ := Nat.floor_mono (by linarith)
    
    have hsplit_all : ∀ f : ℕ → ℂ,
        ∑ n ∈ S_all, f n = (∑ n ∈ S₁, f n) + (∑ n ∈ S₂, f n) + (∑ n ∈ S₃, f n) := by
      intro f
      have h12 : S₁ ∪ S₂ = Finset.Ioc ⌊U⌋₊ ⌊V⌋₊ := Finset.Ioc_union_Ioc_eq_Ioc hfl1 hfl2
      have h123 : Finset.Ioc ⌊U⌋₊ ⌊V⌋₊ ∪ S₃ = S_all :=
        Finset.Ioc_union_Ioc_eq_Ioc (hfl1.trans hfl2) hfl3
      rw [← h123, Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
          ← h12, Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]
    have hsplit_log : ∀ f : ℕ → ℂ,
        ∑ n ∈ Finset.Ioc ⌊U⌋₊ ⌊V⌋₊, f n = (∑ n ∈ S₁, f n) + (∑ n ∈ S₂, f n) := by
      intro f
      rw [← Finset.Ioc_union_Ioc_eq_Ioc hfl1 hfl2,
          Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]
    
    have hw_S₂ : ∀ n ∈ S₂, w n = 1 / (n : ℝ) := by
      intro n hn
      rw [mem_Ioc] at hn
      have hlo : 2 * U < (n : ℝ) := (Nat.floor_lt (by linarith)).mp hn.1
      have hhi : (n : ℝ) ≤ V := (Nat.le_floor_iff hV0.le).mp hn.2
      have hmax : max U ((n : ℝ) / 2) = (n : ℝ) / 2 := max_eq_right (by linarith)
      have hmin : min V (n : ℝ) = (n : ℝ) := min_eq_right hhi
      dsimp [w]
      rw [hmax, hmin, if_pos (by linarith)]
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    have hS₂_eq : ∑ n ∈ S₂, a n * ((w n : ℝ) : ℂ) = ∑ n ∈ S₂, a n / (n : ℂ) := by
      apply Finset.sum_congr rfl; intro n hn
      rw [hw_S₂ n hn]
      push_cast
      rw [mul_one_div]
    change ‖(∑ n ∈ S_all, a n * ((w n : ℝ) : ℂ)) -
        ∑ n ∈ Finset.Ioc ⌊U⌋₊ ⌊V⌋₊, a n / (n : ℂ)‖ ≤ 5
    rw [hsplit_all, hsplit_log, hS₂_eq]
    have hcancel :
        ((∑ n ∈ S₁, a n * ((w n : ℝ) : ℂ)) + (∑ n ∈ S₂, a n / (n : ℂ)) +
          (∑ n ∈ S₃, a n * ((w n : ℝ) : ℂ))) -
        ((∑ n ∈ S₁, a n / (n : ℂ)) + (∑ n ∈ S₂, a n / (n : ℂ))) =
        (∑ n ∈ S₁, a n * ((w n : ℝ) : ℂ)) + (∑ n ∈ S₃, a n * ((w n : ℝ) : ℂ)) -
        (∑ n ∈ S₁, a n / (n : ℂ)) := by ring
    rw [hcancel]
    
    have hb1 : ‖∑ n ∈ S₁, a n * ((w n : ℝ) : ℂ)‖ ≤ 1 := by
      calc
        ‖∑ n ∈ S₁, a n * ((w n : ℝ) : ℂ)‖
          ≤ ∑ n ∈ S₁, ‖a n * ((w n : ℝ) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ S₁, (1 : ℝ) / (2 * U) := by
            apply Finset.sum_le_sum; intro n hn
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hn_hi : (n : ℝ) ≤ 2 * U := (Nat.le_floor_iff (by linarith)).mp (mem_Ioc.mp hn).2
            have hn_lo : U < (n : ℝ) := (Nat.floor_lt hU0.le).mp (mem_Ioc.mp hn).1
            have hw1 : |w n| ≤ 1 / (2 * U) := by
              dsimp [w]
              have hmax : max U ((n : ℝ) / 2) = U := max_eq_left (by linarith)
              have hmin : min V (n : ℝ) = (n : ℝ) := min_eq_right (by linarith)
              rw [hmax, hmin, if_pos hn_lo.le, abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hU0 hn_lo.le))]
              have h2 : 1 / (2 * U) ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le (by linarith) hn_hi
              have hhalf : 1 / U - 1 / (2 * U) = 1 / (2 * U) := by
                field_simp [hU0.ne']; ring
              linarith
            exact (mul_le_mul (ha n) hw1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        _ = (S₁.card : ℝ) / (2 * U) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ 1 := by
            rw [div_le_iff₀ (by positivity : 0 < 2 * U)]
            dsimp [S₁]
            rw [Nat.card_Ioc, Nat.cast_sub hfl1]
            have h1 : (⌊2 * U⌋₊ : ℝ) ≤ 2 * U := Nat.floor_le (by linarith)
            have h2 : U < (⌊U⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one U
            linarith
    have hb2 : ‖∑ n ∈ S₃, a n * ((w n : ℝ) : ℂ)‖ ≤ 2 := by
      calc
        ‖∑ n ∈ S₃, a n * ((w n : ℝ) : ℂ)‖
          ≤ ∑ n ∈ S₃, ‖a n * ((w n : ℝ) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ S₃, (1 : ℝ) / V := by
            apply Finset.sum_le_sum; intro n hn
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hn_lo : V < (n : ℝ) := (Nat.floor_lt hV0.le).mp (mem_Ioc.mp hn).1
            have hn_hi : (n : ℝ) ≤ 2 * V := (Nat.le_floor_iff (by linarith)).mp (mem_Ioc.mp hn).2
            have hw3 : |w n| ≤ 1 / V := by
              dsimp [w]
              have hmax : max U ((n : ℝ) / 2) = (n : ℝ) / 2 := max_eq_right (by linarith)
              have hmin : min V (n : ℝ) = V := min_eq_left hn_lo.le
              rw [hmax, hmin, if_pos (by linarith),
                  abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith)))]
              have h2 : 1 / ((n : ℝ) / 2) ≤ 2 / V := by
                rw [one_div_div]
                exact div_le_div_of_nonneg_left (by norm_num) hV0 hn_lo.le
              have hhalf : 2 / V - 1 / V = 1 / V := by ring
              linarith
            exact (mul_le_mul (ha n) hw3 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        _ = (S₃.card : ℝ) / V := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ 2 := by
            rw [div_le_iff₀ hV0]
            dsimp [S₃]
            rw [Nat.card_Ioc, Nat.cast_sub hfl3]
            have h1 : (⌊2 * V⌋₊ : ℝ) ≤ 2 * V := Nat.floor_le (by linarith)
            have h2 : V < (⌊V⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one V
            linarith
    have hb3 : ‖∑ n ∈ S₁, a n / (n : ℂ)‖ ≤ 2 := by
      calc
        ‖∑ n ∈ S₁, a n / (n : ℂ)‖
          ≤ ∑ n ∈ S₁, ‖a n / (n : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ S₁, (1 : ℝ) / (n : ℝ) := by
            apply Finset.sum_le_sum; intro n _
            rw [norm_div, Complex.norm_natCast]
            exact div_le_div_of_nonneg_right (ha n) (Nat.cast_nonneg n)
        _ ≤ (2 * U - U + 1) / U := sum_inv_Ioc_le hU (by linarith)
        _ ≤ 2 := by rw [div_le_iff₀ hU0]; linarith
    have htri1 := norm_sub_le
      ((∑ n ∈ S₁, a n * ((w n : ℝ) : ℂ)) + (∑ n ∈ S₃, a n * ((w n : ℝ) : ℂ)))
      (∑ n ∈ S₁, a n / (n : ℂ))
    have htri2 := norm_add_le
      (∑ n ∈ S₁, a n * ((w n : ℝ) : ℂ)) (∑ n ∈ S₃, a n * ((w n : ℝ) : ℂ))
    linarith

#print axioms norm_integral_dyadic_mean_sub_log_sum_le

end LambertDigits.Correlation.Logarithmic
