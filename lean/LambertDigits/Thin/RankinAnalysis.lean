import LambertDigits.Thin.RankinDefinitions
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Auxiliary analytic bounds for Rankin's argument in (9.8) -/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin

theorem sum_Icc_neg_rpow_le {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, (n : ℝ) ^ (-s)) ≤
      1 + (N : ℝ) ^ (1 - s) / (1 - s) := by
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-s)) (Set.Icc 1 (N : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx.1)
      hxy (neg_nonpos.mpr hs.le)
  have hint : (∑ n ∈ Ico 1 N, ((n + 1 : ℕ) : ℝ) ^ (-s)) ≤
      ∫ x in (1 : ℝ)..(N : ℝ), x ^ (-s) := by
    simpa only [Nat.cast_one] using
      AntitoneOn.sum_le_integral_Ico (f := fun x : ℝ => x ^ (-s)) hN
        (by simpa only [Nat.cast_one] using hanti)
  have hdecomp : (∑ n ∈ Icc 1 N, (n : ℝ) ^ (-s)) =
      1 + ∑ n ∈ Ico 1 N, ((n + 1 : ℕ) : ℝ) ^ (-s) := by
    rw [← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_eq_sum_Ico_succ_bot (show 1 < N + 1 by omega)]
    simp only [Nat.cast_one, Real.one_rpow]
    congr 1
    exact (Finset.sum_Ico_add' (fun n : ℕ => (n : ℝ) ^ (-s)) 1 N 1).symm
  rw [hdecomp]
  apply add_le_add (le_refl (1 : ℝ))
  calc
    (∑ n ∈ Ico 1 N, ((n + 1 : ℕ) : ℝ) ^ (-s)) ≤
        ∫ x in (1 : ℝ)..(N : ℝ), x ^ (-s) := hint
    _ = ((N : ℝ) ^ (1 - s) - 1) / (1 - s) := by
      rw [integral_rpow (Or.inl (show -1 < -s by linarith))]
      rw [show -s + 1 = 1 - s by ring]
      simp only [Real.one_rpow]
    _ ≤ (N : ℝ) ^ (1 - s) / (1 - s) := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      linarith

/-- The explicit logarithmic Euler-product majorant used in the paper. -/
theorem rankin_product_le_exp {s y : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hy : 1 ≤ y) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime → (p : ℝ) ≤ y) :
    (∏ p ∈ P with p.Prime, (1 - (p : ℝ) ^ (-s))⁻¹) ≤
      Real.exp ((1 + y ^ (1 - s) / (1 - s)) / (1 - (2 : ℝ) ^ (-s))) := by
  have htwo : (2 : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hden : 0 < 1 - (2 : ℝ) ^ (-s) := sub_pos.mpr htwo
  have hlocal (p : ℕ) (hp : p ∈ P.filter Nat.Prime) :
      Real.log ((1 - (p : ℝ) ^ (-s))⁻¹) ≤
        (p : ℝ) ^ (-s) / (1 - (2 : ℝ) ^ (-s)) := by
    have hprime := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
    have hu0 : 0 ≤ (p : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hu : (p : ℝ) ^ (-s) ≤ (2 : ℝ) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
    have hpu : 0 < 1 - (p : ℝ) ^ (-s) := by linarith
    calc
      Real.log ((1 - (p : ℝ) ^ (-s))⁻¹) ≤
          (1 - (p : ℝ) ^ (-s))⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr hpu)
      _ = (p : ℝ) ^ (-s) / (1 - (p : ℝ) ^ (-s)) := by
        field_simp
        ring
      _ ≤ (p : ℝ) ^ (-s) / (1 - (2 : ℝ) ^ (-s)) := by
        gcongr
  have hsum : (∑ p ∈ P with p.Prime, (p : ℝ) ^ (-s)) ≤
      1 + y ^ (1 - s) / (1 - s) := by
    have hsub : P.filter Nat.Prime ⊆ Icc 1 ⌊y⌋₊ := by
      intro p hp
      obtain ⟨hpP, hpPrime⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨hpPrime.one_le, Nat.le_floor (hP p hpP hpPrime)⟩
    calc
      (∑ p ∈ P with p.Prime, (p : ℝ) ^ (-s)) ≤
          ∑ n ∈ Icc 1 ⌊y⌋₊, (n : ℝ) ^ (-s) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ 1 + (⌊y⌋₊ : ℝ) ^ (1 - s) / (1 - s) :=
        sum_Icc_neg_rpow_le hs hs1 (Nat.le_floor (by simpa using hy))
      _ ≤ 1 + y ^ (1 - s) / (1 - s) := by
        gcongr
        · exact Nat.floor_le (zero_le_one.trans hy)
  apply Real.le_exp_of_log_le
  rw [Real.log_prod (fun p hp => by
    apply inv_ne_zero
    apply ne_of_gt
    have hpprime := (Finset.mem_filter.mp hp).2
    have hplt : (p : ℝ) ^ (-s) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpprime.one_lt) (by linarith)
    linarith)]
  calc
    (∑ p ∈ P with p.Prime, Real.log ((1 - (p : ℝ) ^ (-s))⁻¹)) ≤
        ∑ p ∈ P with p.Prime, (p : ℝ) ^ (-s) / (1 - (2 : ℝ) ^ (-s)) :=
      Finset.sum_le_sum hlocal
    _ = (∑ p ∈ P with p.Prime, (p : ℝ) ^ (-s)) / (1 - (2 : ℝ) ^ (-s)) := by
      rw [Finset.sum_div]
    _ ≤ (1 + y ^ (1 - s) / (1 - s)) / (1 - (2 : ℝ) ^ (-s)) :=
      div_le_div_of_nonneg_right hsum hden.le

/-- A power with exponent below one is eventually exceeded by every
positive multiple of the identity. -/
theorem eventually_mul_rpow_le_linear (C r ε : ℝ) (hr : r < 1) (hε : 0 < ε) :
    ∀ᶠ u : ℝ in atTop, C * u ^ r ≤ ε * u := by
  have hlim : Tendsto (fun u : ℝ => C * u ^ (r - 1)) atTop (𝓝 0) := by
    simpa only [neg_sub, mul_zero] using
      (tendsto_rpow_neg_atTop (show 0 < 1 - r by linarith)).const_mul C
  have hsmall : ∀ᶠ u : ℝ in atTop, C * u ^ (r - 1) < ε :=
    (tendsto_order.mp hlim).2 ε hε
  filter_upwards [hsmall, eventually_gt_atTop (0 : ℝ)] with u hu hu0
  calc
    C * u ^ r = (C * u ^ (r - 1)) * u := by
      rw [mul_assoc]
      congr 1
      calc
        u ^ r = u ^ ((r - 1) + 1) := by congr 1; ring
        _ = u ^ (r - 1) * u ^ (1 : ℝ) := Real.rpow_add hu0 _ _
        _ = u ^ (r - 1) * u := by rw [Real.rpow_one]
    _ ≤ ε * u := mul_le_mul_of_nonneg_right hu.le hu0.le

/-- With a logarithmically growing smoothness cutoff, the extra
power `t^(1/20)` absorbs the finite Euler product. -/
theorem rankin_logarithmic_eventually (k : ℝ) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      t ^ ((1 : ℝ) / 20) *
        Real.exp ((1 + (k * Real.log t) ^ (1 - (1 : ℝ) / 20) /
          (1 - (1 : ℝ) / 20)) / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 20))) ≤
        C * t ^ ((1 : ℝ) / 10) := by
  let d : ℝ := 1 - (2 : ℝ) ^ (-(1 : ℝ) / 20)
  let r : ℝ := 1 - (1 : ℝ) / 20
  let K : ℝ := k ^ r / (r * d)
  have hd : 0 < d := by
    dsimp [d]
    exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hr : 0 < r := by dsimp [r]; norm_num
  refine ⟨Real.exp (1 / d), Real.exp_pos _, ?_⟩
  have hsmall := eventually_mul_rpow_le_linear K r ((1 : ℝ) / 20)
    (by dsimp [r]; norm_num) (by norm_num)
  filter_upwards [Real.tendsto_log_atTop.eventually hsmall,
    eventually_gt_atTop (1 : ℝ)] with t ht ht1
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlog : 0 ≤ Real.log t := Real.log_nonneg ht1.le
  have hexp : ((1 + (k * Real.log t) ^ r / r) / d) ≤
      1 / d + ((1 : ℝ) / 20) * Real.log t := by
    calc
      (1 + (k * Real.log t) ^ r / r) / d = 1 / d + K * Real.log t ^ r := by
        rw [Real.mul_rpow hk.le hlog]
        dsimp [K]
        field_simp
      _ ≤ 1 / d + ((1 : ℝ) / 20) * Real.log t := add_le_add le_rfl ht
  have heq : Real.exp (((1 : ℝ) / 20) * Real.log t) = t ^ ((1 : ℝ) / 20) := by
    rw [Real.rpow_def_of_pos ht0]
    congr 1
    ring
  change t ^ ((1 : ℝ) / 20) * Real.exp ((1 + (k * Real.log t) ^ r / r) / d) ≤ _
  calc
    t ^ ((1 : ℝ) / 20) * Real.exp ((1 + (k * Real.log t) ^ r / r) / d) ≤
        t ^ ((1 : ℝ) / 20) * Real.exp (1 / d + ((1 : ℝ) / 20) * Real.log t) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (Real.rpow_nonneg ht0.le _)
    _ = Real.exp (1 / d) * (t ^ ((1 : ℝ) / 20) * t ^ ((1 : ℝ) / 20)) := by
      rw [Real.exp_add, heq]
      ring
    _ = Real.exp (1 / d) * t ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_add ht0]
      norm_num

end LambertDigits.Thin
