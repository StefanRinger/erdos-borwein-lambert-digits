import LambertDigits.Thin.RankinDefinitions
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # The dyadic bound (9.9), by finite counting -/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin

def dyadicMajorant (k : ℕ) : ℝ :=
  ((k : ℝ) + 2) ^ 2 * ((2 : ℝ) ^ (-(9 : ℝ) / 10)) ^ k

theorem dyadicMajorant_nonneg (k : ℕ) : 0 ≤ dyadicMajorant k := by
  unfold dyadicMajorant
  positivity

theorem summable_dyadicMajorant : Summable dyadicMajorant := by
  let r : ℝ := (2 : ℝ) ^ (-(9 : ℝ) / 10)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [r]; positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h₂ := summable_pow_mul_geometric_of_norm_lt_one 2 hr
  have h₁ := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left 4
  have h₀ := (summable_geometric_of_norm_lt_one hr).mul_left 4
  apply (h₂.add h₁ |>.add h₀).congr
  intro k
  dsimp [dyadicMajorant, r]
  ring

/-- A fixed absolute constant for (9.9). -/
def dyadicConstant : ℝ := 2 * ∑' k : ℕ, dyadicMajorant k + 1

theorem dyadicConstant_pos : 0 < dyadicConstant := by
  unfold dyadicConstant
  have h : 0 ≤ ∑' k : ℕ, dyadicMajorant k := tsum_nonneg dyadicMajorant_nonneg
  linarith

private def dyadicIndex (y : ℝ) (n : ℕ) : ℕ :=
  if h : 0 < y ∧ y ≤ (n : ℝ) then
    Classical.choose (exists_nat_pow_near ((one_le_div h.1).mpr h.2)
      (by norm_num : (1 : ℝ) < 2))
  else 0

private theorem dyadicIndex_bounds {y : ℝ} {n : ℕ} (hy : 0 < y) (hn : y ≤ (n : ℝ)) :
    y * (2 : ℝ) ^ dyadicIndex y n ≤ (n : ℝ) ∧
      (n : ℝ) < y * (2 : ℝ) ^ (dyadicIndex y n + 1) := by
  have h : 0 < y ∧ y ≤ (n : ℝ) := ⟨hy, hn⟩
  have hh := Classical.choose_spec
    (exists_nat_pow_near ((one_le_div h.1).mpr h.2) (by norm_num : (1 : ℝ) < 2))
  dsimp only [dyadicIndex]
  rw [dif_pos h]
  constructor
  · simpa only [mul_comm] using (le_div_iff₀ hy).mp hh.1
  · simpa only [mul_comm] using (div_lt_iff₀ hy).mp hh.2

theorem dyadic_shell_scale {y : ℝ} (hy : 0 < y) (k : ℕ) :
    (y * (2 : ℝ) ^ (k + 1)) ^ ((1 : ℝ) / 10) / (y * (2 : ℝ) ^ k) ≤
      2 * y ^ (-(9 : ℝ) / 10) * ((2 : ℝ) ^ (-(9 : ℝ) / 10)) ^ k := by
  have hp : ((2 : ℝ) ^ (k + 1)) ^ ((1 : ℝ) / 10) =
      ((2 : ℝ) ^ ((1 : ℝ) / 10)) ^ (k + 1) := by
    rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_mul_natCast (by norm_num)]
    congr 1
    ring
  have hb : (2 : ℝ) ^ ((1 : ℝ) / 10) / 2 = (2 : ℝ) ^ (-(9 : ℝ) / 10) := by
    simpa only [Real.rpow_one, show (1 : ℝ) / 10 - 1 = -(9 : ℝ) / 10 by norm_num]
      using (Real.rpow_sub (by norm_num : (0 : ℝ) < 2) ((1 : ℝ) / 10) 1).symm
  have hyb : y ^ ((1 : ℝ) / 10) / y = y ^ (-(9 : ℝ) / 10) := by
    simpa only [Real.rpow_one, show (1 : ℝ) / 10 - 1 = -(9 : ℝ) / 10 by norm_num]
      using (Real.rpow_sub hy ((1 : ℝ) / 10) 1).symm
  have htwo : (2 : ℝ) ^ ((1 : ℝ) / 10) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 : ℝ) / 10 ≤ 1)
  calc
    (y * (2 : ℝ) ^ (k + 1)) ^ ((1 : ℝ) / 10) / (y * (2 : ℝ) ^ k) =
        (y ^ ((1 : ℝ) / 10) / y) * (2 : ℝ) ^ ((1 : ℝ) / 10) *
          ((2 : ℝ) ^ ((1 : ℝ) / 10) / 2) ^ k := by
      rw [Real.mul_rpow hy.le (by positivity), hp, pow_succ, div_pow]
      field_simp
    _ = y ^ (-(9 : ℝ) / 10) * (2 : ℝ) ^ ((1 : ℝ) / 10) *
        ((2 : ℝ) ^ (-(9 : ℝ) / 10)) ^ k := by rw [hb, hyb]
    _ ≤ y ^ (-(9 : ℝ) / 10) * 2 * ((2 : ℝ) ^ (-(9 : ℝ) / 10)) ^ k := by
      gcongr
    _ = 2 * y ^ (-(9 : ℝ) / 10) * ((2 : ℝ) ^ (-(9 : ℝ) / 10)) ^ k := by ring

theorem dyadic_logweight_le {y γ w : ℝ} {k : ℕ}
    (hy : 1 ≤ y) (hγ : 1 ≤ γ)
    (hlo : y * (2 : ℝ) ^ k ≤ w) (hhi : w < y * (2 : ℝ) ^ (k + 1)) :
    (Real.logb 2 (4 * γ * w)) ^ 2 / w ≤
      ((k : ℝ) + 2) ^ 2 * (Real.logb 2 (4 * γ * y)) ^ 2 /
        (y * (2 : ℝ) ^ k) := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hpow : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hyw : y ≤ w := (by nlinarith : y ≤ y * (2 : ℝ) ^ k).trans hlo
  have hw1 : 1 ≤ w := hy.trans hyw
  have hw0 : 0 < w := zero_lt_one.trans_le hw1
  have hγy : 1 ≤ γ * y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hγ) (sub_nonneg.mpr hy)]
  have hγw : 1 ≤ γ * w := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hγ) (sub_nonneg.mpr hw1)]
  have hlogy : 1 ≤ Real.logb 2 (4 * γ * y) := by
    calc
      1 = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (4 * γ * y) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by nlinarith)
  have hlogw : 0 ≤ Real.logb 2 (4 * γ * w) :=
    Real.logb_nonneg (by norm_num) (by nlinarith)
  have hlog : Real.logb 2 (4 * γ * w) ≤
      ((k : ℝ) + 2) * Real.logb 2 (4 * γ * y) := by
    calc
      Real.logb 2 (4 * γ * w) ≤
          Real.logb 2 ((4 * γ * y) * (2 : ℝ) ^ (k + 1)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith)
      _ = Real.logb 2 (4 * γ * y) + (k : ℝ) + 1 := by
        rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        push_cast
        ring
      _ ≤ ((k : ℝ) + 2) * Real.logb 2 (4 * γ * y) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hlogy)]
  have hsq : (Real.logb 2 (4 * γ * w)) ^ 2 ≤
      ((k : ℝ) + 2) ^ 2 * (Real.logb 2 (4 * γ * y)) ^ 2 := by
    calc
      (Real.logb 2 (4 * γ * w)) ^ 2 ≤
          (((k : ℝ) + 2) * Real.logb 2 (4 * γ * y)) ^ 2 := by gcongr
      _ = ((k : ℝ) + 2) ^ 2 * (Real.logb 2 (4 * γ * y)) ^ 2 := by ring
  exact (div_le_div_of_nonneg_right hsq hw0.le).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hlo)

/-- The dyadic estimate first for an arbitrary finite subset. All
proof steps are comparisons of finite counts and sums. -/
theorem dyadic_finite_sum_le (H : Set ℕ) (C_H : ℝ) (hC_H : 0 ≤ C_H)
    (hcount : ∀ V : ℝ, 1 ≤ V →
      (supportCount H V : ℝ) ≤ C_H * V ^ ((1 : ℝ) / 10))
    {y γ : ℝ} (hy : 1 ≤ y) (hγ : 1 ≤ γ) (A : Finset ℕ)
    (hA : ∀ n ∈ A, n ∈ H ∧ y ≤ (n : ℝ)) :
    (∑ n ∈ A, (Real.logb 2 (4 * γ * (n : ℝ))) ^ 2 / (n : ℝ)) ≤
      dyadicConstant * C_H * y ^ (-(9 : ℝ) / 10) *
        (Real.logb 2 (4 * γ * y)) ^ 2 := by
  let f : ℕ → ℝ := fun n => (Real.logb 2 (4 * γ * (n : ℝ))) ^ 2 / (n : ℝ)
  let ℓ : ℝ := Real.logb 2 (4 * γ * y)
  let J := A.image (dyadicIndex y)
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hf (n : ℕ) : 0 ≤ f n := by dsimp [f]; positivity
  have hcover : (∑ n ∈ A, f n) ≤
      ∑ k ∈ J, ∑ n ∈ A.filter (fun n => dyadicIndex y n = k), f n := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro n hn
    have hnJ : dyadicIndex y n ∈ J := Finset.mem_image.mpr ⟨n, hn, rfl⟩
    have hh := Finset.single_le_sum
      (f := fun k => if dyadicIndex y n = k then f n else 0)
      (fun k _ => by split_ifs <;> first | exact hf n | exact le_rfl) hnJ
    simpa only [ite_true, eq_self] using hh
  have hinner (k : ℕ) :
      (∑ n ∈ A.filter (fun n => dyadicIndex y n = k), f n) ≤
        (2 * C_H * y ^ (-(9 : ℝ) / 10) * ℓ ^ 2) * dyadicMajorant k := by
    let F := A.filter (fun n => dyadicIndex y n = k)
    let U : ℝ := y * (2 : ℝ) ^ (k + 1)
    let D : ℝ := y * (2 : ℝ) ^ k
    let R : ℝ := ((k : ℝ) + 2) ^ 2 * ℓ ^ 2 / D
    have hD : 0 < D := by dsimp [D]; positivity
    have hU : 1 ≤ U := by
      have hp : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
      dsimp [U]
      nlinarith
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hF (n : ℕ) (hn : n ∈ F) : n ∈ H ∧ D ≤ (n : ℝ) ∧ (n : ℝ) < U := by
      obtain ⟨hnA, hnk⟩ := Finset.mem_filter.mp hn
      have hb := dyadicIndex_bounds hy0 (hA n hnA).2
      rw [hnk] at hb
      exact ⟨(hA n hnA).1, hb⟩
    have hsub : F ⊆ (Icc 1 ⌊U⌋₊).filter (· ∈ H) := by
      intro n hn
      have hnA := (Finset.mem_filter.mp hn).1
      have hn1 : 1 ≤ n := by exact_mod_cast hy.trans (hA n hnA).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hn1, Nat.le_floor (hF n hn).2.2.le⟩, (hF n hn).1⟩
    have hcard : (F.card : ℝ) ≤ C_H * U ^ ((1 : ℝ) / 10) := by
      have hh : F.card ≤ supportCount H U := Finset.card_le_card hsub
      exact (Nat.cast_le.mpr hh).trans (hcount U hU)
    have hpoint : ∀ n ∈ F, f n ≤ R := by
      intro n hn
      exact dyadic_logweight_le hy hγ (hF n hn).2.1 (hF n hn).2.2
    have hscale := dyadic_shell_scale hy0 k
    have hpref : 0 ≤ C_H * ((k : ℝ) + 2) ^ 2 * ℓ ^ 2 := by positivity
    calc
      (∑ n ∈ F, f n) ≤ ∑ _n ∈ F, R := Finset.sum_le_sum hpoint
      _ = (F.card : ℝ) * R := by simp
      _ ≤ (C_H * U ^ ((1 : ℝ) / 10)) * R := mul_le_mul_of_nonneg_right hcard hR
      _ = (C_H * ((k : ℝ) + 2) ^ 2 * ℓ ^ 2) *
          (U ^ ((1 : ℝ) / 10) / D) := by dsimp [R]; ring
      _ ≤ (C_H * ((k : ℝ) + 2) ^ 2 * ℓ ^ 2) *
          (2 * y ^ (-(9 : ℝ) / 10) * ((2 : ℝ) ^ (-(9 : ℝ) / 10)) ^ k) :=
        mul_le_mul_of_nonneg_left hscale hpref
      _ = (2 * C_H * y ^ (-(9 : ℝ) / 10) * ℓ ^ 2) * dyadicMajorant k := by
        dsimp [dyadicMajorant]
        ring
  have hfactor : 0 ≤ 2 * C_H * y ^ (-(9 : ℝ) / 10) * ℓ ^ 2 := by positivity
  have htail := Summable.sum_le_tsum J (fun k _ => dyadicMajorant_nonneg k)
    summable_dyadicMajorant
  calc
    (∑ n ∈ A, f n) ≤ ∑ k ∈ J, ∑ n ∈ A.filter (fun n => dyadicIndex y n = k), f n := hcover
    _ ≤ ∑ k ∈ J, (2 * C_H * y ^ (-(9 : ℝ) / 10) * ℓ ^ 2) * dyadicMajorant k :=
      Finset.sum_le_sum (fun k _ => hinner k)
    _ = (2 * C_H * y ^ (-(9 : ℝ) / 10) * ℓ ^ 2) * ∑ k ∈ J, dyadicMajorant k := by
      rw [Finset.mul_sum]
    _ ≤ (2 * C_H * y ^ (-(9 : ℝ) / 10) * ℓ ^ 2) * ∑' k : ℕ, dyadicMajorant k :=
      mul_le_mul_of_nonneg_left htail hfactor
    _ ≤ dyadicConstant * C_H * y ^ (-(9 : ℝ) / 10) * ℓ ^ 2 := by
      dsimp [dyadicConstant]
      have hpref : 0 ≤ C_H * y ^ (-(9 : ℝ) / 10) * ℓ ^ 2 := by positivity
      nlinarith

/-- Equation (9.9), including absolute summability of the nonnegative
left-hand term and an absolute positive constant. -/
theorem thin_dyadic_bound (H : Set ℕ) (C_H : ℝ) (hC_H : 0 ≤ C_H)
    (hcount : ∀ V : ℝ, 1 ≤ V →
      (supportCount H V : ℝ) ≤ C_H * V ^ ((1 : ℝ) / 10))
    {y γ : ℝ} (hy : 1 ≤ y) (hγ : 1 ≤ γ) :
    Summable (fun n : ℕ => if n ∈ H ∧ y ≤ (n : ℝ) then
      (Real.logb 2 (4 * γ * (n : ℝ))) ^ 2 / (n : ℝ) else 0) ∧
    (∑' n : ℕ, if n ∈ H ∧ y ≤ (n : ℝ) then
      (Real.logb 2 (4 * γ * (n : ℝ))) ^ 2 / (n : ℝ) else 0) ≤
      dyadicConstant * C_H * y ^ (-(9 : ℝ) / 10) *
        (Real.logb 2 (4 * γ * y)) ^ 2 := by
  let f : ℕ → ℝ := fun n => if n ∈ H ∧ y ≤ (n : ℝ) then
    (Real.logb 2 (4 * γ * (n : ℝ))) ^ 2 / (n : ℝ) else 0
  have hf : 0 ≤ f := by
    intro n
    dsimp [f]
    split_ifs <;> positivity
  have hfinite (A : Finset ℕ) : (∑ n ∈ A, f n) ≤
      dyadicConstant * C_H * y ^ (-(9 : ℝ) / 10) *
        (Real.logb 2 (4 * γ * y)) ^ 2 := by
    have hh := dyadic_finite_sum_le H C_H hC_H hcount hy hγ
      (A.filter (fun n => n ∈ H ∧ y ≤ (n : ℝ)))
      (fun n hn => (Finset.mem_filter.mp hn).2)
    simpa only [Finset.sum_filter, f] using hh
  exact ⟨summable_of_sum_le hf hfinite, Real.tsum_le_of_sum_le hf hfinite⟩

end LambertDigits.Thin
