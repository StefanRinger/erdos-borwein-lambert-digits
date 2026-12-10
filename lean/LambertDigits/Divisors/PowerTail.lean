import LambertDigits.Thin.RankinDefinitions
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # A power tail from a sparse counting bound

The finite dyadic argument is the polynomial-weight counterpart of
`LambertDigits.Thin.dyadic_finite_sum_le`. It supplies the one-half decay in
`eq:pisot-unit-tail`.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Divisors

/-- The geometric ratio for the sparse weighted tail. -/
def powerTailRatio : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 2)

theorem powerTailRatio_nonneg : 0 ≤ powerTailRatio := by
  unfold powerTailRatio
  positivity

theorem powerTailRatio_lt_one : powerTailRatio < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

theorem summable_powerTailRatio : Summable (fun k : ℕ => powerTailRatio ^ k) :=
  summable_geometric_of_lt_one powerTailRatio_nonneg powerTailRatio_lt_one

/-- A fixed positive constant for the dyadic power-tail estimate. -/
def powerTailConstant : ℝ := 2 * ∑' k : ℕ, powerTailRatio ^ k + 1

theorem powerTailConstant_pos : 0 < powerTailConstant := by
  have hh : 0 ≤ ∑' k : ℕ, powerTailRatio ^ k :=
    tsum_nonneg (fun _ => pow_nonneg powerTailRatio_nonneg _)
  unfold powerTailConstant
  linarith

private def powerDyadicIndex (y : ℝ) (n : ℕ) : ℕ :=
  if h : 0 < y ∧ y ≤ (n : ℝ) then
    Classical.choose (exists_nat_pow_near ((one_le_div h.1).mpr h.2)
      (by norm_num : (1 : ℝ) < 2))
  else 0

private theorem powerDyadicIndex_bounds {y : ℝ} {n : ℕ}
    (hy : 0 < y) (hn : y ≤ (n : ℝ)) :
    y * (2 : ℝ) ^ powerDyadicIndex y n ≤ (n : ℝ) ∧
      (n : ℝ) < y * (2 : ℝ) ^ (powerDyadicIndex y n + 1) := by
  have hh := Classical.choose_spec
    (exists_nat_pow_near ((one_le_div hy).mpr hn) (by norm_num : (1 : ℝ) < 2))
  dsimp only [powerDyadicIndex]
  rw [dite_eq_left ⟨hy, hn⟩]
  constructor
  · simpa only [mul_comm] using (le_div_iff₀ hy).mp hh.1
  · simpa only [mul_comm] using (div_lt_iff₀ hy).mp hh.2

/-- The count exponent one tenth and summand exponent minus three fifths
combine to the printed exponent minus one half. -/
theorem power_dyadic_shell_scale {y : ℝ} (hy : 0 < y) (k : ℕ) :
    (y * (2 : ℝ) ^ (k + 1)) ^ ((1 : ℝ) / 10) *
        (y * (2 : ℝ) ^ k) ^ (-(3 : ℝ) / 5) ≤
      2 * y ^ (-(1 : ℝ) / 2) * powerTailRatio ^ k := by
  have hD : 0 < y * (2 : ℝ) ^ k := by positivity
  have hU : y * (2 : ℝ) ^ (k + 1) = (y * (2 : ℝ) ^ k) * 2 := by
    rw [pow_succ]
    ring
  have he : (1 : ℝ) / 10 + -(3 : ℝ) / 5 = -(1 : ℝ) / 2 := by norm_num
  have hp : ((2 : ℝ) ^ k) ^ (-(1 : ℝ) / 2) = powerTailRatio ^ k := by
    dsimp [powerTailRatio]
    rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_mul_natCast (by norm_num)]
    congr 1
    ring
  have htwo : (2 : ℝ) ^ ((1 : ℝ) / 10) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 : ℝ) / 10 ≤ 1)
  calc
    _ = (2 : ℝ) ^ ((1 : ℝ) / 10) *
        ((y * (2 : ℝ) ^ k) ^ ((1 : ℝ) / 10) *
          (y * (2 : ℝ) ^ k) ^ (-(3 : ℝ) / 5)) := by
      rw [hU, Real.mul_rpow hD.le (by norm_num)]
      ring
    _ = (2 : ℝ) ^ ((1 : ℝ) / 10) *
        (y * (2 : ℝ) ^ k) ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_add hD, he]
    _ = (2 : ℝ) ^ ((1 : ℝ) / 10) *
        y ^ (-(1 : ℝ) / 2) * powerTailRatio ^ k := by
      rw [Real.mul_rpow hy.le (by positivity), hp]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hy.le _))
      (pow_nonneg powerTailRatio_nonneg k)

/-- `eq:pisot-unit-tail`: a finite power sum on a support of counting
exponent one tenth has a uniform one-half tail. -/
theorem sparse_power_finite_tail (S : Set ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hcount : ∀ V : ℝ, 1 ≤ V →
      (LambertDigits.Thin.supportCount S V : ℝ) ≤ C * V ^ ((1 : ℝ) / 10))
    {y : ℝ} (hy : 1 ≤ y) (A : Finset ℕ)
    (hA : ∀ n ∈ A, n ∈ S ∧ y ≤ (n : ℝ)) :
    (∑ n ∈ A, (n : ℝ) ^ (-(3 : ℝ) / 5)) ≤
      powerTailConstant * C * y ^ (-(1 : ℝ) / 2) := by
  let f : ℕ → ℝ := fun n => (n : ℝ) ^ (-(3 : ℝ) / 5)
  let J := A.image (powerDyadicIndex y)
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hf (n : ℕ) : 0 ≤ f n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hcover : (∑ n ∈ A, f n) ≤
      ∑ k ∈ J, ∑ n ∈ A.filter (fun n => powerDyadicIndex y n = k), f n := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro n hn
    have hnJ : powerDyadicIndex y n ∈ J := Finset.mem_image.mpr ⟨n, hn, rfl⟩
    have hh := Finset.single_le_sum
      (f := fun k => if powerDyadicIndex y n = k then f n else 0)
      (fun k _ => by split_ifs <;> first | exact hf n | exact le_rfl) hnJ
    simpa only [ite_true, eq_self] using hh
  have hinner (k : ℕ) :
      (∑ n ∈ A.filter (fun n => powerDyadicIndex y n = k), f n) ≤
        (2 * C * y ^ (-(1 : ℝ) / 2)) * powerTailRatio ^ k := by
    let F := A.filter (fun n => powerDyadicIndex y n = k)
    let U : ℝ := y * (2 : ℝ) ^ (k + 1)
    let D : ℝ := y * (2 : ℝ) ^ k
    have hD : 0 < D := by dsimp [D]; positivity
    have hU : 1 ≤ U := by
      have hp : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
      dsimp [U]
      nlinarith
    have hF (n : ℕ) (hn : n ∈ F) : n ∈ S ∧ D ≤ (n : ℝ) ∧ (n : ℝ) < U := by
      obtain ⟨hnA, hnk⟩ := Finset.mem_filter.mp hn
      have hb := powerDyadicIndex_bounds hy0 (hA n hnA).2
      rw [hnk] at hb
      exact ⟨(hA n hnA).1, hb⟩
    have hsub : F ⊆ (Icc 1 ⌊U⌋₊).filter (· ∈ S) := by
      intro n hn
      have hnA := (Finset.mem_filter.mp hn).1
      have hn1 : 1 ≤ n := by exact_mod_cast hy.trans (hA n hnA).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hn1, Nat.le_floor (hF n hn).2.2.le⟩, (hF n hn).1⟩
    have hcard : (F.card : ℝ) ≤ C * U ^ ((1 : ℝ) / 10) := by
      have hh : F.card ≤ LambertDigits.Thin.supportCount S U := Finset.card_le_card hsub
      exact (Nat.cast_le.mpr hh).trans (hcount U hU)
    have hpoint : ∀ n ∈ F, f n ≤ D ^ (-(3 : ℝ) / 5) := by
      intro n hn
      exact Real.rpow_le_rpow_of_nonpos hD (hF n hn).2.1 (by norm_num)
    have hscale := power_dyadic_shell_scale hy0 k
    calc
      (∑ n ∈ F, f n) ≤ ∑ _n ∈ F, D ^ (-(3 : ℝ) / 5) := Finset.sum_le_sum hpoint
      _ = (F.card : ℝ) * D ^ (-(3 : ℝ) / 5) := by simp
      _ ≤ (C * U ^ ((1 : ℝ) / 10)) * D ^ (-(3 : ℝ) / 5) :=
        mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hD.le _)
      _ = C * (U ^ ((1 : ℝ) / 10) * D ^ (-(3 : ℝ) / 5)) := by ring
      _ ≤ C * (2 * y ^ (-(1 : ℝ) / 2) * powerTailRatio ^ k) :=
        mul_le_mul_of_nonneg_left hscale hC
      _ = _ := by ring
  have hfactor : 0 ≤ 2 * C * y ^ (-(1 : ℝ) / 2) := by positivity
  have htail := Summable.sum_le_tsum J
    (fun k _ => pow_nonneg powerTailRatio_nonneg k) summable_powerTailRatio
  calc
    (∑ n ∈ A, f n) ≤ ∑ k ∈ J, ∑ n ∈ A.filter (fun n => powerDyadicIndex y n = k), f n := hcover
    _ ≤ ∑ k ∈ J, (2 * C * y ^ (-(1 : ℝ) / 2)) * powerTailRatio ^ k :=
      Finset.sum_le_sum (fun k _ => hinner k)
    _ = (2 * C * y ^ (-(1 : ℝ) / 2)) * ∑ k ∈ J, powerTailRatio ^ k := by
      rw [Finset.mul_sum]
    _ ≤ (2 * C * y ^ (-(1 : ℝ) / 2)) * ∑' k : ℕ, powerTailRatio ^ k :=
      mul_le_mul_of_nonneg_left htail hfactor
    _ ≤ powerTailConstant * C * y ^ (-(1 : ℝ) / 2) := by
      dsimp [powerTailConstant]
      have hpref : 0 ≤ C * y ^ (-(1 : ℝ) / 2) := by positivity
      nlinarith

/-- `eq:pisot-unit-tail`: the power tail is summable, with its finite
bound retained for the infinite sum. -/
theorem sparse_power_tail (S : Set ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hcount : ∀ V : ℝ, 1 ≤ V →
      (LambertDigits.Thin.supportCount S V : ℝ) ≤ C * V ^ ((1 : ℝ) / 10))
    {y : ℝ} (hy : 1 ≤ y) :
    Summable (fun n : ℕ => if n ∈ S ∧ y ≤ (n : ℝ) then
      (n : ℝ) ^ (-(3 : ℝ) / 5) else 0) ∧
    (∑' n : ℕ, if n ∈ S ∧ y ≤ (n : ℝ) then
      (n : ℝ) ^ (-(3 : ℝ) / 5) else 0) ≤
      powerTailConstant * C * y ^ (-(1 : ℝ) / 2) := by
  let f : ℕ → ℝ := fun n => if n ∈ S ∧ y ≤ (n : ℝ) then
    (n : ℝ) ^ (-(3 : ℝ) / 5) else 0
  have hf : 0 ≤ f := by
    intro n
    dsimp [f]
    split_ifs <;> positivity
  have hfinite (A : Finset ℕ) : (∑ n ∈ A, f n) ≤
      powerTailConstant * C * y ^ (-(1 : ℝ) / 2) := by
    have hh := sparse_power_finite_tail S C hC hcount hy
      (A.filter (fun n => n ∈ S ∧ y ≤ (n : ℝ)))
      (fun n hn => (Finset.mem_filter.mp hn).2)
    simpa only [Finset.sum_filter, f] using hh
  exact ⟨summable_of_sum_le hf hfinite, Real.tsum_le_of_sum_le hf hfinite⟩

#print axioms power_dyadic_shell_scale
#print axioms sparse_power_finite_tail
#print axioms sparse_power_tail

end LambertDigits.Divisors
