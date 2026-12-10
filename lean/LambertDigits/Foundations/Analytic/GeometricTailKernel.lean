

import LambertDigits.Normality.Divergence.GeometricTail
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Basic
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section
open Finset Filter LambertDigits.Digits.Foundation.Resonant LambertDigits.Normality.Divergence
open scoped Classical BigOperators Topology

namespace LambertDigits.Foundations.Analytic

/-- Paper: transfer:geometric-tails (Lemma A.8), fractional subadditivity
for a genuine nonnegative infinite real tail. -/
theorem nonnegativeTailFractionalMoment {f : ℕ → ℝ} {η : ℝ}
    (hf0 : ∀ j, 0 ≤ f j) (hη : 0 < η) (hη1 : η ≤ 1)
    (hfp : Summable (fun j => (f j) ^ η)) (L : ℕ) :
    (natTail f L) ^ η ≤ natTail (fun j => (f j) ^ η) L := by
  have hf : Summable f := summable_of_summable_fractional f hf0 hη hη1 hfp
  have hfrac : Summable (fun j => (if L ≤ j then f j else 0) ^ η) := by
    simpa only [apply_ite (fun x : ℝ => x ^ η), Real.zero_rpow hη.ne'] using
      summable_natTail_terms hfp L
  have hh := tsum_rpow_le_of_summable (fun j => if L ≤ j then f j else 0)
    (fun j => by split_ifs; exact hf0 j; exact le_rfl) hη hη1
    (summable_natTail_terms hf L) hfrac
  simpa only [natTail, apply_ite (fun x : ℝ => x ^ η), Real.zero_rpow hη.ne'] using hh

/-- Paper: transfer:geometric-tails (Lemma A.8). The law is arbitrary;
the power is taken before the expectation and there is no independence
assumption on the shifted coefficient values. -/
theorem weightedTailFractionalMoment {Ω : Type*} (S : LambertDigits.Averages.Sample Ω)
    (f : Ω → ℕ → ℝ) {η : ℝ} (hf0 : ∀ ω ∈ S.s, ∀ j, 0 ≤ f ω j)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hfp : ∀ ω ∈ S.s, Summable (fun j => (f ω j) ^ η)) (L : ℕ) :
    ∑ ω ∈ S.s, S.w ω * (natTail (f ω) L) ^ η ≤
      natTail (fun j => ∑ ω ∈ S.s, S.w ω * (f ω j) ^ η) L := by
  calc
    _ ≤ ∑ ω ∈ S.s, S.w ω * natTail (fun j => (f ω j) ^ η) L :=
      sum_le_sum (fun ω hω => mul_le_mul_of_nonneg_left
        (nonnegativeTailFractionalMoment (hf0 ω hω) hη hη1 (hfp ω hω) L)
        (S.w_nonneg ω hω))
    _ = ∑ ω ∈ S.s, ∑' j : ℕ, S.w ω * (if L ≤ j then (f ω j) ^ η else 0) := by
      apply sum_congr rfl
      intro ω _
      exact (tsum_mul_left).symm
    _ = ∑' j : ℕ, ∑ ω ∈ S.s, S.w ω * (if L ≤ j then (f ω j) ^ η else 0) := by
      apply (Summable.tsum_finsetSum _).symm
      intro ω hω
      exact (summable_natTail_terms (hfp ω hω) L).mul_left (S.w ω)
    _ = _ := by
      apply tsum_congr
      intro j
      by_cases hj : L ≤ j <;> simp [hj]

/-- Paper: transfer:geometric-tails (Lemma A.8), a fixed summable
polynomial-geometric majorant. -/
theorem shiftedPolynomialGeometricSummable (e : ℕ) {q : ℝ}
    (hq0 : 0 < q) (hq : ‖q‖ < 1) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) ^ e * q ^ j) := by
  have hbase : Summable (fun j : ℕ => (j : ℝ) ^ e * q ^ j) :=
    summable_pow_mul_geometric_of_norm_lt_one e hq
  have hshift : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ e * q ^ (j + 1)) :=
    (summable_nat_add_iff 1).mpr hbase
  have hs := hshift.mul_right q⁻¹
  apply hs.congr
  intro j
  push_cast
  rw [pow_succ]
  field_simp

/-- Paper: transfer:geometric-tails (Lemma A.8), absorption of a
sublinear expanding shift into a fixed slower geometric tail. -/
theorem amplifiedPolynomialTail (e : ℕ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) {k K : ℕ} (hK : 2 * k ≤ K) :
    (q⁻¹) ^ k * natTail (fun j : ℕ => ((j : ℝ) + 1) ^ e * q ^ j) K ≤
      natTail (fun j : ℕ => ((j : ℝ) + 1) ^ e * (Real.sqrt q) ^ j) K := by
  have hqnorm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq0] using hq1
  have hs0 : 0 < Real.sqrt q := Real.sqrt_pos.2 hq0
  have hsnorm : ‖Real.sqrt q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hs0.le]
    simpa using Real.sqrt_lt_sqrt hq0.le hq1
  rw [← natTail_mul_left]
  apply (summable_natTail_terms
    ((shiftedPolynomialGeometricSummable e hq0 hqnorm).mul_left _) K).tsum_le_tsum _
    (summable_natTail_terms (shiftedPolynomialGeometricSummable e hs0 hsnorm) K)
  intro j
  by_cases hj : K ≤ j
  · simp only [if_pos hj]
    calc
      _ = ((j : ℝ) + 1) ^ e * ((q⁻¹) ^ k * q ^ j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (inverse_power_geometric_le_sqrt hq0 hq1.le (hK.trans hj)) (by positivity)
  · simp [if_neg hj]

/-- Paper: transfer:geometric-tails (Lemma A.8). This version retains
a free real expanding shift. The eventual condition on its ceiling
follows from r=o(N), and does not assert that r is an integer. -/
theorem amplifiedRealPolynomialTail (e : ℕ) {q r : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) {K : ℕ} (hK : 2 * ⌈r⌉₊ ≤ K) :
    (q⁻¹) ^ r * natTail (fun j : ℕ => ((j : ℝ) + 1) ^ e * q ^ j) K ≤
      natTail (fun j : ℕ => ((j : ℝ) + 1) ^ e * (Real.sqrt q) ^ j) K := by
  have hqi : 1 ≤ q⁻¹ := (one_le_inv₀ hq0).mpr hq1.le
  have hp : (q⁻¹) ^ r ≤ (q⁻¹) ^ ⌈r⌉₊ := by
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le hqi (Nat.le_ceil r)
  exact (mul_le_mul_of_nonneg_right hp
    (natTail_nonneg (fun j => by positivity) K)).trans
      (amplifiedPolynomialTail e hq0 hq1 hK)

/-- Paper: transfer:geometric-tails (Lemma A.8), the exact weighted
near/far step for an arbitrary real nonnegative family. The far bound
is pointwise and hence supplies convergence before exchanging the
finite source average and the infinite tail. -/
theorem weightedNearFarTail {Ω : Type*} (S : LambertDigits.Averages.Sample Ω)
    (f : Ω → ℕ → ℝ) {η q A D : ℝ} (e : ℕ) (N L : ℕ)
    (hη : 0 < η) (hη1 : η ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hf0 : ∀ ω ∈ S.s, ∀ j, 0 ≤ f ω j)
    (hnear : ∀ j : ℕ, j < N →
      (∑ ω ∈ S.s, S.w ω * (f ω j) ^ η) ≤ A * q ^ j)
    (hfar : ∀ ω ∈ S.s, ∀ j : ℕ, N ≤ j →
      (f ω j) ^ η ≤ D * ((j : ℝ) + 1) ^ e * q ^ j) :
    (∑ ω ∈ S.s, S.w ω * (natTail (f ω) L) ^ η) ≤
      A * (q ^ L / (1 - q)) +
        D * natTail (fun j : ℕ => ((j : ℝ) + 1) ^ e * q ^ j) N := by
  have hqnorm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq0] using hq1
  have hmajor := (shiftedPolynomialGeometricSummable e hq0 hqnorm).mul_left D
  have hfp (ω : Ω) (hω : ω ∈ S.s) : Summable (fun j => (f ω j) ^ η) := by
    apply hmajor.of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop N] with j hj
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hf0 ω hω j) η)]
    simpa only [mul_assoc] using hfar ω hω j hj
  let G : ℕ → ℝ := fun j => ∑ ω ∈ S.s, S.w ω * (f ω j) ^ η
  have hG : Summable G := by
    apply summable_sum
    intro ω hω
    exact (hfp ω hω).mul_left (S.w ω)
  have hGfar : ∀ j : ℕ, N ≤ j → G j ≤ D * (((j : ℝ) + 1) ^ e * q ^ j) := by
    intro j hj
    calc
      G j ≤ ∑ ω ∈ S.s, S.w ω * (D * (((j : ℝ) + 1) ^ e * q ^ j)) := by
        apply sum_le_sum
        intro ω hω
        apply mul_le_mul_of_nonneg_left _ (S.w_nonneg ω hω)
        simpa only [mul_assoc] using hfar ω hω j hj
      _ = _ := by rw [← sum_mul, S.sum_w, one_mul]
  have hsplit := natTail_near_far_le hG hmajor hqnorm hq0.le hA
    (fun j => by positivity) hnear hGfar (L := L)
  rw [natTail_mul_left] at hsplit
  exact (weightedTailFractionalMoment S f hf0 hη hη1 hfp L).trans hsplit

/-- Paper: transfer:geometric-tails (Lemma A.8), ordinary polynomial
growth of a real sequence implies the required fractional growth for
every 0<η≤1, with no integrality assumption. -/
theorem realPolynomialFractionalBound (u : ℕ → ℝ) {C η : ℝ} (e : ℕ)
    (hC : 0 ≤ C) (hη : 0 < η) (hη1 : η ≤ 1)
    (hbound : ∀ n : ℕ, 0 < n → |u n| ≤ C * ((n : ℝ) + 1) ^ e)
    (n : ℕ) (hn : 0 < n) :
    |u n| ^ η ≤ (C + 1) * ((n : ℝ) + 1) ^ e := by
  have hp : 1 ≤ ((n : ℝ) + 1) ^ e := one_le_pow₀ (by have hn0 := Nat.cast_nonneg (α := ℝ) n; linarith)
  by_cases hu : |u n| ≤ 1
  · calc
      _ ≤ 1 := Real.rpow_le_one (abs_nonneg _) hu hη.le
      _ ≤ (C + 1) * ((n : ℝ) + 1) ^ e := by nlinarith
  · exact (Real.rpow_le_self_of_one_le (le_of_not_ge hu) hη1).trans
      ((hbound n hn).trans (by nlinarith))

/-- Paper: transfer:geometric-tails (Lemma A.8), the full C₀N position
range. Here C₀ is any fixed nonnegative real number, extending
the m≤N range. -/
theorem polynomialFarPositionBound (u : ℕ → ℝ) {C C₀ η : ℝ} (e : ℕ)
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hη : 0 < η) (hη1 : η ≤ 1)
    (hbound : ∀ n : ℕ, 0 < n → |u n| ≤ C * ((n : ℝ) + 1) ^ e)
    {N m j n : ℕ} (hm : (m : ℝ) ≤ C₀ * N) (hj : N ≤ j)
    (hn : 0 < n) (hnmj : n ≤ m + j) :
    |u n| ^ η ≤ ((C + 1) * (C₀ + 2) ^ e) * ((j : ℝ) + 1) ^ e := by
  have hNj : (N : ℝ) ≤ j := by exact_mod_cast hj
  have hnle : (n : ℝ) ≤ m + j := by exact_mod_cast hnmj
  have hpoly : (n : ℝ) + 1 ≤ (C₀ + 2) * ((j : ℝ) + 1) := by
    have hCj := mul_le_mul_of_nonneg_left hNj hC₀
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    nlinarith
  calc
    _ ≤ (C + 1) * ((n : ℝ) + 1) ^ e :=
      realPolynomialFractionalBound u e hC hη hη1 hbound n hn
    _ ≤ (C + 1) * ((C₀ + 2) * ((j : ℝ) + 1)) ^ e :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpoly e) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- Paper: transfer:geometric-tails (Lemma A.8), the near geometric
weight for a real cut, including its expanding factor. -/
theorem amplifiedRealNearGeometric {q r H : ℝ} {L : ℕ}
    (hq0 : 0 < q) (hq1 : q < 1) (hL : r + H ≤ (L : ℝ)) :
    (q⁻¹) ^ r * (q ^ L / (1 - q)) ≤ q ^ H / (1 - q) := by
  have hden : 0 < 1 - q := sub_pos.mpr hq1
  have hprod : (q⁻¹) ^ r * q ^ L = q ^ ((L : ℝ) - r) := by
    rw [Real.rpow_sub hq0, Real.rpow_natCast, Real.inv_rpow hq0.le]
    ring
  calc
    _ = q ^ ((L : ℝ) - r) / (1 - q) := by rw [← hprod]; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (by linarith)) hden.le

/-- Paper: transfer:geometric-tails (Lemma A.8), the combined weighted
expanding-kernel bound with free real cut parameters. -/
theorem amplifiedWeightedNearFarTail {Ω : Type*} (S : LambertDigits.Averages.Sample Ω)
    (f : Ω → ℕ → ℝ) {η q A D r H : ℝ} (e : ℕ) (N L : ℕ)
    (hη : 0 < η) (hη1 : η ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hf0 : ∀ ω ∈ S.s, ∀ j, 0 ≤ f ω j)
    (hnear : ∀ j : ℕ, j < N →
      (∑ ω ∈ S.s, S.w ω * (f ω j) ^ η) ≤ A * q ^ j)
    (hfar : ∀ ω ∈ S.s, ∀ j : ℕ, N ≤ j →
      (f ω j) ^ η ≤ D * ((j : ℝ) + 1) ^ e * q ^ j)
    (hL : r + H ≤ (L : ℝ)) (hN : 2 * ⌈r⌉₊ ≤ N) :
    (q⁻¹) ^ r * (∑ ω ∈ S.s, S.w ω * (natTail (f ω) L) ^ η) ≤
      A * (q ^ H / (1 - q)) +
        D * natTail (fun j : ℕ => ((j : ℝ) + 1) ^ e * (Real.sqrt q) ^ j) N := by
  have hsplit := weightedNearFarTail S f e N L hη hη1 hq0 hq1 hA hD hf0 hnear hfar
  calc
    _ ≤ (q⁻¹) ^ r * (A * (q ^ L / (1 - q)) +
        D * natTail (fun j : ℕ => ((j : ℝ) + 1) ^ e * q ^ j) N) :=
      mul_le_mul_of_nonneg_left hsplit (Real.rpow_nonneg (inv_nonneg.mpr hq0.le) _)
    _ = A * ((q⁻¹) ^ r * (q ^ L / (1 - q))) +
        D * ((q⁻¹) ^ r * natTail (fun j : ℕ => ((j : ℝ) + 1) ^ e * q ^ j) N) := by ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (amplifiedRealNearGeometric hq0 hq1 hL) hA)
      (mul_le_mul_of_nonneg_left (amplifiedRealPolynomialTail e hq0 hq1 hN) hD)

/-- Paper: transfer:geometric-tails (Lemma A.8), the only eventual
restriction used to absorb a real expanding shift. -/
theorem sublinearRealShiftCeiling (r : ℕ → ℝ)
    (hr0 : ∀ᶠ N in atTop, 0 ≤ r N)
    (hr : Tendsto (fun N => r N / (N : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop, 2 * ⌈r N⌉₊ ≤ N + 1 := by
  filter_upwards [hr.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4),
    eventually_ge_atTop 4, hr0] with N hratio hN hrN0
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hrN : r N < (N : ℝ) / 4 := by
    have hh := (div_lt_iff₀ hN0).mp hratio
    nlinarith
  have hceil := Nat.ceil_lt_add_one hrN0
  have hresult : (2 : ℝ) * (⌈r N⌉₊ : ℝ) ≤ (N : ℝ) + 1 := by nlinarith
  exact_mod_cast hresult

/-- Paper: transfer:geometric-tails (Lemma A.8), a fixed error tending
to zero independently of all source laws and cut parameters. -/
theorem polynomialTailErrorTendsto (e : ℕ) {q D : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun N : ℕ =>
      D * natTail (fun j : ℕ => ((j : ℝ) + 1) ^ e * q ^ j) (N + 1))
      atTop (𝓝 0) := by
  have hqnorm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq0] using hq1
  have ht := (natTail_tendsto_zero (shiftedPolynomialGeometricSummable e hq0 hqnorm)).comp
    (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def, mul_zero] using ht.const_mul D

end LambertDigits.Foundations.Analytic

#check @LambertDigits.Foundations.Analytic.nonnegativeTailFractionalMoment
#print axioms LambertDigits.Foundations.Analytic.nonnegativeTailFractionalMoment
#check @LambertDigits.Foundations.Analytic.weightedTailFractionalMoment
#print axioms LambertDigits.Foundations.Analytic.weightedTailFractionalMoment
#check @LambertDigits.Foundations.Analytic.shiftedPolynomialGeometricSummable
#print axioms LambertDigits.Foundations.Analytic.shiftedPolynomialGeometricSummable
#check @LambertDigits.Foundations.Analytic.amplifiedPolynomialTail
#print axioms LambertDigits.Foundations.Analytic.amplifiedPolynomialTail
#check @LambertDigits.Foundations.Analytic.amplifiedRealPolynomialTail
#print axioms LambertDigits.Foundations.Analytic.amplifiedRealPolynomialTail
#check @LambertDigits.Foundations.Analytic.weightedNearFarTail
#print axioms LambertDigits.Foundations.Analytic.weightedNearFarTail
#check @LambertDigits.Foundations.Analytic.realPolynomialFractionalBound
#print axioms LambertDigits.Foundations.Analytic.realPolynomialFractionalBound
#check @LambertDigits.Foundations.Analytic.polynomialFarPositionBound
#print axioms LambertDigits.Foundations.Analytic.polynomialFarPositionBound
#check @LambertDigits.Foundations.Analytic.amplifiedRealNearGeometric
#print axioms LambertDigits.Foundations.Analytic.amplifiedRealNearGeometric
#check @LambertDigits.Foundations.Analytic.amplifiedWeightedNearFarTail
#print axioms LambertDigits.Foundations.Analytic.amplifiedWeightedNearFarTail
#check @LambertDigits.Foundations.Analytic.sublinearRealShiftCeiling
#print axioms LambertDigits.Foundations.Analytic.sublinearRealShiftCeiling
#check @LambertDigits.Foundations.Analytic.polynomialTailErrorTendsto
#print axioms LambertDigits.Foundations.Analytic.polynomialTailErrorTendsto
