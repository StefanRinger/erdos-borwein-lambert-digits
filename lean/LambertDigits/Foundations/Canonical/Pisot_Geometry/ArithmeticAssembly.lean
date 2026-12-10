

import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Factorial.Basic
import LambertDigits.Foundations.Canonical.Facades.Foundations_Entropy.PreparationAssembly

section Arithmetic_000

/-! # From coefficient means to orbit distance

If an integer coefficient sequence has absolute prefix sum at most `C N`,
its base-series orbit is within mean circle distance `3C` of zero. Applying
this to the difference from a periodic approximant is the shifted Lambert
bridge in the relevant section. Every infinite sum is controlled by an explicit geometric
majorant, independently of the sample prefix.
-/

open Finset

namespace LambertDigits.Averages

/-- The geometric prefix kernel in base two has total mass three (the relevant section).
-/
theorem hasSum_half_prefix_kernel :
    HasSum (fun j : ℕ => ((j : ℝ) + 2) / (2 : ℝ) ^ (j + 1)) 3 := by
  have hgeom : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ j) 2 := by
    have h := hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    norm_num at h ⊢
    exact h
  have hlinear : HasSum (fun j : ℕ => (j : ℝ) * (1 / 2 : ℝ) ^ j) 2 := by
    have h := hasSum_coe_mul_geometric_of_norm_lt_one
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    norm_num at h ⊢
    exact h
  have hsum : HasSum (fun j : ℕ =>
      (1 / 2 : ℝ) * ((j : ℝ) * (1 / 2 : ℝ) ^ j) + (1 / 2 : ℝ) ^ j) 3 := by
    have h := (hlinear.mul_left (1 / 2 : ℝ)).add hgeom
    norm_num at h ⊢
    exact h
  apply hsum.congr_fun
  intro j
  simp only [div_pow, one_pow, pow_succ]
  ring

/-- The positive prefix kernel in every base at least two is termwise
dominated by the base-two kernel (the relevant section).
-/
theorem prefix_geometric_kernel_le_half {B : ℕ} (hB : 2 ≤ B) (j : ℕ) :
    ((j : ℝ) + 2) / (B : ℝ) ^ (j + 1) ≤
      ((j : ℝ) + 2) / (2 : ℝ) ^ (j + 1) := by
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact_mod_cast Nat.pow_le_pow_left hB (j + 1)

/-- The geometric prefix kernel is summable in every admissible base (the relevant section).
-/
theorem summable_prefix_geometric_kernel {B : ℕ} (hB : 2 ≤ B) :
    Summable (fun j : ℕ => ((j : ℝ) + 2) / (B : ℝ) ^ (j + 1)) :=
  hasSum_half_prefix_kernel.summable.of_nonneg_of_le (fun _ => by positivity)
    (prefix_geometric_kernel_le_half hB)

/-- The geometric prefix kernel has total mass at most three (the relevant section).
-/
theorem tsum_prefix_geometric_kernel_le {B : ℕ} (hB : 2 ≤ B) :
    (∑' j : ℕ, ((j : ℝ) + 2) / (B : ℝ) ^ (j + 1)) ≤ 3 := by
  calc _ ≤ ∑' j : ℕ, ((j : ℝ) + 2) / (2 : ℝ) ^ (j + 1) :=
      (summable_prefix_geometric_kernel hB).tsum_le_tsum
        (prefix_geometric_kernel_le_half hB) hasSum_half_prefix_kernel.summable
    _ = 3 := hasSum_half_prefix_kernel.tsum_eq

/-- Absolute convergence of the shifted coefficient tails, in the explicit
form used by the orbit-distance majorant (the relevant section).
-/
theorem summable_abs_arithmeticTail {B : ℕ} (hB : B ≠ 0) {g : ℕ → ℤ}
    (hg : Summable (fun n : ℕ => (g (n + 1) : ℝ) / (B : ℝ) ^ (n + 1))) (m : ℕ) :
    Summable (fun j : ℕ => |(g (m + j + 1) : ℝ)| / (B : ℝ) ^ (j + 1)) := by
  simpa only [Real.norm_eq_abs, abs_div, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) B)]
    using (summable_arithmeticTail_of_summable hB hg m).norm

/-- Integer prefixes leave only the absolute coefficient tail in circle
distance, for the actual difference of two real series (the relevant section).
-/
theorem circDist_le_abs_coefficient_tail {B : ℕ} (hB : B ≠ 0) {g : ℕ → ℤ}
    (hg : Summable (fun n : ℕ => (g (n + 1) : ℝ) / (B : ℝ) ^ (n + 1)))
    {α ρ : ℝ} (hseries : α - ρ = additiveSeries B g) (m : ℕ) :
    circDist ((B : ℝ) ^ m * α) ((B : ℝ) ^ m * ρ) ≤
      ∑' j : ℕ, |(g (m + j + 1) : ℝ)| / (B : ℝ) ^ (j + 1) := by
  have hid : (B : ℝ) ^ m * α - (B : ℝ) ^ m * ρ - arithmeticPrefix B g m =
      arithmeticTail B g m := by
    rw [← mul_sub, hseries, pow_mul_additiveSeries_eq_prefix_add_tail hB hg]
    ring
  calc _ ≤ |(B : ℝ) ^ m * α - (B : ℝ) ^ m * ρ - arithmeticPrefix B g m| :=
      circDist_le_abs_sub_int _ _ _
    _ = |arithmeticTail B g m| := by rw [hid]
    _ ≤ _ := by
      simpa only [arithmeticTail, Real.norm_eq_abs, abs_div, abs_pow,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) B)] using
          norm_tsum_le_tsum_norm (summable_arithmeticTail_of_summable hB hg m).norm

/-- A shifted positive prefix is contained in a larger unshifted prefix;
the same absolute coefficient mean bound therefore controls it (the relevant section).
-/
theorem sum_abs_shifted_prefix_le {g : ℕ → ℤ} {C : ℝ}
    (hmean : ∀ K : ℕ, ∑ n ∈ Icc 1 K, |(g n : ℝ)| ≤ C * K) (N j : ℕ) :
    ∑ m ∈ Icc 1 N, |(g (m + j + 1) : ℝ)| ≤ C * (N + j + 1 : ℕ) := by
  have hsub : (Icc 1 N).map (addRightEmbedding (j + 1)) ⊆ Icc 1 (N + j + 1) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_map.mp hn
    simp only [addRightEmbedding_apply, mem_Icc] at *
    omega
  calc _ = ∑ n ∈ (Icc 1 N).map (addRightEmbedding (j + 1)), |(g n : ℝ)| := by
        simp only [sum_map, addRightEmbedding_apply, Nat.add_assoc]
    _ ≤ ∑ n ∈ Icc 1 (N + j + 1), |(g n : ℝ)| :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
    _ ≤ _ := hmean _

/-- **Shifted Lambert bridge, orbit mean estimate.** An absolute coefficient
prefix bound `C N` gives circle-distance prefix bound `3C N`, uniformly in
the sample length. The comparison real can be any rational approximant. -/
theorem sum_circDist_le_of_coefficient_mean {B : ℕ} (hB : 2 ≤ B) {g : ℕ → ℤ}
    (hg : Summable (fun n : ℕ => (g (n + 1) : ℝ) / (B : ℝ) ^ (n + 1)))
    {C : ℝ} (hC : 0 ≤ C)
    (hmean : ∀ K : ℕ, ∑ n ∈ Icc 1 K, |(g n : ℝ)| ≤ C * K)
    {α ρ : ℝ} (hseries : α - ρ = additiveSeries B g) {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Icc 1 N, circDist ((B : ℝ) ^ m * α) ((B : ℝ) ^ m * ρ) ≤
      3 * C * N := by
  have hB0 : B ≠ 0 := by omega
  have hs (m : ℕ) := summable_abs_arithmeticTail hB0 hg m
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hmajor : ∀ j : ℕ,
      (∑ m ∈ Icc 1 N, |(g (m + j + 1) : ℝ)| / (B : ℝ) ^ (j + 1)) ≤
        (C * N) * (((j : ℝ) + 2) / (B : ℝ) ^ (j + 1)) := by
    intro j
    rw [← sum_div]
    calc _ ≤ (C * (N + j + 1 : ℕ)) / (B : ℝ) ^ (j + 1) :=
        div_le_div_of_nonneg_right (sum_abs_shifted_prefix_le hmean N j) (by positivity)
      _ ≤ (C * N * ((j : ℝ) + 2)) / (B : ℝ) ^ (j + 1) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hC
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      _ = _ := by ring
  calc _ ≤ ∑ m ∈ Icc 1 N, ∑' j : ℕ,
      |(g (m + j + 1) : ℝ)| / (B : ℝ) ^ (j + 1) :=
        sum_le_sum fun m _ => circDist_le_abs_coefficient_tail hB0 hg hseries m
    _ = ∑' j : ℕ, ∑ m ∈ Icc 1 N,
      |(g (m + j + 1) : ℝ)| / (B : ℝ) ^ (j + 1) :=
        (Summable.tsum_finsetSum (fun m _ => hs m)).symm
    _ ≤ ∑' j : ℕ, (C * N) * (((j : ℝ) + 2) / (B : ℝ) ^ (j + 1)) :=
      (summable_sum (fun m _ => hs m)).tsum_le_tsum hmajor
        ((summable_prefix_geometric_kernel hB).mul_left (C * N))
    _ = (C * N) * ∑' j : ℕ, ((j : ℝ) + 2) / (B : ℝ) ^ (j + 1) := tsum_mul_left
    _ ≤ (C * N) * 3 := mul_le_mul_of_nonneg_left
      (tsum_prefix_geometric_kernel_le hB) (by positivity)
    _ = _ := by ring

end LambertDigits.Averages
end Arithmetic_000

section Arithmetic_001

/-! # Mean bounds for summable divisor coefficients

The shifted Lambert bridge in the relevant section can retain the original prime-power
correction coefficients. Exact counting of positive multiples bounds the
absolute divisor sum on every initial interval. This also permits a direct
affine restriction without a gcd decomposition or a separate baseline term.
-/

open Finset Filter
open scoped Topology

namespace LambertDigits.Averages

/-- The reciprocal absolute coefficient mass used in the shifted Lambert
bridge (the relevant section); the summability premise is supplied with each estimate.
-/
noncomputable def reciprocalCoeffMass (c : ℕ → ℤ) : ℝ :=
  ∑' q : ℕ, |(c q : ℝ)| / q

/-- Reciprocal absolute coefficient mass is nonnegative (the relevant section).
-/
theorem reciprocalCoeffMass_nonneg (c : ℕ → ℤ) : 0 ≤ reciprocalCoeffMass c :=
  tsum_nonneg fun _ => by positivity

/-- Retain only divisor coefficients strictly above the cutoff (the relevant section).
-/
def divisorCoeffTail (c : ℕ → ℤ) (M q : ℕ) : ℤ := if M < q then c q else 0

/-- Tail coefficients satisfy the same reciprocal summability condition (the relevant section).
-/
theorem summable_divisorCoeffTail {c : ℕ → ℤ}
    (hc : Summable fun q : ℕ => |(c q : ℝ)| / q) (M : ℕ) :
    Summable fun q : ℕ => |(divisorCoeffTail c M q : ℝ)| / q := by
  apply hc.of_nonneg_of_le (fun _ => by positivity)
  intro q
  by_cases hq : M < q
  · simp [divisorCoeffTail, hq]
  · simpa only [divisorCoeffTail, if_neg hq, Int.cast_zero, abs_zero, zero_div] using
      (div_nonneg (abs_nonneg (c q : ℝ)) (Nat.cast_nonneg q))

/-- The tail mass is one quarter of the already audited Lambert error budget. -/
theorem reciprocalCoeffMass_tail_eq (c : ℕ → ℤ) (M : ℕ) :
    reciprocalCoeffMass (divisorCoeffTail c M) = lambertDelta c M / 4 := by
  have hterm (q : ℕ) : |(divisorCoeffTail c M q : ℝ)| / q =
      if M < q then |(c q : ℝ)| / q else 0 := by
    by_cases hq : M < q <;> simp [divisorCoeffTail, hq]
  simp only [reciprocalCoeffMass, hterm, lambertDelta]
  ring

/-- The reciprocal coefficient tail tends to zero, before any affine scale
or word length is chosen (the relevant section).
-/
theorem tendsto_reciprocalCoeffMass_tail {c : ℕ → ℤ}
    (hc : Summable fun q : ℕ => |(c q : ℝ)| / q) :
    Tendsto (fun M => reciprocalCoeffMass (divisorCoeffTail c M)) atTop (𝓝 0) := by
  simpa only [reciprocalCoeffMass_tail_eq, zero_div] using
    (tendsto_lambertDelta hc).div_const 4

/-- Positive divisors above one can be enumerated inside any containing
positive prefix (the relevant section, finite divisor interchange).
-/
theorem divisors_filter_eq_prefix_filter {n N : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    n.divisors.filter (fun q => 2 ≤ q) = (Icc 2 N).filter (fun q => q ∣ n) := by
  ext q
  simp only [mem_filter, Nat.mem_divisors, mem_Icc]
  constructor
  · rintro ⟨⟨hd, _⟩, hq⟩
    exact ⟨⟨hq, (Nat.le_of_dvd hn hd).trans hnN⟩, hd⟩
  · rintro ⟨⟨hq, _⟩, hd⟩
    exact ⟨⟨hd, by omega⟩, hq⟩

/-- Absolute divisor coefficients are dominated by the finite divisibility
indicator sum on the containing prefix (the relevant section).
-/
theorem abs_lambertDivisorSum_le_prefix (c : ℕ → ℤ) {n N : ℕ}
    (hn : 1 ≤ n) (hnN : n ≤ N) :
    |(lambertDivisorSum c n : ℝ)| ≤
      ∑ q ∈ Icc 2 N, if q ∣ n then |(c q : ℝ)| else 0 := by
  have heq : (lambertDivisorSum c n : ℝ) =
      ∑ q ∈ (Icc 2 N).filter (fun q => q ∣ n), (c q : ℝ) := by
    simp only [lambertDivisorSum, Int.cast_sum, Int.cast_ite, Int.cast_zero]
    rw [← sum_filter, divisors_filter_eq_prefix_filter hn hnN]
  rw [heq, ← sum_filter]
  exact abs_sum_le_sum_abs _ _

/-- Exact count of positive multiples in a prefix, in the interval notation
used by the orbit estimates (the relevant section).
-/
theorem card_prefix_multiples (N q : ℕ) :
    ((Icc 1 N).filter (fun n => q ∣ n)).card = N / q := by
  have heq : Icc 1 N = Ioc 0 N := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [heq]
  exact Nat.Ioc_filter_dvd_card_eq_div N q

/-- **Shifted Lambert bridge, mean divisor bound.** On every positive prefix,
the sum of the absolute divisor coefficients is at most its length times the
reciprocal absolute mass. No pointwise logarithmic estimate is required. -/
theorem sum_abs_lambertDivisorSum_le {c : ℕ → ℤ}
    (hc : Summable fun q : ℕ => |(c q : ℝ)| / q) (N : ℕ) :
    ∑ n ∈ Icc 1 N, |(lambertDivisorSum c n : ℝ)| ≤
      (N : ℝ) * reciprocalCoeffMass c := by
  calc _ ≤ ∑ n ∈ Icc 1 N, ∑ q ∈ Icc 2 N,
      if q ∣ n then |(c q : ℝ)| else 0 :=
        sum_le_sum fun n hn => abs_lambertDivisorSum_le_prefix c
          (mem_Icc.mp hn).1 (mem_Icc.mp hn).2
    _ = ∑ q ∈ Icc 2 N, ((N / q : ℕ) : ℝ) * |(c q : ℝ)| := by
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      rw [← sum_filter, sum_const, nsmul_eq_mul, card_prefix_multiples]
    _ ≤ ∑ q ∈ Icc 2 N, (N : ℝ) * (|(c q : ℝ)| / q) := by
      apply sum_le_sum
      intro q _
      calc _ ≤ ((N : ℝ) / q) * |(c q : ℝ)| :=
          mul_le_mul_of_nonneg_right Nat.cast_div_le (abs_nonneg _)
        _ = _ := by ring
    _ = (N : ℝ) * ∑ q ∈ Icc 2 N, |(c q : ℝ)| / q := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hc.sum_le_tsum _ (fun _ _ => by positivity)) (Nat.cast_nonneg N)

/-- Each positive divisor coefficient has the linear bound needed for
absolute convergence of its digit series (the relevant section).
-/
theorem abs_lambertDivisorSum_le_mass {c : ℕ → ℤ}
    (hc : Summable fun q : ℕ => |(c q : ℝ)| / q) {n : ℕ} (hn : 1 ≤ n) :
    |(lambertDivisorSum c n : ℝ)| ≤ reciprocalCoeffMass c * n := by
  calc _ ≤ ∑ k ∈ Icc 1 n, |(lambertDivisorSum c k : ℝ)| :=
      single_le_sum (fun _ _ => abs_nonneg _) (mem_Icc.mpr ⟨hn, le_rfl⟩)
    _ ≤ (n : ℝ) * reciprocalCoeffMass c := sum_abs_lambertDivisorSum_le hc n
    _ = _ := mul_comm _ _

end LambertDigits.Averages
end Arithmetic_001

section Arithmetic_002

/-! # Forward convolution under an absolute coefficient prefix bound

The coefficient estimate is the actual prefix hypothesis from the relevant section.
The kernel is arbitrary, nonnegative, and has a summable first moment.
The shifted finite prefix estimate applies directly.
-/

open Finset

namespace LambertDigits.Pisot.Geometry

/-- Every shifted absolute forward convolution is summable. -/
theorem summable_abs_forward_convolution {g : ℕ → ℤ} {C : ℝ}
    (hC : 0 ≤ C)
    (hmean : ∀ K : ℕ, ∑ n ∈ Icc 1 K, |(g n : ℝ)| ≤ C * K)
    {w : ℕ → ℝ} (hw0 : ∀ j, 0 ≤ w j)
    (hw : Summable (fun j : ℕ => ((j : ℝ) + 2) * w j)) (m : ℕ) :
    Summable (fun j : ℕ => |(g (m + j + 1) : ℝ)| * w j) := by
  refine (hw.mul_left (C * ((m : ℝ) + 1))).of_nonneg_of_le
    (fun j => mul_nonneg (abs_nonneg _) (hw0 j)) ?_
  intro j
  have hpoint : |(g (m + j + 1) : ℝ)| ≤ C * (m + j + 1 : ℕ) := by
    calc
      _ ≤ ∑ n ∈ Icc 1 (m + j + 1), |(g n : ℝ)| :=
        Finset.single_le_sum (fun _ _ => abs_nonneg _)
          (mem_Icc.mpr ⟨by omega, le_rfl⟩)
      _ ≤ _ := hmean _
  have hsize : ((m + j + 1 : ℕ) : ℝ) ≤
      ((m : ℝ) + 1) * ((j : ℝ) + 2) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) j,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) j)]
  calc
    _ ≤ (C * (m + j + 1 : ℕ)) * w j :=
      mul_le_mul_of_nonneg_right hpoint (hw0 j)
    _ ≤ (C * (((m : ℝ) + 1) * ((j : ℝ) + 2))) * w j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize hC) (hw0 j)
    _ = (C * ((m : ℝ) + 1)) * (((j : ℝ) + 2) * w j) := by ring

/-- The mean of the absolute forward convolution is controlled uniformly
in the sample length by the weighted kernel mass. -/
theorem sum_abs_forward_convolution_le {g : ℕ → ℤ} {C : ℝ}
    (hC : 0 ≤ C)
    (hmean : ∀ K : ℕ, ∑ n ∈ Icc 1 K, |(g n : ℝ)| ≤ C * K)
    {w : ℕ → ℝ} (hw0 : ∀ j, 0 ≤ w j)
    (hw : Summable (fun j : ℕ => ((j : ℝ) + 2) * w j))
    {N : ℕ} (hN : 1 ≤ N) :
    (∑ m ∈ Icc 1 N, ∑' j : ℕ, |(g (m + j + 1) : ℝ)| * w j) ≤
      C * N * ∑' j : ℕ, ((j : ℝ) + 2) * w j := by
  have hs (m : ℕ) := summable_abs_forward_convolution hC hmean hw0 hw m
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hmajor (j : ℕ) :
      (∑ m ∈ Icc 1 N, |(g (m + j + 1) : ℝ)| * w j) ≤
        (C * N) * (((j : ℝ) + 2) * w j) := by
    rw [← Finset.sum_mul]
    calc
      _ ≤ (C * (N + j + 1 : ℕ)) * w j :=
        mul_le_mul_of_nonneg_right
          (LambertDigits.Averages.sum_abs_shifted_prefix_le hmean N j) (hw0 j)
      _ ≤ (C * N * ((j : ℝ) + 2)) * w j := by
        apply mul_le_mul_of_nonneg_right _ (hw0 j)
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hC
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) j,
          mul_nonneg (sub_nonneg.mpr hNreal) (Nat.cast_nonneg (α := ℝ) j)]
      _ = _ := by ring
  calc
    _ = ∑' j : ℕ, ∑ m ∈ Icc 1 N, |(g (m + j + 1) : ℝ)| * w j :=
      (Summable.tsum_finsetSum (fun m _ => hs m)).symm
    _ ≤ ∑' j : ℕ, (C * N) * (((j : ℝ) + 2) * w j) :=
      (summable_sum (fun m _ => hs m)).tsum_le_tsum hmajor (hw.mul_left (C * N))
    _ = C * N * ∑' j : ℕ, ((j : ℝ) + 2) * w j := tsum_mul_left

/-- The finite backward convolution has prefix mean at most the coefficient
prefix constant times the total kernel mass. No value of `g 0` is used. -/
theorem sum_abs_backward_convolution_le {g : ℕ → ℤ} {C : ℝ}
    (hC : 0 ≤ C)
    (hmean : ∀ K : ℕ, ∑ n ∈ Icc 1 K, |(g n : ℝ)| ≤ C * K)
    {w : ℕ → ℝ} (hw0 : ∀ j, 0 ≤ w j) (hw : Summable w) (N : ℕ) :
    (∑ m ∈ Icc 1 N, ∑ j ∈ range m, |(g (m - j) : ℝ)| * w j) ≤
      C * N * ∑' j : ℕ, w j := by
  have hcolumn (j : ℕ) :
      (∑ m ∈ Icc (j + 1) N, |(g (m - j) : ℝ)|) ≤ C * N := by
    have hshift : (∑ m ∈ Icc (j + 1) N, |(g (m - j) : ℝ)|) =
        ∑ n ∈ Icc 1 (N - j), |(g n : ℝ)| := by
      apply sum_bij (fun m _ => m - j)
      · intro m hm
        simp only [mem_Icc] at *
        omega
      · intro m hm n hn hmn
        simp only [mem_Icc] at *
        omega
      · intro n hn
        refine ⟨n + j, ?_, by omega⟩
        simp only [mem_Icc] at *
        omega
      · intro m hm
        rfl
    rw [hshift]
    exact (hmean (N - j)).trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.sub_le N j) hC)
  have htriangle :
      (∑ m ∈ Icc 1 N, ∑ j ∈ range m, |(g (m - j) : ℝ)| * w j) =
        ∑ j ∈ range (N + 1), ∑ m ∈ Icc (j + 1) N,
          |(g (m - j) : ℝ)| * w j := by
    have ht := (sum_Ico_Ico_comm' 0 (N + 1)
      (fun j m => |(g (m - j) : ℝ)| * w j)).symm
    simp only [Nat.Ico_zero_eq_range] at ht
    simp only [Ico_add_one_right_eq_Icc] at ht
    rw [sum_range_eq_add_Ico
      (fun m => ∑ j ∈ range m, |(g (m - j) : ℝ)| * w j)
      (Nat.succ_pos N)] at ht
    simpa only [range_zero, sum_empty, zero_add, Nat.succ_eq_add_one,
      Ico_add_one_right_eq_Icc] using ht
  rw [htriangle]
  calc
    _ ≤ ∑ j ∈ range (N + 1), (C * N) * w j := by
      apply sum_le_sum
      intro j _
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hcolumn j) (hw0 j)
    _ = (C * N) * ∑ j ∈ range (N + 1), w j := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hw.sum_le_tsum _ (fun j _ => hw0 j)) (by positivity)

/-- The existing divisor-mean theorem supplies a nonnegative prefix
constant tending to zero, uniformly in every sample length. The coefficients
are arbitrary signed integers; no additivity hypothesis is needed. -/
theorem eventually_divisorTail_prefix_constant_lt {c : ℕ → ℤ}
    (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q : ℕ in Filter.atTop,
      0 ≤ LambertDigits.Averages.reciprocalCoeffMass (LambertDigits.Averages.divisorCoeffTail c Q) ∧
      LambertDigits.Averages.reciprocalCoeffMass (LambertDigits.Averages.divisorCoeffTail c Q) < ε ∧
      ∀ K : ℕ, (∑ n ∈ Icc 1 K,
        |(LambertDigits.Averages.lambertDivisorSum (LambertDigits.Averages.divisorCoeffTail c Q) n : ℝ)|) ≤
        LambertDigits.Averages.reciprocalCoeffMass (LambertDigits.Averages.divisorCoeffTail c Q) * K := by
  filter_upwards [
    (LambertDigits.Averages.tendsto_reciprocalCoeffMass_tail hc).eventually_lt_const hε] with Q hQ
  refine ⟨LambertDigits.Averages.reciprocalCoeffMass_nonneg _, hQ, ?_⟩
  intro K
  simpa only [mul_comm] using LambertDigits.Averages.sum_abs_lambertDivisorSum_le
    (LambertDigits.Averages.summable_divisorCoeffTail hc Q) K

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.summable_abs_forward_convolution
#print axioms LambertDigits.Pisot.Geometry.sum_abs_forward_convolution_le
#print axioms LambertDigits.Pisot.Geometry.sum_abs_backward_convolution_le
#print axioms LambertDigits.Pisot.Geometry.eventually_divisorTail_prefix_constant_lt
end Arithmetic_002

section Arithmetic_003

/-!
# Finite divisor truncations

The rational approximants in the shifted Lambert bridge retain the original
coefficients through a fixed modulus cutoff. Their difference from the full
divisor sequence is exactly the complementary tail, including at zero.
-/

open Finset

namespace LambertDigits.Averages

/-- Retain only divisor coefficients at or below a fixed cutoff (the relevant section).
-/
def divisorCoeffTrunc (c : ℕ → ℤ) (M q : ℕ) : ℤ := if q ≤ M then c q else 0

/-- A finite coefficient truncation inherits reciprocal summability (the relevant section).
-/
theorem summable_divisorCoeffTrunc {c : ℕ → ℤ}
    (hc : Summable fun q : ℕ => |(c q : ℝ)| / q) (M : ℕ) :
    Summable fun q : ℕ => |(divisorCoeffTrunc c M q : ℝ)| / q := by
  apply hc.of_nonneg_of_le (fun _ => by positivity)
  intro q
  by_cases hq : q ≤ M
  · simp [divisorCoeffTrunc, hq]
  · simpa only [divisorCoeffTrunc, if_neg hq, Int.cast_zero, abs_zero, zero_div] using
      (div_nonneg (abs_nonneg (c q : ℝ)) (Nat.cast_nonneg q))

/-- The full divisor sequence minus its finite truncation is precisely the
tail divisor sequence (the relevant section).
-/
theorem lambertDivisorSum_sub_trunc (c : ℕ → ℤ) (M n : ℕ) :
    lambertDivisorSum c n - lambertDivisorSum (divisorCoeffTrunc c M) n =
      lambertDivisorSum (divisorCoeffTail c M) n := by
  unfold lambertDivisorSum
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro q _
  by_cases hq2 : 2 ≤ q
  · by_cases hqM : q ≤ M
    · simp [hq2, divisorCoeffTrunc, divisorCoeffTail, hqM, Nat.not_lt.mpr hqM]
    · simp [hq2, divisorCoeffTrunc, divisorCoeffTail, hqM, Nat.lt_of_not_ge hqM]
  · simp [hq2]

/-- The finite divisor support of a truncation is the corresponding finite
divisibility filter, for every positive argument (the relevant section).
-/
theorem divisors_trunc_filter_eq {n : ℕ} (hn : n ≠ 0) (M : ℕ) :
    n.divisors.filter (fun q => 2 ≤ q ∧ q ≤ M) =
      (Icc 2 M).filter (fun q => q ∣ n) := by
  ext q
  simp only [mem_filter, Nat.mem_divisors, mem_Icc]
  tauto

/-- The truncated divisor sequence is a finite sum of periodic divisibility
indicators on every positive argument (the relevant section).
-/
theorem lambertDivisorSum_trunc_eq (c : ℕ → ℤ) (M : ℕ) {n : ℕ} (hn : n ≠ 0) :
    lambertDivisorSum (divisorCoeffTrunc c M) n =
      ∑ q ∈ Icc 2 M, if q ∣ n then c q else 0 := by
  calc _ = ∑ q ∈ n.divisors, if 2 ≤ q ∧ q ≤ M then c q else 0 := by
        unfold lambertDivisorSum
        apply sum_congr rfl
        intro q _
        by_cases hq2 : 2 ≤ q <;> by_cases hqM : q ≤ M <;>
          simp [divisorCoeffTrunc, hq2, hqM]
    _ = _ := by rw [← sum_filter, divisors_trunc_filter_eq hn, sum_filter]

end LambertDigits.Averages
end Arithmetic_003

section Arithmetic_004

/-! # Integer-periodic divisor cutoffs, including the coefficient at one

The periodic extension in Theorem is defined on all of `ℤ` by the finite
divisibility-indicator sum. Its value at zero is the full finite sum, rather
than the value assigned by `Nat.divisors 0`. The coefficient at one is retained.
The positive-index adapter connects this literal periodic extension to the
divisor-truncation and mean-bound theorems.
-/

noncomputable section

open Finset LambertDigits.Averages

namespace LambertDigits.Pisot.Geometry

/-- The paper's finite divisor sum, extended periodically to every integer.
In particular, the `a = 1` summand is retained even when `n = 0`. -/
def periodicDivisorCutoff (c : ℕ → ℤ) (Q : ℕ) (n : ℤ) : ℤ :=
  ∑ a ∈ Icc 1 Q, if (a : ℤ) ∣ n then c a else 0

/-- Zero is divisible by every positive modulus. The periodic extension
therefore has this value at zero, not in general the value zero. -/
@[simp] theorem periodicDivisorCutoff_zero (c : ℕ → ℤ) (Q : ℕ) :
    periodicDivisorCutoff c Q 0 = ∑ a ∈ Icc 1 Q, c a := by
  simp [periodicDivisorCutoff]

/-- The cutoff at one is exactly the constant first coefficient. -/
@[simp] theorem periodicDivisorCutoff_one (c : ℕ → ℤ) (n : ℤ) :
    periodicDivisorCutoff c 1 n = c 1 := by
  simp [periodicDivisorCutoff]

/-- Every included positive modulus divides `Q!`; addition of that period
preserves divisibility for all integer arguments, including negative ones. -/
theorem periodicDivisorCutoff_periodic (c : ℕ → ℤ) (Q : ℕ) :
    Function.Periodic (periodicDivisorCutoff c Q) (Q.factorial : ℤ) := by
  intro n
  unfold periodicDivisorCutoff
  apply sum_congr rfl
  intro a ha
  have ha0 : 0 < a := by
    have ha1 := (mem_Icc.mp ha).1
    omega
  have had : a ∣ Q.factorial := Nat.dvd_factorial ha0 (mem_Icc.mp ha).2
  have hadZ : (a : ℤ) ∣ (Q.factorial : ℤ) := Int.natCast_dvd_natCast.mpr had
  simp only [dvd_add_left hadZ]

/-- The chosen integer period is strictly positive even when `Q = 0`. -/
theorem periodicDivisorCutoff_period_pos (Q : ℕ) :
    (0 : ℤ) < (Q.factorial : ℤ) := by
  exact_mod_cast Nat.factorial_pos Q

/-- A finite coefficient sum is a uniform absolute bound for the periodic
extension over its entire integer domain. -/
theorem abs_periodicDivisorCutoff_le (c : ℕ → ℤ) (Q : ℕ) (n : ℤ) :
    |periodicDivisorCutoff c Q n| ≤ ∑ a ∈ Icc 1 Q, |c a| := by
  unfold periodicDivisorCutoff
  calc
    _ ≤ ∑ a ∈ Icc 1 Q, |if (a : ℤ) ∣ n then c a else 0| :=
      abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro a _
      by_cases ha : (a : ℤ) ∣ n <;> simp [ha]

/-- The same uniform bound in the real norm used by orbit estimates. -/
theorem abs_periodicDivisorCutoff_real_le (c : ℕ → ℤ) (Q : ℕ) (n : ℤ) :
    |(periodicDivisorCutoff c Q n : ℝ)| ≤ ∑ a ∈ Icc 1 Q, |(c a : ℝ)| := by
  exact_mod_cast abs_periodicDivisorCutoff_le c Q n

/-- At a positive natural argument, the periodic extension is precisely the
original truncated divisor sum plus the first coefficient. -/
theorem periodicDivisorCutoff_natCast (c : ℕ → ℤ) {Q n : ℕ}
    (hQ : 1 ≤ Q) (hn : n ≠ 0) :
    periodicDivisorCutoff c Q (n : ℤ) =
      c 1 + lambertDivisorSum (divisorCoeffTrunc c Q) n := by
  have hsplit : Icc (1 : ℕ) Q = insert 1 (Icc 2 Q) := by
    ext a
    simp only [mem_Icc, mem_insert]
    omega
  have hnot : (1 : ℕ) ∉ Icc 2 Q := by simp
  rw [periodicDivisorCutoff, hsplit, sum_insert hnot,
    lambertDivisorSum_trunc_eq c Q hn]
  simp only [Nat.cast_one, one_dvd, ite_true, Int.natCast_dvd_natCast]

/-- The full natural divisor sum, retaining the first coefficient. Its value
at zero follows `Nat.divisors`, so it is only compared to the periodic
extension on positive arguments. -/
def fullDivisorSum (c : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ a ∈ n.divisors, c a

/-- Separating the divisor one gives the exact existing Lambert convention. -/
theorem fullDivisorSum_eq_c1_add_lambertDivisorSum (c : ℕ → ℤ)
    {n : ℕ} (hn : n ≠ 0) :
    fullDivisorSum c n = c 1 + lambertDivisorSum c n := by
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hn
  have herase : n.divisors.erase 1 = n.divisors.filter (fun a => 2 ≤ a) := by
    ext a
    simp only [mem_erase, mem_filter]
    constructor
    · rintro ⟨ha1, ha⟩
      have ha0 := Nat.pos_of_mem_divisors ha
      exact ⟨ha, by omega⟩
    · rintro ⟨ha, ha2⟩
      exact ⟨by omega, ha⟩
  calc
    fullDivisorSum c n = c 1 + ∑ a ∈ n.divisors.erase 1, c a :=
      (add_sum_erase n.divisors c h1).symm
    _ = c 1 + lambertDivisorSum c n := by
      simp only [herase, sum_filter, lambertDivisorSum]

/-- Above a cutoff containing one, the error between the full divisor sum
and the integer-periodic approximant is exactly the original tail divisor sum. -/
theorem fullDivisorSum_sub_periodicDivisorCutoff (c : ℕ → ℤ) {Q n : ℕ}
    (hQ : 1 ≤ Q) (hn : n ≠ 0) :
    fullDivisorSum c n - periodicDivisorCutoff c Q (n : ℤ) =
      lambertDivisorSum (divisorCoeffTail c Q) n := by
  rw [fullDivisorSum_eq_c1_add_lambertDivisorSum c hn,
    periodicDivisorCutoff_natCast c hQ hn]
  calc
    _ = lambertDivisorSum c n - lambertDivisorSum (divisorCoeffTrunc c Q) n := by ring
    _ = _ := lambertDivisorSum_sub_trunc c Q n

/-- The literal periodic approximants, including `c 1`, have the paper's
exact finite-prefix error bound for arbitrary signed divisor coefficients.
The tail mass tends to zero by the existing
`tendsto_reciprocalCoeffMass_tail`; no additivity premise is used. -/
theorem sum_abs_fullDivisorSum_sub_periodicDivisorCutoff_le {c : ℕ → ℤ}
    (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a)) {Q : ℕ}
    (hQ : 1 ≤ Q) (X : ℕ) :
    ∑ n ∈ Icc 1 X,
      |((fullDivisorSum c n - periodicDivisorCutoff c Q (n : ℤ) : ℤ) : ℝ)|
      ≤ (X : ℝ) * reciprocalCoeffMass (divisorCoeffTail c Q) := by
  calc
    _ = ∑ n ∈ Icc 1 X, |(lambertDivisorSum (divisorCoeffTail c Q) n : ℝ)| := by
      apply sum_congr rfl
      intro n hn
      have hn0 : n ≠ 0 := by
        have hn1 := (mem_Icc.mp hn).1
        omega
      rw [fullDivisorSum_sub_periodicDivisorCutoff c hQ hn0]
    _ ≤ _ := sum_abs_lambertDivisorSum_le (summable_divisorCoeffTail hc Q) X

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.periodicDivisorCutoff_periodic
#print axioms LambertDigits.Pisot.Geometry.periodicDivisorCutoff_period_pos
#print axioms LambertDigits.Pisot.Geometry.abs_periodicDivisorCutoff_real_le
#print axioms LambertDigits.Pisot.Geometry.periodicDivisorCutoff_natCast
#print axioms LambertDigits.Pisot.Geometry.fullDivisorSum_eq_c1_add_lambertDivisorSum
#print axioms LambertDigits.Pisot.Geometry.sum_abs_fullDivisorSum_sub_periodicDivisorCutoff_le
end
end Arithmetic_004

section Arithmetic_005

/-!
# The ordinary-normality criterion for general additive functions

Convergence of the active-prime reciprocal sum gives a reciprocally summable
integer divisor representation. The strongly additive prime part supplies its
prime coefficients, and the two existing companion corrections supply all
higher prime powers. The Lambert zero-entropy theorem then proves necessity.
-/

open Finset Filter

namespace LambertDigits.Averages

open PrimeGapNormality.BFree

/-- The prime-supported coefficients carrying the prime values of `f`. -/
noncomputable def primePartCoefficients (f : ℕ → ℤ) (q : ℕ) : ℤ :=
  if q.Prime then f q else 0

/-- The strongly additive function with the same prime values as `f`. -/
noncomputable def stronglyAdditiveCompanion (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ p ∈ n.primeFactors, f p

/-- The strongly additive companion is additive on coprime positive arguments. -/
theorem stronglyAdditiveCompanion_isArithmeticAdditive (f : ℕ → ℤ) :
    IsArithmeticAdditive (stronglyAdditiveCompanion f) := by
  intro m n hm hn hmn
  simp only [stronglyAdditiveCompanion, Nat.primeFactors_mul hm hn,
    sum_union hmn.disjoint_primeFactors]

/-- At a positive prime power the strongly additive companion has value `f p`. -/
theorem stronglyAdditiveCompanion_prime_pow (f : ℕ → ℤ) {p k : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) :
    stronglyAdditiveCompanion f (p ^ k) = f p := by
  simp [stronglyAdditiveCompanion,
    Nat.primeFactors_prime_pow (by omega : k ≠ 0) hp]

/-- The strongly additive companion agrees with the original prime values. -/
theorem stronglyAdditiveCompanion_prime (f : ℕ → ℤ) {p : ℕ} (hp : p.Prime) :
    stronglyAdditiveCompanion f p = f p := by
  simp [stronglyAdditiveCompanion, hp.primeFactors]

/-- The original prime-power bound also bounds the strongly additive companion. -/
theorem stronglyAdditiveCompanion_primePowerBound {f : ℕ → ℤ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : PrimePowerBound f M) :
    PrimePowerBound (stronglyAdditiveCompanion f) M := by
  intro p k hp hk
  rw [stronglyAdditiveCompanion_prime_pow f hp hk]
  have hpM : |(f p : ℝ)| ≤ M := by simpa using hM p 1 hp le_rfl
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

/-- Both prime companions have the same completely additive companion. -/
theorem additiveCompanion_stronglyAdditiveCompanion (f : ℕ → ℤ) (n : ℕ) :
    additiveCompanion (stronglyAdditiveCompanion f) n = additiveCompanion f n := by
  rw [additiveCompanion_eq_sum_primeFactors, additiveCompanion_eq_sum_primeFactors]
  apply sum_congr rfl
  intro p hp
  rw [stronglyAdditiveCompanion_prime f (Nat.prime_of_mem_primeFactors hp)]

/-- Prime-supported divisor coefficients recover the strongly additive function. -/
theorem lambertDivisorSum_primePartCoefficients (f : ℕ → ℤ) (n : ℕ) :
    lambertDivisorSum (primePartCoefficients f) n = stronglyAdditiveCompanion f n := by
  rw [lambertDivisorSum, stronglyAdditiveCompanion,
    Nat.primeFactors_eq_to_filter_divisors_prime, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hp : p.Prime
  · simp [primePartCoefficients, hp, hp.two_le]
  · simp [primePartCoefficients, hp]

/-- Convergent active-prime reciprocals give summable absolute prime weights. -/
theorem summable_primePartCoefficients {f : ℕ → ℤ} {M : ℝ}
    (_hM0 : 0 ≤ M) (hM : PrimePowerBound f M)
    (hsum : Summable (activePrimeReciprocals f)) :
    Summable (fun q : ℕ => |(primePartCoefficients f q : ℝ)| / q) := by
  refine Summable.of_nonneg_of_le (fun q => by positivity) (fun p => ?_)
    (hsum.mul_left M)
  by_cases hp : p.Prime
  · by_cases hfp : f p = 0
    · simp [primePartCoefficients, hp, hfp, activePrimeReciprocals, Set.indicator]
    · have hpM : |(f p : ℝ)| ≤ M := by simpa using hM p 1 hp le_rfl
      simpa [primePartCoefficients, activePrimeReciprocals, Set.indicator, hp, hfp,
        div_eq_mul_inv] using
        div_le_div_of_nonneg_right hpM (Nat.cast_nonneg p : (0 : ℝ) ≤ p)
  · simp [primePartCoefficients, hp, activePrimeReciprocals, Set.indicator]

/-- The integer divisor coefficients of a general additive function. -/
noncomputable def additiveDivisorCoefficients (f : ℕ → ℤ) (q : ℕ) : ℤ :=
  primePartCoefficients f q + correctionCoefficients (stronglyAdditiveCompanion f) q -
    correctionCoefficients f q

/-- These coefficients recover `f` at every positive integer; its value at zero
is not constrained by arithmetic additivity. -/
theorem lambertDivisorSum_additiveDivisorCoefficients {f : ℕ → ℤ}
    (hf : IsArithmeticAdditive f) {n : ℕ} (hn : n ≠ 0) :
    lambertDivisorSum (additiveDivisorCoefficients f) n = f n := by
  calc lambertDivisorSum (additiveDivisorCoefficients f) n =
      lambertDivisorSum (primePartCoefficients f) n +
        lambertDivisorSum (correctionCoefficients (stronglyAdditiveCompanion f)) n -
        lambertDivisorSum (correctionCoefficients f) n := by
          simp only [lambertDivisorSum]
          rw [← sum_add_distrib, ← sum_sub_distrib]
          apply sum_congr rfl
          intro q _
          by_cases hq : 2 ≤ q <;> simp [additiveDivisorCoefficients, hq]
    _ = f n := by
      rw [lambertDivisorSum_primePartCoefficients,
        lambertDivisorSum_correctionCoefficients
          (stronglyAdditiveCompanion_isArithmeticAdditive f) hn,
        lambertDivisorSum_correctionCoefficients hf hn,
        additiveCompanion_stronglyAdditiveCompanion]
      ring

/-- The divisor coefficients have summable reciprocal absolute values whenever
the active-prime reciprocal sum converges. -/
theorem summable_additiveDivisorCoefficients {f : ℕ → ℤ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : PrimePowerBound f M)
    (hsum : Summable (activePrimeReciprocals f)) :
    Summable (fun q : ℕ => |(additiveDivisorCoefficients f q : ℝ)| / q) := by
  have hp := summable_primePartCoefficients hM0 hM hsum
  have hg := summable_correctionCoefficients hM0
    (stronglyAdditiveCompanion_primePowerBound hM0 hM)
  have hf := summable_correctionCoefficients hM0 hM
  refine Summable.of_nonneg_of_le (fun q => by positivity) (fun q => ?_)
    ((hp.add hg).add hf)
  simp only [additiveDivisorCoefficients, Int.cast_sub, Int.cast_add]
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
  exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

/-- A positive-argument divisor representation suitable also for affine series. -/
theorem IsArithmeticAdditive.exists_summable_divisorCoefficients {f : ℕ → ℤ}
    (hf : IsArithmeticAdditive f) {M : ℝ} (hM0 : 0 ≤ M) (hM : PrimePowerBound f M)
    (hsum : Summable (activePrimeReciprocals f)) :
    ∃ c : ℕ → ℤ, Summable (fun q : ℕ => |(c q : ℝ)| / q) ∧
      ∀ n, n ≠ 0 → lambertDivisorSum c n = f n :=
  ⟨additiveDivisorCoefficients f, summable_additiveDivisorCoefficients hM0 hM hsum,
    fun _ hn => lambertDivisorSum_additiveDivisorCoefficients hf hn⟩

/-- The ordinary series equals the Lambert series of its summable divisor
coefficients in the convergent active-prime case. -/
theorem additiveSeries_eq_lambert_additiveDivisorCoefficients {f : ℕ → ℤ}
    (hf : IsArithmeticAdditive f) {B : ℕ} (hB : 2 ≤ B) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : PrimePowerBound f M)
    (hsum : Summable (activePrimeReciprocals f)) :
    additiveSeries B f = lambert B (additiveDivisorCoefficients f) := by
  rw [lambert_eq_additiveSeries_divisorSum hB
    (summable_lambertTerm hB (summable_additiveDivisorCoefficients hM0 hM hsum)).norm]
  apply tsum_congr
  intro n
  rw [lambertDivisorSum_additiveDivisorCoefficients hf (by omega : n + 1 ≠ 0)]

/-- General additive series have zero dyadic word-entropy rate when their
active-prime reciprocal sum converges. -/
theorem IsArithmeticAdditive.zeroEntropy_dyadic_of_summable_activePrimes
    {f : ℕ → ℤ} (hf : IsArithmeticAdditive f) {B : ℕ} (hB : 2 ≤ B) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : PrimePowerBound f M)
    (hsum : Summable (activePrimeReciprocals f)) :
    ∀ ε > 0, ∀ᶠ R : ℕ in atTop, ∀ᶠ N : ℝ in atTop,
      blockEntropy B R (dyadicFreq B R (additiveSeries B f) N) ≤ ε * R := by
  rw [additiveSeries_eq_lambert_additiveDivisorCoefficients hf hB hM0 hM hsum]
  exact lemma_5_2_dyadic hB (summable_additiveDivisorCoefficients hM0 hM hsum)

/-- Necessity of active-prime divergence for ordinary normality of a general
additive series. -/
theorem not_isNormal_additiveSeries_of_summable_activePrimes {f : ℕ → ℤ}
    (hf : IsArithmeticAdditive f) {B : ℕ} (hB : 2 ≤ B) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : PrimePowerBound f M)
    (hsum : Summable (activePrimeReciprocals f)) :
    ¬ IsNormal B (additiveSeries B f) := by
  rw [additiveSeries_eq_lambert_additiveDivisorCoefficients hf hB hM0 hM hsum]
  exact not_isNormal_lambert_of_summable hB
    (summable_additiveDivisorCoefficients hM0 hM hsum)

/-- The full ordinary-normality criterion, with the existing normality
definition and the exact general additive hypotheses. -/
theorem additiveSeries_isNormal_iff {f : ℕ → ℤ} (hf : IsArithmeticAdditive f)
    {B : ℕ} (hB : 2 ≤ B) {M : ℝ} (hM0 : 0 ≤ M) (hM : PrimePowerBound f M) :
    IsNormal B (additiveSeries B f) ↔ HasDivergentActivePrimes f := by
  constructor
  · intro hnormal hsum
    exact not_isNormal_additiveSeries_of_summable_activePrimes hf hB hM0 hM hsum hnormal
  · exact additiveSeries_isNormal hf hB hM0 hM

end LambertDigits.Averages
end Arithmetic_005

section Arithmetic_006

/-!
# Exact signed prime-power increments

The existing natural-indexed divisor coefficients are identified with the
literal increments of an arithmetic-additive function. Positive exponents
are encoded by k + 1, so neither the value at zero nor a spurious exponent
zero occurs in the support. No positivity assumption on the increments is
made.
-/

open Finset

namespace LambertDigits.Averages

/-- The signed increment at exponent k; exponent zero gives zero. -/
def primePowerIncrement (f : ℕ → ℤ) (p k : ℕ) : ℤ :=
  f (p ^ k) - f (p ^ (k - 1))

/-- The support of the signed increments at positive prime powers. -/
def primePowerIncrementSupport (f : ℕ → ℤ) : Set (Nat.Primes × ℕ) :=
  {v | primePowerIncrement f v.1 (v.2 + 1) ≠ 0}

/-- The positive prime-power modulus belonging to a prime/exponent index. -/
def positivePrimePowerModulus (v : Nat.Primes × ℕ) : ℕ :=
  (v.1 : ℕ) ^ (v.2 + 1)

/-- Distinct positive prime-power indices have distinct moduli. -/
theorem positivePrimePowerModulus_injective :
    Function.Injective positivePrimePowerModulus := by
  rintro ⟨p, k⟩ ⟨q, l⟩ h
  have hfac := congrArg Nat.primeFactors h
  simp only [positivePrimePowerModulus,
    Nat.primeFactors_prime_pow (by omega : k + 1 ≠ 0) p.prop,
    Nat.primeFactors_prime_pow (by omega : l + 1 ≠ 0) q.prop] at hfac
  have hpq : p = q := Subtype.ext (singleton_injective hfac)
  subst q
  have hkl := Nat.pow_right_injective p.prop.two_le h
  have hkl' : k = l := by omega
  subst l
  rfl

/-- Every positive prime-power modulus satisfies the Lambert lower cutoff. -/
theorem two_le_positivePrimePowerModulus (v : Nat.Primes × ℕ) :
    2 ≤ positivePrimePowerModulus v :=
  v.1.prop.two_le.trans
    (le_self_pow ((by decide : 1 ≤ 2).trans v.1.prop.two_le) (by omega))

/-- Higher-power companion corrections vanish at a prime. -/
theorem correctionCoefficients_prime (f : ℕ → ℤ) {p : ℕ} (hp : p.Prime) :
    correctionCoefficients f p = 0 := by
  apply correctionCoefficients_eq_zero
  rintro ⟨v, hv⟩
  have hnp : ¬ (correctionModulus v).Prime :=
    Nat.Prime.not_prime_pow (by omega : 2 ≤ v.2 + 2)
  exact hnp (hv ▸ hp)

/-- The existing divisor coefficient is the literal signed increment,
including exponent one and arbitrary signs. -/
theorem additiveDivisorCoefficients_prime_pow {f : ℕ → ℤ}
    (hf : IsArithmeticAdditive f) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    additiveDivisorCoefficients f (p ^ k) = primePowerIncrement f p k := by
  rcases eq_or_lt_of_le hk with rfl | hk'
  · simp [additiveDivisorCoefficients, primePartCoefficients,
      correctionCoefficients_prime _ hp, hp, primePowerIncrement, hf.map_one]
  · have hk2 : 2 ≤ k := by omega
    let v : Nat.Primes × ℕ := (⟨p, hp⟩, k - 2)
    have hv : correctionModulus v = p ^ k := by
      simp [v, correctionModulus, Nat.sub_add_cancel hk2]
    have hcorr (g : ℕ → ℤ) :
        correctionCoefficients g (p ^ k) = primePowerCorrection g p k := by
      rw [← hv, correctionCoefficients_modulus]
      simp [v, Nat.sub_add_cancel hk2]
    have hnp : ¬ (p ^ k).Prime := Nat.Prime.not_prime_pow hk2
    rw [additiveDivisorCoefficients, hcorr, hcorr]
    simp only [primePartCoefficients, if_neg hnp, zero_add,
      primePowerCorrection, primePowerIncrement,
      stronglyAdditiveCompanion_prime f hp,
      stronglyAdditiveCompanion_prime_pow f hp hk,
      stronglyAdditiveCompanion_prime_pow f hp (by omega : 1 ≤ k - 1)]
    ring

/-- Outside positive prime powers the additive divisor coefficients vanish. -/
theorem additiveDivisorCoefficients_eq_zero_of_not_prime_pow
    (f : ℕ → ℤ) {q : ℕ}
    (hq : ¬ ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ q = p ^ k) :
    additiveDivisorCoefficients f q = 0 := by
  have hnp : ¬ q.Prime := by
    intro hp
    exact hq ⟨q, 1, hp, le_rfl, by simp⟩
  have hnc : q ∉ Set.range correctionModulus := by
    rintro ⟨v, rfl⟩
    exact hq ⟨v.1, v.2 + 2, v.1.prop, by omega, rfl⟩
  simp [additiveDivisorCoefficients, primePartCoefficients, hnp,
    correctionCoefficients_eq_zero _ hnc]

/-- There are no coefficient artifacts below the positive-prime-power cutoff. -/
theorem additiveDivisorCoefficients_eq_zero_of_lt_two (f : ℕ → ℤ)
    {q : ℕ} (hq : q < 2) : additiveDivisorCoefficients f q = 0 := by
  apply additiveDivisorCoefficients_eq_zero_of_not_prime_pow
  rintro ⟨p, k, hp, hk, rfl⟩
  have hpk : 2 ≤ p ^ k :=
    hp.two_le.trans
      (le_self_pow ((by decide : 1 ≤ 2).trans hp.two_le) (by omega : k ≠ 0))
  omega

/-- The exact support of the divisor coefficients is the injective image
of the nonzero signed increments. -/
theorem image_primePowerIncrementSupport {f : ℕ → ℤ}
    (hf : IsArithmeticAdditive f) :
    positivePrimePowerModulus '' primePowerIncrementSupport f =
      Function.support (additiveDivisorCoefficients f) := by
  ext q
  constructor
  · rintro ⟨v, hv, rfl⟩
    change additiveDivisorCoefficients f ((v.1 : ℕ) ^ (v.2 + 1)) ≠ 0
    rw [additiveDivisorCoefficients_prime_pow hf v.1.prop (by omega)]
    exact hv
  · intro hq
    have hqne : additiveDivisorCoefficients f q ≠ 0 := hq
    have hex : ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ q = p ^ k := by
      by_contra h
      exact hqne (additiveDivisorCoefficients_eq_zero_of_not_prime_pow f h)
    obtain ⟨p, k, hp, hk, rfl⟩ := hex
    refine ⟨(⟨p, hp⟩, k - 1), ?_, ?_⟩
    · change primePowerIncrement f p (k - 1 + 1) ≠ 0
      rw [Nat.sub_add_cancel hk]
      rwa [additiveDivisorCoefficients_prime_pow hf hp hk] at hqne
    · simp [positivePrimePowerModulus, Nat.sub_add_cancel hk]

/-- Finiteness of the natural-indexed divisor support is exactly finiteness
of the paper's signed prime-power increment support. -/
theorem finite_additiveDivisorCoefficients_support_iff {f : ℕ → ℤ}
    (hf : IsArithmeticAdditive f) :
    (Function.support (additiveDivisorCoefficients f)).Finite ↔
      (primePowerIncrementSupport f).Finite := by
  rw [← image_primePowerIncrementSupport hf]
  exact Set.finite_image_iff positivePrimePowerModulus_injective.injOn

/-- Finite signed divisor support gives absolute reciprocal summability,
without any growth or sign condition. -/
theorem summable_abs_reciprocal_of_finite_support {c : ℕ → ℤ}
    (hc : (Function.support c).Finite) :
    Summable (fun q : ℕ => |(c q : ℝ)| / q) := by
  classical
  apply summable_of_ne_finset_zero (s := hc.toFinset)
  intro q hq
  have hzero : c q = 0 := by
    by_contra hn
    exact hq (hc.mem_toFinset.mpr hn)
  simp [hzero]

/-- Every finitely supported signed Lambert series is a literal rational
number, for any natural base under Lean's total division convention. -/
theorem exists_rat_lambert_of_finite_support (B : ℕ) {c : ℕ → ℤ}
    (hc : (Function.support c).Finite) :
    ∃ a : ℚ, lambert B c = (a : ℝ) := by
  classical
  let a : ℚ := ∑ q ∈ hc.toFinset,
    if 2 ≤ q then (c q : ℚ) / ((B : ℚ) ^ q - 1) else 0
  refine ⟨a, ?_⟩
  have hfin : ∀ q ∉ hc.toFinset, lambertTerm B c q = 0 := by
    intro q hq
    have hzero : c q = 0 := by
      by_contra hn
      exact hq (hc.mem_toFinset.mpr hn)
    simp [lambertTerm, hzero]
  rw [lambert, tsum_eq_sum hfin]
  dsimp [a]
  push_cast
  apply sum_congr rfl
  intro q _
  by_cases hq : 2 ≤ q <;> simp [lambertTerm, hq]

/-- With finite increment support, the actual positive-index additive
series equals its signed Lambert transform, without a growth assumption. -/
theorem additiveSeries_eq_lambert_of_finite_incrementSupport
    {f : ℕ → ℤ} (hf : IsArithmeticAdditive f)
    {B : ℕ} (hB : 2 ≤ B) (hfin : (primePowerIncrementSupport f).Finite) :
    additiveSeries B f = lambert B (additiveDivisorCoefficients f) := by
  have hc := summable_abs_reciprocal_of_finite_support
    ((finite_additiveDivisorCoefficients_support_iff hf).mpr hfin)
  rw [lambert_eq_additiveSeries_divisorSum hB (summable_lambertTerm hB hc).norm]
  apply tsum_congr
  intro n
  rw [lambertDivisorSum_additiveDivisorCoefficients hf (by omega : n + 1 ≠ 0)]

/-- Finite signed prime-power increment support forces rationality of the
actual additive series in every integer base at least two. -/
theorem exists_rat_additiveSeries_of_finite_incrementSupport
    {f : ℕ → ℤ} (hf : IsArithmeticAdditive f)
    {B : ℕ} (hB : 2 ≤ B) (hfin : (primePowerIncrementSupport f).Finite) :
    ∃ a : ℚ, additiveSeries B f = (a : ℝ) := by
  rw [additiveSeries_eq_lambert_of_finite_incrementSupport hf hB hfin]
  exact exists_rat_lambert_of_finite_support B
    ((finite_additiveDivisorCoefficients_support_iff hf).mpr hfin)

end LambertDigits.Averages
end Arithmetic_006

section Arithmetic_007

/-! # The literal prime-power remainder in Theorem

Write `F(n) = sum_{p | n} f(p)` and `e = f - F`, exactly as in the
"Removing prime powers" paragraph. The divisor representation and its
reciprocal summability are supplied by the arithmetic
library. This file only adapts that library to `e` and identifies the
resulting coefficients with the paper's higher prime-power increments.

All identities recovering `e(n)` restrict to positive arguments: the value
of an arithmetic-additive function at zero is deliberately unconstrained.
The final finite-prefix estimate is an application of the existing divisor
mean bound, not a new proof of that bound. No periodic torus approximation
or normality transfer is asserted here.
-/

noncomputable section

open Finset Filter LambertDigits.Averages
open scoped Topology

namespace LambertDigits.Pisot.Geometry

/-- The paper's difference from the strongly additive prime part. -/
def primePowerRemainder (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  f n - stronglyAdditiveCompanion f n

/-- Subtracting the strongly additive prime part preserves arithmetic
additivity on coprime positive arguments. -/
theorem primePowerRemainder_isArithmeticAdditive {f : ℕ → ℤ}
    (hf : IsArithmeticAdditive f) :
    IsArithmeticAdditive (primePowerRemainder f) := by
  intro m n hm hn hcop
  unfold primePowerRemainder
  rw [hf hm hn hcop,
    stronglyAdditiveCompanion_isArithmeticAdditive f hm hn hcop]
  ring

/-- Every prime value of the remainder vanishes. -/
theorem primePowerRemainder_prime (f : ℕ → ℤ) {p : ℕ} (hp : p.Prime) :
    primePowerRemainder f p = 0 := by
  simp only [primePowerRemainder, stronglyAdditiveCompanion_prime f hp, sub_self]

/-- The remainder has the required linear prime-power growth, with constant
`2 * C`, by the existing bound for the strongly additive companion. -/
theorem primePowerRemainder_primePowerBound {f : ℕ → ℤ} {C : ℝ}
    (hC0 : 0 ≤ C) (hC : PrimePowerBound f C) :
    PrimePowerBound (primePowerRemainder f) (2 * C) := by
  intro p j hp hj
  have hF := stronglyAdditiveCompanion_primePowerBound hC0 hC p j hp hj
  change |((f (p ^ j) - stronglyAdditiveCompanion f (p ^ j) : ℤ) : ℝ)| ≤ _
  rw [Int.cast_sub]
  calc
    _ ≤ |(f (p ^ j) : ℝ)| + |(stronglyAdditiveCompanion f (p ^ j) : ℝ)| :=
      abs_sub _ _
    _ ≤ C * j + C * j := add_le_add (hC p j hp hj) hF
    _ = (2 * C) * j := by ring

/-- The existing active-prime reciprocal sequence is literally zero for the
remainder, with no additivity or growth premise needed. -/
theorem activePrimeReciprocals_primePowerRemainder (f : ℕ → ℤ) :
    activePrimeReciprocals (primePowerRemainder f) = fun _ => 0 := by
  funext p
  by_cases hp : p.Prime
  · simp [activePrimeReciprocals, hp, primePowerRemainder_prime f hp]
  · simp [activePrimeReciprocals, hp]

/-- Vanishing prime values discharge the original summable-active-primes premise. -/
theorem summable_activePrimeReciprocals_primePowerRemainder (f : ℕ → ℤ) :
    Summable (activePrimeReciprocals (primePowerRemainder f)) := by
  rw [activePrimeReciprocals_primePowerRemainder]
  exact summable_zero

/-- The actual coefficients supplied by the divisor-representation
theorem, applied to the paper's remainder. -/
def primePowerRemainderCoefficients (f : ℕ → ℤ) : ℕ → ℤ :=
  additiveDivisorCoefficients (primePowerRemainder f)

/-- Reciprocal absolute summability is inherited from the proved general
additive divisor theorem; no new prime-square summability argument occurs. -/
theorem summable_primePowerRemainderCoefficients {f : ℕ → ℤ} {C : ℝ}
    (hC0 : 0 ≤ C) (hC : PrimePowerBound f C) :
    Summable (fun a : ℕ => |(primePowerRemainderCoefficients f a : ℝ)| / a) := by
  exact summable_additiveDivisorCoefficients (by positivity : 0 ≤ 2 * C)
    (primePowerRemainder_primePowerBound hC0 hC)
    (summable_activePrimeReciprocals_primePowerRemainder f)

/-- The existing positive-index divisor representation recovers exactly
`f - F`, rather than a completely additive companion. -/
theorem primePowerRemainder_eq_divisorSum {f : ℕ → ℤ}
    (hf : IsArithmeticAdditive f) {n : ℕ} (hn : n ≠ 0) :
    primePowerRemainder f n =
      lambertDivisorSum (primePowerRemainderCoefficients f) n := by
  exact (lambertDivisorSum_additiveDivisorCoefficients
    (primePowerRemainder_isArithmeticAdditive hf) hn).symm

/-- No coefficient is introduced below the divisor convention's cutoff. -/
theorem primePowerRemainderCoefficients_eq_zero_of_lt_two (f : ℕ → ℤ)
    {a : ℕ} (ha : a < 2) : primePowerRemainderCoefficients f a = 0 :=
  additiveDivisorCoefficients_eq_zero_of_lt_two (primePowerRemainder f) ha

/-- In this remainder, the lower cutoff may be removed: this is the literal
sum over every positive divisor appearing in the paper. -/
theorem primePowerRemainder_eq_sum_divisors {f : ℕ → ℤ}
    (hf : IsArithmeticAdditive f) {n : ℕ} (hn : n ≠ 0) :
    primePowerRemainder f n = ∑ a ∈ n.divisors, primePowerRemainderCoefficients f a := by
  rw [primePowerRemainder_eq_divisorSum hf hn]
  unfold lambertDivisorSum
  apply sum_congr rfl
  intro a _
  by_cases ha : 2 ≤ a
  · simp only [if_pos ha]
  · rw [if_neg ha, primePowerRemainderCoefficients_eq_zero_of_lt_two f (by omega)]

/-- The coefficients vanish at primes, so only higher prime powers remain. -/
theorem primePowerRemainderCoefficients_prime (f : ℕ → ℤ) {p : ℕ}
    (hp : p.Prime) : primePowerRemainderCoefficients f p = 0 := by
  change additiveDivisorCoefficients (primePowerRemainder f) p = 0
  simp only [additiveDivisorCoefficients, primePartCoefficients, if_pos hp,
    correctionCoefficients_prime (stronglyAdditiveCompanion (primePowerRemainder f)) hp,
    correctionCoefficients_prime (primePowerRemainder f) hp,
    primePowerRemainder_prime f hp, add_zero, sub_zero]

/-- The surviving coefficient is the paper's literal signed increment
`f(p^j) - f(p^(j-1))`, with its original sign. -/
theorem primePowerRemainderCoefficients_prime_pow {f : ℕ → ℤ}
    (hf : IsArithmeticAdditive f) {p j : ℕ} (hp : p.Prime) (hj : 2 ≤ j) :
    primePowerRemainderCoefficients f (p ^ j) =
      f (p ^ j) - f (p ^ (j - 1)) := by
  rw [primePowerRemainderCoefficients,
    additiveDivisorCoefficients_prime_pow
      (primePowerRemainder_isArithmeticAdditive hf) hp (by omega : 1 ≤ j)]
  change (f (p ^ j) - stronglyAdditiveCompanion f (p ^ j)) -
    (f (p ^ (j - 1)) - stronglyAdditiveCompanion f (p ^ (j - 1))) = _
  rw [stronglyAdditiveCompanion_prime_pow f hp (by omega : 1 ≤ j),
    stronglyAdditiveCompanion_prime_pow f hp (by omega : 1 ≤ j - 1)]
  ring

/-- There are no coefficients away from prime powers of exponent at least two. -/
theorem primePowerRemainderCoefficients_eq_zero_of_not_higher_prime_power
    (f : ℕ → ℤ) {a : ℕ}
    (ha : ¬ ∃ p j : ℕ, p.Prime ∧ 2 ≤ j ∧ a = p ^ j) :
    primePowerRemainderCoefficients f a = 0 := by
  by_cases hprime : a.Prime
  · exact primePowerRemainderCoefficients_prime f hprime
  · apply additiveDivisorCoefficients_eq_zero_of_not_prime_pow
    rintro ⟨p, j, hp, hj, heq⟩
    have hj2 : 2 ≤ j := by
      by_contra h
      have hj1 : j = 1 := by omega
      apply hprime
      simpa [heq, hj1] using hp
    exact ha ⟨p, j, hp, hj2, heq⟩

/-- The exact finite-prefix discarded-coefficient estimate, by application
of the unchanged divisor mean theorem to the actual remainder coefficients. -/
theorem primePowerRemainder_truncation_mean_bound {f : ℕ → ℤ}
    (hf : IsArithmeticAdditive f) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : PrimePowerBound f C) (Q X : ℕ) :
    ∑ n ∈ Icc 1 X,
      |((primePowerRemainder f n -
        lambertDivisorSum (divisorCoeffTrunc (primePowerRemainderCoefficients f) Q) n : ℤ) : ℝ)|
      ≤ (X : ℝ) * reciprocalCoeffMass
        (divisorCoeffTail (primePowerRemainderCoefficients f) Q) := by
  calc
    _ = ∑ n ∈ Icc 1 X,
      |(lambertDivisorSum (divisorCoeffTail (primePowerRemainderCoefficients f) Q) n : ℝ)| := by
        apply sum_congr rfl
        intro n hn
        have hn0 : n ≠ 0 := by
          have hn1 := (mem_Icc.mp hn).1
          omega
        rw [primePowerRemainder_eq_divisorSum hf hn0, lambertDivisorSum_sub_trunc]
    _ ≤ _ := sum_abs_lambertDivisorSum_le
      (summable_divisorCoeffTail (summable_primePowerRemainderCoefficients hC0 hC) Q) X

/-- The discarded mass in the previous exact estimate tends to zero. -/
theorem tendsto_primePowerRemainder_tailMass {f : ℕ → ℤ} {C : ℝ}
    (hC0 : 0 ≤ C) (hC : PrimePowerBound f C) :
    Tendsto (fun Q : ℕ => reciprocalCoeffMass
      (divisorCoeffTail (primePowerRemainderCoefficients f) Q)) atTop (𝓝 0) :=
  tendsto_reciprocalCoeffMass_tail (summable_primePowerRemainderCoefficients hC0 hC)

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.primePowerRemainder_isArithmeticAdditive
#print axioms LambertDigits.Pisot.Geometry.primePowerRemainder_primePowerBound
#print axioms LambertDigits.Pisot.Geometry.summable_primePowerRemainderCoefficients
#print axioms LambertDigits.Pisot.Geometry.primePowerRemainder_eq_sum_divisors
#print axioms LambertDigits.Pisot.Geometry.primePowerRemainderCoefficients_prime_pow
#print axioms LambertDigits.Pisot.Geometry.primePowerRemainderCoefficients_eq_zero_of_not_higher_prime_power
#print axioms LambertDigits.Pisot.Geometry.primePowerRemainder_truncation_mean_bound
#print axioms LambertDigits.Pisot.Geometry.tendsto_primePowerRemainder_tailMass
end
end Arithmetic_007
