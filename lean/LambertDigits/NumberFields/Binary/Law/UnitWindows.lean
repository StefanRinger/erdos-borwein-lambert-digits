import LambertDigits.NumberFields.Binary.Law.UnitSums
import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison
import LambertDigits.NumberFields.Binary.Law.UnitSums
import LambertDigits.NumberFields.Galois.WeightedWindow
import LambertDigits.NumberFields.Binary.Law.SeriesTerms
import LambertDigits.NumberFields.Galois.SeriesRemainderAdapter
import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfacePairFibers

/-! # Window error of the actual series with unbounded U-marks

The source height is r*n-E(n). The L¹ prefix bound from Lemma
replaces a uniform bound on the individual U(n).
-/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset LambertDigits.Binary
open scoped BigOperators Classical
namespace LambertDigits.NumberFields.Binary.Law

/-- the original conditional pair interface.
-/
theorem sum_norm_sub_le_via {α : Type*} (S : Finset α) (a b w : α → ℂ)
    {T V : ℝ} (hT : ∀ i ∈ S, ‖a i - b i‖ ≤ T)
    (hV : (∑ i ∈ S, ‖b i - w i‖) ≤ V) :
    (∑ i ∈ S, ‖a i - w i‖) ≤ (S.card : ℝ) * T + V := by
  calc
    _ ≤ ∑ i ∈ S, (T + ‖b i - w i‖) :=
      sum_le_sum (fun i hi => (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add (hT i hi) le_rfl))
    _ = (S.card : ℝ) * T + ∑ i ∈ S, ‖b i - w i‖ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add le_rfl hV

namespace PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- the original conditional pair interface.
-/
theorem scaled_prefix_eq_physical (r m N : ℕ) :
    ((c ^ r : ℕ) : ℝ) ^ m *
        (∑ n ∈ Ioc 0 N, (d.factors.coeff n : ℝ) / ((c ^ r : ℕ) : ℝ) ^ n) =
      ∑ n ∈ Ioc 0 N, (c : ℝ) ^
        (((r * m : ℕ) : ℤ) - PartiallyActiveField.physicalHeight d r n) *
          (d.unitMark n : ℝ) := by
  have hc : (c : ℝ) ≠ 0 := by
    exact_mod_cast (by have := d.two_le_c; omega : c ≠ 0)
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  rw [d.coeff_term_height]
  have hp : ((c ^ r : ℕ) : ℝ) ^ m = (c : ℝ) ^ ((r * m : ℕ) : ℤ) := by
    simp only [Nat.cast_pow, zpow_natCast, pow_mul]
  rw [hp]
  calc
    _ = ((c : ℝ) ^ ((r * m : ℕ) : ℤ) *
        (c : ℝ) ^ ((d.exponent n : ℤ) - ((r * n : ℕ) : ℤ))) *
          (d.unitMark n : ℝ) := by ring
    _ = _ := by
      rw [← zpow_add₀ hc]
      congr 2
      simp only [PartiallyActiveField.physicalHeight, Nat.cast_mul]
      ring

/-- the original conditional pair interface.
-/
theorem physical_fourier_finite_window_error_le
    (r : ℕ) (hr : 0 < r) (A : ℝ) (hA : 0 ≤ A)
    (hweight : ∀ N : ℕ, (∑ n ∈ Ioc 0 N, |(d.unitMark n : ℝ)|) ≤ A * N)
    (J : ℕ) (h : ℤ) (N : ℕ) (M : Finset ℕ)
    (hM : ∀ m ∈ M, 2 * m ≤ N) :
    (∑ m ∈ M,
      ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((c ^ r : ℕ) : ℝ) ^ m *
          LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff) -
        LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * proxyWindowPrefix c (Ioc 0 N)
          (PartiallyActiveField.physicalHeight d r) (fun n => (d.unitMark n : ℝ))
            J (r * m))‖) ≤
      (2 * Real.pi * |(h : ℝ)|) * A * N * ((c : ℝ)⁻¹) ^ J +
        (M.card : ℝ) * ((2 * Real.pi * |(h : ℝ)|) *
          polynomialSqrtTail ((c ^ r : ℕ) : ℝ)
            (∏ p ∈ d.factors.S₀, d.factors.C p) ⌈d.factors.K⌉₊ N) := by
  let F : ℝ := 2 * Real.pi * |(h : ℝ)|
  let C : ℝ := ∏ p ∈ d.factors.S₀, d.factors.C p
  let T := polynomialSqrtTail ((c ^ r : ℕ) : ℝ) C ⌈d.factors.K⌉₊ N
  have hB : 2 ≤ c ^ r := d.two_le_c.trans (Nat.le_self_pow hr.ne' c)
  have hC : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 1).trans
    (one_le_prod₀ (fun p hp => d.factors.one_le_C p hp))
  have hnear := proxyWindow_fourier_weighted_window_le d.two_le_c
    (M.image (fun m => r * m)) (Ioc 0 N) (PartiallyActiveField.physicalHeight d r)
    (fun n => (d.unitMark n : ℝ))
    (b := 0) (fun n _ => ⟨d.unitMark n, by simp only [pow_zero, one_mul]⟩)
    J (Nat.zero_le J) h
  rw [sum_image (fun a _ b _ he => Nat.eq_of_mul_eq_mul_left hr he)] at hnear
  have hnear' : (∑ m ∈ M,
      ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((c ^ r : ℕ) : ℝ) ^ m *
          ∑ n ∈ Ioc 0 N, (d.factors.coeff n : ℝ) / ((c ^ r : ℕ) : ℝ) ^ n) -
        LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * proxyWindowPrefix c (Ioc 0 N)
          (PartiallyActiveField.physicalHeight d r) (fun n => (d.unitMark n : ℝ))
            J (r * m))‖) ≤ F * A * N * ((c : ℝ)⁻¹) ^ J := by
    simp_rw [mul_assoc (h : ℝ), d.scaled_prefix_eq_physical] 
    apply hnear.trans
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hweight N)
        (show (0 : ℝ) ≤ 2 * Real.pi * |(h : ℝ)| by positivity))
      (by positivity : 0 ≤ ((c : ℝ)⁻¹) ^ J)
    convert hh using 1 <;> dsimp [F] <;> ring
  have hfar (m : ℕ) (hm : m ∈ M) :=
    series_phase_prefix_error_le hB hC ⌈d.factors.K⌉₊ d.factors.coeff
      (d.factors.summable_seriesTerms hB)
      (fun n hn => d.factors.polynomial_bound hn) h m N (hM m hm)
  have hh := sum_norm_sub_le_via M _ _ _ hfar hnear'
  exact hh.trans_eq (by dsimp [F, T, C]; ring)

/-- the original conditional pair interface.
-/
theorem exists_physical_fourier_finite_window_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ (r : ℕ), 0 < r → ∀ (J : ℕ) (h : ℤ)
      (N : ℕ) (M : Finset ℕ), (∀ m ∈ M, 2 * m ≤ N) →
      (∑ m ∈ M,
        ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((c ^ r : ℕ) : ℝ) ^ m *
            LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff) -
          LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * proxyWindowPrefix c (Ioc 0 N)
            (PartiallyActiveField.physicalHeight d r) (fun n => (d.unitMark n : ℝ))
              J (r * m))‖) ≤
        (2 * Real.pi * |(h : ℝ)|) * A * N * ((c : ℝ)⁻¹) ^ J +
          (M.card : ℝ) * ((2 * Real.pi * |(h : ℝ)|) *
            polynomialSqrtTail ((c ^ r : ℕ) : ℝ)
              (∏ p ∈ d.factors.S₀, d.factors.C p) ⌈d.factors.K⌉₊ N) := by
  obtain ⟨A, hA, hweight⟩ := d.exists_unitMark_linear_prefix
  exact ⟨A, hA, fun r hr J h N M hM =>
    d.physical_fourier_finite_window_error_le r hr A hA.le hweight J h N M hM⟩

end PartiallyActiveData
end LambertDigits.NumberFields.Binary.Law
