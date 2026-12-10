import LambertDigits.Pisot.Transfer.MultiplicativeNames
import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticCoefficients
import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticProjection
import LambertDigits.Pisot.Transfer.MultiplicativeTruncationWindow
import LambertDigits.Pisot.Transfer.BilateralReadSum

/-! # The modeled bilateral point is the literal arithmetic common cut -/

noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Resonance.Geometry.Converse
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

set_option backward.isDefEq.respectTransparency false

theorem eventually_multiplicative_model_vector_at_arithmetic {a q : ℕ}
    (d : MStarData a) {eta c : ℝ} (heta : 0 < eta) (hc : 0 < c)
    (β : ℝ) (v : Fin q → ℝ) (kernel : ℕ → Fin q → ℝ) :
    ∀ᶠ Y : ℕ in atTop, ∀ s : Fin (frameworkModulus (multiplicativeD Y)),
      ∀ n ∈ apClass (multiplicativeN Y) (frameworkModulus (multiplicativeD Y)) s.val,
      ∀ r : multiplicativeDilation Y,
      multiplicativeModelVector d eta c β v kernel Y s.val
        ((multiplicativeProtocol d eta c Y s.val).encode n)
        (multiplicativeActualCount d eta c Y n) r =
      bilateralTruncatedPoint β d.coeff v kernel (LambertDigits.Arithmetic.Model.coverIndex r.val n)
        (multiplicativeLPrime eta c Y) (multiplicativeH eta c Y) := by
  let C := multiplicativeArithmeticData d eta c (fun _ => 1) (fun _ _ _ _ _ => 0)
  have hS : ∀ᶠ Y in atTop, ∀ p ∈ d.S₀, p ≤ multiplicativeD Y := by
    filter_upwards [multiplicative_d_tendsto.eventually_ge_atTop (d.S₀.sup id)] with Y hD p hp
    exact (le_sup hp).trans hD
  filter_upwards [multiplicative_arithmetic_data_coefficients d eta c
      (fun _ => 1) (fun _ _ _ _ _ => 0), hS,
    ExponentialParameters.D_le_w_eventually,
    eventually_multiplicative_shifts_arithmetic_bounds heta hc]
    with Y hcoeff hS hDw hwindow s n hn r
  have hr : 0 < r.val := by have := (mem_Ioc.mp r.property).1; omega
  have hrD := (mem_Ioc.mp r.property).2
  have hPD : ∀ p ∈ multiplicativePrimes d Y, multiplicativeD Y < p := by
    intro p hp
    rw [multiplicative_primes_eq_reference] at hp
    exact lt_of_le_of_lt hDw ((mem_activePrimeWindow d.P₀ _ p _).mp hp).2.2.1
  have hnt (j : ℤ) (hj : j ∈ multiplicativeReadWindow eta c Y) :
      2 ≤ (n : ℤ) + activeRowsOffset r.val s.val j := by
    have hh := (hwindow s.val (mem_range.mpr s.isLt)
      (multiplicativeReadIndex eta c Y s.val r j).val
      (multiplicativeReadIndex eta c Y s.val r j).property n hn).1
    rwa [multiplicative_read_index_value r hj] at hh
  have hH : multiplicativeH eta c Y < LambertDigits.Arithmetic.Model.coverIndex r.val n := by
    have hj : -(multiplicativeH eta c Y : ℤ) ∈ multiplicativeReadWindow eta c Y := by
      apply mem_Icc.mpr
      constructor
      · rfl
      · have := Int.natCast_nonneg (multiplicativeH eta c Y)
        have := Int.natCast_nonneg (multiplicativeEll Y)
        omega
    have hs := active_rows_offset_source_identity hr hrD (mem_filter.mp hn).2
      (-(multiplicativeH eta c Y : ℤ))
    have hh := hnt _ hj
    have hr0 : (0 : ℤ) < r.val := by exact_mod_cast hr
    have hm : (0 : ℤ) < (LambertDigits.Arithmetic.Model.coverIndex r.val n : ℤ) - multiplicativeH eta c Y := by
      change _ = (r.val : ℤ) * ((LambertDigits.Arithmetic.Model.coverIndex r.val n : ℤ) - _) at hs
      have hp : (0 : ℤ) < (r.val : ℤ) *
          ((LambertDigits.Arithmetic.Model.coverIndex r.val n : ℤ) - multiplicativeH eta c Y) := by
        rw [← hs]
        omega
      exact (mul_pos_iff_of_pos_left hr0).mp hp
    omega
  have hforward :
      (∑ j : ↥(Ioc 0 (multiplicativeLPrime eta c Y)),
        ((a : ℝ) ^ multiplicativeActualCount d eta c Y n
            (multiplicativeForwardIndex eta c Y (multiplicativeSite eta c Y s.val r j)) *
          multiplicativeForwardCoefficient d eta c Y s.val
            ((multiplicativeProtocol d eta c Y s.val).encode n) r j) / β ^ (j : ℕ)) =
        bilateralForwardCut β d.coeff (LambertDigits.Arithmetic.Model.coverIndex r.val n)
          (multiplicativeLPrime eta c Y) := by
    have heach (j : ↥(Ioc 0 (multiplicativeLPrime eta c Y))) :
        (a : ℝ) ^ multiplicativeActualCount d eta c Y n
            (multiplicativeForwardIndex eta c Y (multiplicativeSite eta c Y s.val r j)) *
          multiplicativeForwardCoefficient d eta c Y s.val
            ((multiplicativeProtocol d eta c Y s.val).encode n) r j =
        (d.coeff (LambertDigits.Arithmetic.Model.coverIndex r.val n + j.val) : ℝ) := by
      have hh := hcoeff s.val (mem_range.mpr s.isLt) n hn r j
      have hp := congrFun (multiplicative_forward_projection_actual_count d eta c
        (fun _ => 1) (fun _ _ _ _ _ => 0) Y n) (multiplicativeSite eta c Y s.val r j)
      change multiplicativeActualCount d eta c Y n
        (multiplicativeForwardIndex eta c Y (multiplicativeSite eta c Y s.val r j)) =
        C.counts Y n (C.site Y s.val r j) at hp
      rw [hp]
      exact hh.symm
    simp_rw [heach]
    rw [sum_coe_sort (Ioc 0 (multiplicativeLPrime eta c Y))
      (fun j : ℕ => (d.coeff (LambertDigits.Arithmetic.Model.coverIndex r.val n + j) : ℝ) / β ^ j)]
    unfold bilateralForwardCut
    symm
    apply sum_bij (fun j _ => j + 1)
    · intro j hj
      simp only [mem_range, mem_Ioc] at *
      omega
    · intro j hj k hk h
      omega
    · intro j hj
      refine ⟨j - 1, ?_, ?_⟩ <;> simp only [mem_Ioc, mem_range] at * <;> omega
    · intro j hj
      simp only [Nat.add_assoc]
  have hback : multiplicativeBackwardPoint d eta c Y s.val
      ((multiplicativeProtocol d eta c Y s.val).encode n) kernel
      (multiplicativeActualCount d eta c Y n) r =
      -(∑ j ∈ range (multiplicativeH eta c Y + 1),
        (d.coeff (LambertDigits.Arithmetic.Model.coverIndex r.val n - j) : ℝ) • kernel j) := by
    rw [multiplicative_backward_point_eq_read_sum]
    apply congrArg Neg.neg
    have heach (j : ℤ) (hj : j ∈ Icc (-(multiplicativeH eta c Y : ℤ)) 0) :
        (a : ℝ) ^ multiplicativeActualCount d eta c Y n
          (multiplicativeReadIndex eta c Y s.val r j) *
          multiplicativeSignedCoefficient d eta c Y s.val
            ((multiplicativeProtocol d eta c Y s.val).encode n) r j =
        (d.coeff (activeRowsValue r.val n j).toNat : ℝ) := by
      have hfull : j ∈ multiplicativeReadWindow eta c Y :=
        mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans (by positivity)⟩
      exact (multiplicative_signed_coefficient_identity d eta c Y s.val n hn
        hS hPD r hfull (hnt j hfull)).symm
    simp_rw [sum_congr rfl (fun j hj => congrArg (fun t : ℝ => t • kernel (-j).toNat)
      (heach j hj))]
    apply sum_bij (fun j _ => (-j).toNat)
    · intro j hj
      simp only [mem_Icc, mem_range] at *
      omega
    · intro j hj k hk he
      simp only [mem_Icc] at hj hk
      omega
    · intro j hj
      refine ⟨-(j : ℤ), ?_, ?_⟩
      · simp only [mem_Icc, mem_range] at *
        omega
      · simp
    · intro j hj
      have hind : (activeRowsValue r.val n j).toNat =
          LambertDigits.Arithmetic.Model.coverIndex r.val n - (-j).toNat := by
        change ((LambertDigits.Arithmetic.Model.coverIndex r.val n : ℤ) + j).toNat = _
        have := (mem_Icc.mp hj).2
        omega
      rw [hind]
  rw [bilateralTruncatedPoint_rectangular β d.coeff v kernel hH]
  unfold multiplicativeModelVector
  rw [hforward, hback]
  abel

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.eventually_multiplicative_model_vector_at_arithmetic
