import LambertDigits.MultiValue.Model.Pisot.Names
import LambertDigits.MultiValue.Model.Pisot.ForwardCoefficients
import LambertDigits.MultiValue.Model.Pisot.ForwardProjection
import LambertDigits.Normality.Divergence.Pisot.ScaleBounds
import LambertDigits.Pisot.Transfer.BilateralTruncation

noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant LambertDigits.Pisot.Transfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.MultiValue.Model.Exponential
open scoped Classical BigOperators Topology

namespace LambertDigits.MultiValue.Model.Pisot

set_option backward.isDefEq.respectTransparency false

/-- The modeled point is the literal arithmetic bilateral common cut.
-/
theorem eventually_multiplicative_model_vector_at_arithmetic {rank q : ℕ} {a : Fin rank → ℕ}
    (d : MultiValueData a) 
    (β : ℝ) (v : Fin q → ℝ) (kernel : ℕ → Fin q → ℝ) :
    ∀ᶠ Y : ℕ in atTop, ∀ s : Fin (frameworkModulus (multiplicativeD d Y)),
      ∀ n ∈ apClass (multiplicativeN d Y) (frameworkModulus (multiplicativeD d Y)) s.val,
      ∀ r : multiplicativeDilation d Y,
      multiplicativeModelVector d β v kernel Y s.val
        ((multiplicativeProtocol d Y s.val).encode n)
        (multiplicativeActualCount d Y n) r =
      bilateralTruncatedPoint β d.coeff v kernel (LambertDigits.Arithmetic.Model.coverIndex r.val n)
        (multiplicativeLPrime d Y) (multiplicativeH d Y) := by
  let C := multiplicativeArithmeticData d (fun _ => 1) (fun _ _ _ _ _ => 0)
  have hS : ∀ᶠ Y in atTop, ∀ p ∈ d.S₀, p ≤ multiplicativeD d Y := by
    filter_upwards [(LambertDigits.Normality.Divergence.Exponential.ActiveParameters.D_tendsto d.majorantModel).eventually_ge_atTop (d.S₀.sup id)] with Y hD p hp
    exact (le_sup hp).trans hD
  filter_upwards [multiplicative_arithmetic_data_coefficients d
      (fun _ => 1) (fun _ _ _ _ _ => 0), hS,
    LambertDigits.Normality.Divergence.Exponential.ActiveParameters.D_le_w_eventually d.majorantModel,
    LambertDigits.Normality.Divergence.Pisot.eventually_signed_arithmetic_bounds d.majorantModel]
    with Y hcoeff hS hDw hwindow s n hn r
  have hr : 0 < r.val := by have := (mem_Ioc.mp r.property).1; omega
  have hrD := (mem_Ioc.mp r.property).2
  have hPD : ∀ b, ∀ p ∈ multiplicativeClassPrimes d Y b, multiplicativeD d Y < p := by
    intro b p hp
    rw [multiplicative_class_primes_eq_reference] at hp
    exact lt_of_le_of_lt hDw ((mem_activePrimeWindow (d.P b) _ p _).mp hp).2.2.1
  have hnt (j : ℤ) (hj : j ∈ multiplicativeReadWindow d Y) :
      2 ≤ (n : ℤ) + activeRowsOffset r.val s.val j := by
    have hh := (hwindow s.val (mem_range.mpr s.isLt)
      (multiplicativeReadIndex d Y s.val r j).val
      (multiplicativeReadIndex d Y s.val r j).property n hn).1
    rwa [multiplicative_read_index_value d r hj] at hh
  have hH : multiplicativeH d Y < LambertDigits.Arithmetic.Model.coverIndex r.val n := by
    have hj : -(multiplicativeH d Y : ℤ) ∈ multiplicativeReadWindow d Y := by
      apply mem_Icc.mpr
      constructor
      · rfl
      · have := Int.natCast_nonneg (multiplicativeH d Y)
        have := Int.natCast_nonneg (multiplicativeEll d Y)
        omega
    have hs := active_rows_offset_source_identity hr hrD (mem_filter.mp hn).2
      (-(multiplicativeH d Y : ℤ))
    have hh := hnt _ hj
    have hr0 : (0 : ℤ) < r.val := by exact_mod_cast hr
    have hm : (0 : ℤ) < (LambertDigits.Arithmetic.Model.coverIndex r.val n : ℤ) - multiplicativeH d Y := by
      change _ = (r.val : ℤ) * ((LambertDigits.Arithmetic.Model.coverIndex r.val n : ℤ) - _) at hs
      have hp : (0 : ℤ) < (r.val : ℤ) *
          ((LambertDigits.Arithmetic.Model.coverIndex r.val n : ℤ) - multiplicativeH d Y) := by
        rw [← hs]
        omega
      exact (mul_pos_iff_of_pos_left hr0).mp hp
    omega
  have hforward :
      (∑ j : ↥(Ioc 0 (multiplicativeLPrime d Y)),
        ((∏ b : Fin rank, (a b : ℝ) ^ multiplicativeActualCount d Y n
            (multiplicativeForwardIndex d Y (multiplicativeSite d Y s.val r j), b)) *
          multiplicativeForwardCoefficient d Y s.val
            ((multiplicativeProtocol d Y s.val).encode n) r j) / β ^ (j : ℕ)) =
        bilateralForwardCut β d.coeff (LambertDigits.Arithmetic.Model.coverIndex r.val n)
          (multiplicativeLPrime d Y) := by
    have heach (j : ↥(Ioc 0 (multiplicativeLPrime d Y))) :
        (∏ b : Fin rank, (a b : ℝ) ^ multiplicativeActualCount d Y n
            (multiplicativeForwardIndex d Y (multiplicativeSite d Y s.val r j), b)) *
          multiplicativeForwardCoefficient d Y s.val
            ((multiplicativeProtocol d Y s.val).encode n) r j =
        (d.coeff (LambertDigits.Arithmetic.Model.coverIndex r.val n + j.val) : ℝ) := by
      have hh := hcoeff s.val (mem_range.mpr s.isLt) n hn r j
      have hp (b : Fin rank) := congrFun (multiplicative_forward_projection_actual_count d
        (fun _ => 1) (fun _ _ _ _ _ => 0) Y n) (multiplicativeSite d Y s.val r j, b)
      have hp' (b : Fin rank) : multiplicativeActualCount d Y n
          (multiplicativeForwardIndex d Y (multiplicativeSite d Y s.val r j), b) =
          C.counts Y n (C.site Y s.val r j, b) := hp b
      simp_rw [hp']
      exact hh.symm
    simp_rw [heach]
    rw [sum_coe_sort (Ioc 0 (multiplicativeLPrime d Y))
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
  have hback : multiplicativeBackwardPoint d Y s.val
      ((multiplicativeProtocol d Y s.val).encode n) kernel
      (multiplicativeActualCount d Y n) r =
      -(∑ j ∈ range (multiplicativeH d Y + 1),
        (d.coeff (LambertDigits.Arithmetic.Model.coverIndex r.val n - j) : ℝ) • kernel j) := by
    rw [multiplicative_backward_point_eq_read_sum]
    apply congrArg Neg.neg
    have heach (j : ℤ) (hj : j ∈ Icc (-(multiplicativeH d Y : ℤ)) 0) :
        (∏ b : Fin rank, (a b : ℝ) ^ multiplicativeActualCount d Y n
          (multiplicativeReadIndex d Y s.val r j, b)) *
          multiplicativeSignedCoefficient d Y s.val
            ((multiplicativeProtocol d Y s.val).encode n) r j =
        (d.coeff (activeRowsValue r.val n j).toNat : ℝ) := by
      have hfull : j ∈ multiplicativeReadWindow d Y :=
        mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans (by positivity)⟩
      exact (multiplicative_signed_coefficient_identity d Y s.val n hn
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

end LambertDigits.MultiValue.Model.Pisot

#print axioms LambertDigits.MultiValue.Model.Pisot.eventually_multiplicative_model_vector_at_arithmetic
