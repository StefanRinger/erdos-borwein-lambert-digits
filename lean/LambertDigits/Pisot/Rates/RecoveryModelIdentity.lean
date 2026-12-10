import LambertDigits.Pisot.Rates.EffectiveModelAtMass
import LambertDigits.Pisot.Rates.EffectiveSourceBounds
import LambertDigits.Rates.Pisot.Arithmetic.NamesArithmetic

/-! # Exact reconstruction identities at the explicit signed mass

The existing finite arithmetic identity is exposed at the numeric
threshold used in `thm:rate-pisot`.
-/

noncomputable section
open Finset Real LambertDigits.Normality.Divergence LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot.Arithmetic
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant LambertDigits.Pisot.Transfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence.Exponential
open scoped Classical
namespace LambertDigits.Pisot.Rates
set_option backward.isDefEq.respectTransparency false

/-- The actual forward coefficient identity at every certified scale. -/
theorem multiplicative_coefficients_of_mass {a : ℕ} (d : MStarDataDiv a) (padding : ℝ)
    (theta : ℕ→ℝ) (pivot : multiplicativePivotSelection d padding)
    (Y : ℕ) (hmass : signedArithmeticMassThreshold d padding≤lambda d Y)
    (s : ℕ) (_hs : s∈range (frameworkModulus (multiplicativeD d padding Y)))
    (n : ℕ) (hn : n∈apClass (multiplicativeN d padding Y)
      (frameworkModulus (multiplicativeD d padding Y)) s)
    (r : multiplicativeDilation d padding Y) (j : ↥(Ioc 0 (multiplicativeLPrime d padding Y))) :
    (d.coeff (LambertDigits.Arithmetic.Model.coverIndex r.val n+j.val):ℝ)=
      (a:ℝ)^(multiplicativeArithmeticData d padding theta pivot).counts Y n
        ((multiplicativeArithmeticData d padding theta pivot).site Y s r j)*
      multiplicativeForwardCoefficient d padding Y s
        ((multiplicativeProtocol d padding Y s).encode n) r j := by
  let C := multiplicativeArithmeticData d padding theta pivot
  have ha := signed_arithmetic_old_tests d padding Y hmass
  have hSY := LambertDigits.Rates.Effective.exceptional_primes_le_dilation d 2 Y ha
  have hw := LambertDigits.Rates.Effective.dilation_le_small_cutoff d 2 Y ha
  have hfour := four_modulus_le_sample_of_mass d padding Y hmass
  have hQ := Q_pos d Y
  have hN' : 2≤multiplicativeN d padding Y := by change 2≤N d Y; omega
  have hDw : C.D Y≤C.w Y := hw
  have hrQ : (r:ℕ)∣C.Q Y := by
    change (r:ℕ)∣frameworkModulus (multiplicativeD d padding Y)
    rw [framework_modulus_eq_dilation_crt_modulus]
    exact dvd_dilationCRTModulus (C.dilation_pos r) (mem_Ioc.mp r.property).2
  have hh := C.coeff_eq_count_mul_paperRest Y s n r j hSY hDw hrQ hn
  have hc := multiplicative_forward_coefficient_at_source d padding Y s n hN' hn r j
  change (d.coeff (ceilIndex (r:ℕ) n+(j:ℕ)):ℝ)=
    (a:ℝ)^C.counts Y n (C.site Y s r j)*multiplicativeForwardCoefficient d padding Y s
      ((multiplicativeProtocol d padding Y s).encode n) r j
  rw [hc]
  have hpr : C.primes Y=multiplicativePrimes d padding Y :=
    multiplicative_arithmetic_data_primes d padding theta pivot Y
  rw [hpr] at hh
  exact hh

/-- The modeled point is the literal retained bilateral cut, with
all scale requirements discharged by the explicit mass threshold. -/
theorem model_vector_at_arithmetic_of_mass {a q : ℕ}
    (d : MStarDataDiv a) {padding : ℝ} (hpadding : 0≤padding)
    (β : ℝ) (v : Fin q→ℝ) (kernel : ℕ→Fin q→ℝ)
    (Y : ℕ) (hmass : signedArithmeticMassThreshold d padding≤lambda d Y)
    (s : Fin (frameworkModulus (multiplicativeD d padding Y)))
    (n : ℕ) (hn : n∈apClass (multiplicativeN d padding Y)
      (frameworkModulus (multiplicativeD d padding Y)) s.val)
    (r : multiplicativeDilation d padding Y) :
    multiplicativeModelVector d padding β v kernel Y s.val
      ((multiplicativeProtocol d padding Y s.val).encode n)
      (multiplicativeActualCount d padding Y n) r=
      bilateralTruncatedPoint β d.coeff v kernel (LambertDigits.Arithmetic.Model.coverIndex r.val n)
        (multiplicativeLPrime d padding Y) (multiplicativeH d padding Y) := by
  let C := multiplicativeArithmeticData d padding (fun _=>1) (fun _ _ _ _ _=>0)
  have ha := signed_arithmetic_old_tests d padding Y hmass
  have hS := LambertDigits.Rates.Effective.exceptional_primes_le_dilation d 2 Y ha
  have hDw := LambertDigits.Rates.Effective.dilation_le_small_cutoff d 2 Y ha
  have hwindow := signed_arithmetic_bounds_of_mass d hpadding Y hmass
  have hcoeff := multiplicative_coefficients_of_mass d padding (fun _=>1) (fun _ _ _ _ _=>0) Y hmass
  have hr : 0 < r.val := by have := (mem_Ioc.mp r.property).1; omega
  have hrD := (mem_Ioc.mp r.property).2
  have hPD : ∀ p ∈ multiplicativePrimes d padding Y, multiplicativeD d padding Y < p := by
    intro p hp
    change p ∈ LambertDigits.Resonance.ZeroBlocks.activePrimeWindow d.P₀ (LambertDigits.Rates.Arithmetic.w d Y) (LambertDigits.Rates.Arithmetic.z d Y) at hp
    exact lt_of_le_of_lt hDw ((mem_activePrimeWindow d.P₀ _ p _).mp hp).2.2.1
  have hnt (j : ℤ) (hj : j ∈ multiplicativeReadWindow d padding Y) :
      2 ≤ (n : ℤ) + activeRowsOffset r.val s.val j := by
    have hh := (hwindow s.val (multiplicativeReadIndex d padding Y s.val r j).val
      (multiplicativeReadIndex d padding Y s.val r j).property n hn).1
    rwa [multiplicative_read_index_value d padding r hj] at hh
  have hH : multiplicativeH d padding Y < LambertDigits.Arithmetic.Model.coverIndex r.val n := by
    have hj : -(multiplicativeH d padding Y : ℤ) ∈ multiplicativeReadWindow d padding Y := by
      apply mem_Icc.mpr
      constructor
      · rfl
      · have := Int.natCast_nonneg (multiplicativeH d padding Y)
        have := Int.natCast_nonneg (multiplicativeEll d padding Y)
        omega
    have hs := active_rows_offset_source_identity hr hrD (mem_filter.mp hn).2
      (-(multiplicativeH d padding Y : ℤ))
    have hh := hnt _ hj
    have hr0 : (0 : ℤ) < r.val := by exact_mod_cast hr
    have hm : (0 : ℤ) < (LambertDigits.Arithmetic.Model.coverIndex r.val n : ℤ) - multiplicativeH d padding Y := by
      change _ = (r.val : ℤ) * ((LambertDigits.Arithmetic.Model.coverIndex r.val n : ℤ) - _) at hs
      have hp : (0 : ℤ) < (r.val : ℤ) *
          ((LambertDigits.Arithmetic.Model.coverIndex r.val n : ℤ) - multiplicativeH d padding Y) := by
        rw [← hs]
        omega
      exact (mul_pos_iff_of_pos_left hr0).mp hp
    omega
  have hforward :
      (∑ j : ↥(Ioc 0 (multiplicativeLPrime d padding Y)),
        ((a : ℝ) ^ multiplicativeActualCount d padding Y n
            (multiplicativeForwardIndex d padding Y (multiplicativeSite d padding Y s.val r j)) *
          multiplicativeForwardCoefficient d padding Y s.val
            ((multiplicativeProtocol d padding Y s.val).encode n) r j) / β ^ (j : ℕ)) =
        bilateralForwardCut β d.coeff (LambertDigits.Arithmetic.Model.coverIndex r.val n)
          (multiplicativeLPrime d padding Y) := by
    have heach (j : ↥(Ioc 0 (multiplicativeLPrime d padding Y))) :
        (a : ℝ) ^ multiplicativeActualCount d padding Y n
            (multiplicativeForwardIndex d padding Y (multiplicativeSite d padding Y s.val r j)) *
          multiplicativeForwardCoefficient d padding Y s.val
            ((multiplicativeProtocol d padding Y s.val).encode n) r j =
        (d.coeff (LambertDigits.Arithmetic.Model.coverIndex r.val n + j.val) : ℝ) := by
      have hh := hcoeff s.val (mem_range.mpr s.isLt) n hn r j
      have hp := congrFun (multiplicative_forward_projection_actual_count d padding
        (fun _ => 1) (fun _ _ _ _ _ => 0) Y n) (multiplicativeSite d padding Y s.val r j)
      change multiplicativeActualCount d padding Y n
        (multiplicativeForwardIndex d padding Y (multiplicativeSite d padding Y s.val r j)) =
        C.counts Y n (C.site Y s.val r j) at hp
      rw [hp]
      exact hh.symm
    simp_rw [heach]
    rw [sum_coe_sort (Ioc 0 (multiplicativeLPrime d padding Y))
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
  have hback : multiplicativeBackwardPoint d padding Y s.val
      ((multiplicativeProtocol d padding Y s.val).encode n) kernel
      (multiplicativeActualCount d padding Y n) r =
      -(∑ j ∈ range (multiplicativeH d padding Y + 1),
        (d.coeff (LambertDigits.Arithmetic.Model.coverIndex r.val n - j) : ℝ) • kernel j) := by
    rw [multiplicative_backward_point_eq_read_sum]
    apply congrArg Neg.neg
    have heach (j : ℤ) (hj : j ∈ Icc (-(multiplicativeH d padding Y : ℤ)) 0) :
        (a : ℝ) ^ multiplicativeActualCount d padding Y n
          (multiplicativeReadIndex d padding Y s.val r j) *
          multiplicativeSignedCoefficient d padding Y s.val
            ((multiplicativeProtocol d padding Y s.val).encode n) r j =
        (d.coeff (activeRowsValue r.val n j).toNat : ℝ) := by
      have hfull : j ∈ multiplicativeReadWindow d padding Y :=
        mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans (by positivity)⟩
      exact (multiplicative_signed_coefficient_identity d padding Y s.val n hn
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

#print axioms multiplicative_coefficients_of_mass
#print axioms model_vector_at_arithmetic_of_mass
end LambertDigits.Pisot.Rates
