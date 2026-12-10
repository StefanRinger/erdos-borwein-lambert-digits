import LambertDigits.Binary.TruncationBudget
import LambertDigits.Binary.FourierTruncation

/-!
# Actual arithmetic prefix error, uniform in both cutoffs

The finite time/source sums are exchanged before applying the entire
circle orbit bound. Only integers in the literal bad set remain, and its
weighted density is controlled by the already proved D-star second moment.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Binary
open FiniteEncoding

def sourceCutDifference {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k n : ℕ) : ℝ :=
  (c : ℝ) ^ proxySubcell r t n *
    ((typeWeight d (sourceType d (phasePeriod r t) n) : ℝ) -
      (typeWeight (d.cut sites k) (sourceType d (phasePeriod r t) n) : ℝ))

theorem sourceCutDifference_eq_zero {c r t P k n : ℕ}
    (d : GeneralLocalData (c ^ t)) (hn : 0 < n)
    (hS : ∀ p ∈ d.S₀, p ≤ P) (hgood : ¬ badType P k n) :
    sourceCutDifference (r := r) d P.primesLE k n = 0 := by
  have hsub : d.S₀ ⊆ P.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨hS p hp, d.S₀_prime p hp⟩
  rw [sourceCutDifference, typeWeight_cut_source d _ _ _ _ hsub,
    retainedWeight_eq_actual_of_not_bad d hn hS hgood, sub_self, mul_zero]

theorem proxy_difference_identity {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (sites : Finset ℕ) (k n : ℕ) :
    (d.coeff n : ℝ) / ((c ^ r : ℕ) : ℝ) ^ n -
      ((d.cut sites k).coeff n : ℝ) / ((c ^ r : ℕ) : ℝ) ^ n =
      ((c ^ r : ℕ) : ℝ) ^ (-proxyHeight r t n) * sourceCutDifference (r := r) d sites k n := by
  rw [proxy_identity hc d n, proxy_identity hc (d.cut sites k) n, sourceType_cut]
  unfold sourceCutDifference
  ring

/-- The uniform arithmetic estimate before the distant real tail is added. -/
theorem exists_arithmetic_prefix_budget {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (hr : 1 ≤ r) (h : ℤ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (P k N : ℕ), (∀ p ∈ d.S₀, p ≤ P) →
      ∀ M : Finset ℕ,
      (∑ m ∈ M,
        ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((c ^ r : ℕ) : ℝ) ^ m *
          ∑ n ∈ Ioc 0 N, (d.coeff n : ℝ) / ((c ^ r : ℕ) : ℝ) ^ n) -
         LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((c ^ r : ℕ) : ℝ) ^ m *
          ∑ n ∈ Ioc 0 N, ((d.cut P.primesLE k).coeff n : ℝ) /
            ((c ^ r : ℕ) : ℝ) ^ n)‖) ≤
      K * (N : ℝ) * Real.sqrt (dStarMomentConstant d.S₀ * badTypeError P k) := by
  obtain ⟨C, hC, hbudget⟩ := exists_uniform_cut_orbit_budget d hc hr
  let K : ℝ := (2 * Real.pi * |(h : ℝ)|) * C
  have hchar : 0 ≤ 2 * Real.pi * |(h : ℝ)| := by positivity
  have hK : 0 ≤ K := mul_nonneg hchar hC
  refine ⟨K, hK, ?_⟩
  intro P k N hS M
  let w : ℕ → ℝ := sourceCutDifference (r := r) d P.primesLE k
  let budget : ℕ → ℝ := fun n => if badType P k n then K * dStar d.S₀ n else 0
  have hpoint (n : ℕ) (hn : n ∈ Ioc 0 N) :
      Summable (fun j : ℤ => ‖LambertDigits.Digits.Laws.phaseChar
        ((h : ℝ) * (((c ^ r : ℕ) : ℝ) ^ j * w n)) - 1‖) ∧
      (∑' j : ℤ, ‖LambertDigits.Digits.Laws.phaseChar
        ((h : ℝ) * (((c ^ r : ℕ) : ℝ) ^ j * w n)) - 1‖) ≤ budget n := by
    by_cases hbad : badType P k n
    · let ρ : Fin r := ⟨proxySubcell r t n, proxySubcell_lt (by omega) t n⟩
      let T := sourceType d (phasePeriod r t) n
      have hprime : ∀ p ∈ T.1.support, Nat.Prime p :=
        fun p hp => sourceType_support_prime d (phasePeriod r t) n hp
      obtain ⟨hs, hsum⟩ := hbudget P.primesLE k ρ T hprime
      change Summable (circleOrbitNorm (c ^ r) (w n)) at hs
      change (∑' j : ℤ, circleOrbitNorm (c ^ r) (w n) j) ≤ C * typeHeight T at hsum
      have hnorm := Summable.of_nonneg_of_le (fun j : ℤ => norm_nonneg _)
        (fun j => norm_phaseChar_int_mul_sub_one_le_circle h
          (((c ^ r : ℕ) : ℝ) ^ j * w n)) (hs.mul_left (2 * Real.pi * |(h : ℝ)|))
      refine ⟨hnorm, ?_⟩
      calc
        _ ≤ ∑' j : ℤ, (2 * Real.pi * |(h : ℝ)|) * circleOrbitNorm (c ^ r) (w n) j :=
          hnorm.tsum_le_tsum
            (fun j => norm_phaseChar_int_mul_sub_one_le_circle h _) (hs.mul_left _)
        _ = (2 * Real.pi * |(h : ℝ)|) *
            ∑' j : ℤ, circleOrbitNorm (c ^ r) (w n) j := tsum_mul_left
        _ ≤ (2 * Real.pi * |(h : ℝ)|) * (C * typeHeight T) :=
          mul_le_mul_of_nonneg_left hsum hchar
        _ = budget n := by
          dsimp [budget, K]
          rw [if_pos hbad, typeHeight_sourceType]
          ring
    · have hw : w n = 0 := sourceCutDifference_eq_zero d (mem_Ioc.mp hn).1 hS hbad
      simp [hw, LambertDigits.Digits.Laws.phaseChar_zero, budget, hbad]
  have hB : 2 ≤ c ^ r := hc.trans (Nat.le_self_pow (by omega) c)
  have hpre := finite_window_fourier_error_le_budget hB h M (Ioc 0 N)
    (fun n => (d.coeff n : ℝ) / ((c ^ r : ℕ) : ℝ) ^ n)
    (fun n => ((d.cut P.primesLE k).coeff n : ℝ) / ((c ^ r : ℕ) : ℝ) ^ n)
    (proxyHeight r t) w budget (fun n hn => proxy_difference_identity d hc _ k n)
    (fun n hn => (hpoint n hn).1) (fun n hn => (hpoint n hn).2)
  apply hpre.trans
  have hmean := badType_dStar_prefix_mean_le d.S₀ P k N
  have hsum : (∑ n ∈ (Ioc 0 N).filter (badType P k), (dStar d.S₀ n : ℝ)) ≤
      (N : ℝ) * Real.sqrt (dStarMomentConstant d.S₀ * badTypeError P k) := by
    by_cases hN : N = 0
    · simp [hN]
    · have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
      have hm := (div_le_iff₀ hNr).mp hmean
      simpa only [mul_comm] using hm
  calc
    _ = K * ∑ n ∈ (Ioc 0 N).filter (badType P k), (dStar d.S₀ n : ℝ) := by
      simp only [budget, sum_filter, mul_sum, mul_ite, mul_zero]
    _ ≤ K * ((N : ℝ) * Real.sqrt (dStarMomentConstant d.S₀ * badTypeError P k)) :=
      mul_le_mul_of_nonneg_left hsum hK
    _ = _ := by ring

#print axioms sourceCutDifference_eq_zero
#print axioms proxy_difference_identity
#print axioms exists_arithmetic_prefix_budget

end LambertDigits.Binary
