import LambertDigits.Divisors.PeriodicIntegrality
import LambertDigits.Divisors.FieldCircle

/-! # A common field denominator and uniform finite filter means -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- `eq:pisot-trace-filter`: an integer multiple acts linearly
on the completed scalar filter.
-/
theorem periodicTraceFilter_int_mul {β : ℝ} (hβ : IsPisot β)
    (q : ℤ) (u : ℤ → ℤ) (m : ℤ) :
    periodicTraceFilter hβ (fun n => q * u n) m =
      (q : ℝ) * periodicTraceFilter hβ u m := by
  unfold periodicTraceFilter periodicBilateral
  simp only [Int.cast_mul, smul_eq_mul, mul_assoc]
  rw [tsum_mul_left, tsum_mul_left]
  ring

/-- `eq:pisot-trace-filter`: the literal uniform residue mean
uses each canonical representative exactly once.
-/
theorem finiteMean_zmod_val_eq_sum_range (P : ℕ) [NeZero P] (f : ℕ → ℝ) :
    LambertDigits.Thin.finiteMean univ (fun z : ZMod P => f z.val) =
      (∑ m ∈ range P, f m) / (P : ℝ) := by
  rw [LambertDigits.Thin.finiteMean, card_univ, ZMod.card]
  congr 1
  symm
  apply sum_bij (fun (n : ℕ) _ => (n : ZMod P))
  · intro n hn
    exact mem_univ _
  · intro n hn m hm he
    have hh := (ZMod.natCast_eq_natCast_iff' n m P).mp he
    rwa [Nat.mod_eq_of_lt (mem_range.mp hn), Nat.mod_eq_of_lt (mem_range.mp hm)] at hh
  · intro z hz
    exact ⟨z.val, mem_range.mpr z.val_lt, ZMod.natCast_zmod_val z⟩
  · intro n hn
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hn)]

/-- `eq:pisot-trace-filter`: one positive field denominator works
for all genuine periodic approximants. The exact finite period mean is
bounded by the original fractional prefix error with a common constant.
-/
theorem field_periodicTraceFilter_means {β x α : ℝ} (hβ : IsPisot β)
    (u : ℕ → ℤ)
    (hs : HasSum (fun n : ℕ => (u (n+1) : ℝ) / β ^ (n+1)) x)
    (hx : x ∈ IntermediateField.adjoin ℚ ({β} : Set ℝ))
    (hα : 0 < α) (hα1 : α ≤ 1)
    (uR : ℕ → ℤ → ℤ) (period : ℕ → ℕ)
    (hperiod : ∀ R, 0 < period R ∧ Function.Periodic (uR R) (period R : ℤ))
    (t : ℕ → ℝ)
    (hmean : ∀ R N : ℕ,
      (∑ n ∈ Icc 1 N, |((u n - uR R (n : ℤ) : ℤ) : ℝ)| ^ α) ≤ t R * N) :
    ∃ q : ℕ, 0 < q ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ R : ℕ, letI : NeZero (period R) := ⟨(hperiod R).1.ne'⟩
        LambertDigits.Thin.finiteMean univ
        (fun z : ZMod (period R) =>
          ‖((q : ℝ) * periodicTraceFilter hβ (uR R) (z.val : ℤ) : UnitAddCircle)‖)
        ≤ C * t R := by
  obtain ⟨q, hq, hzero⟩ := field_exists_positive_denominator hβ hx
  let C : ℝ := (q : ℝ) ^ α * traceFractionalKernelMass hβ α
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) α)
    (traceFractionalKernelMass_nonneg hβ α)
  refine ⟨q, hq, C, hC, fun R => ?_⟩
  have htR : 0 ≤ t R := by
    have hh := hmean R 1
    simp only [Icc_self, sum_singleton, Nat.cast_one, mul_one] at hh
    exact (Real.rpow_nonneg (abs_nonneg _) α).trans hh
  have hsQ : HasSum (fun n : ℕ => (((q : ℤ) * u (n+1) : ℤ) : ℝ) / β ^ (n+1))
      ((q : ℝ) * x) := by
    refine HasSum.congr_fun (hs.mul_left (q : ℝ)) ?_
    intro n
    simp only [Int.cast_mul, Int.cast_natCast, mul_div_assoc]
  have hpQ : Function.Periodic (fun n => (q : ℤ) * uR R n) (period R : ℤ) :=
    fun n => congrArg (fun z : ℤ => (q : ℤ) * z) ((hperiod R).2 n)
  have hmQ (N : ℕ) :
      (∑ n ∈ Icc 1 N,
        |(((q : ℤ) * u n - (q : ℤ) * uR R (n : ℤ) : ℤ) : ℝ)| ^ α) ≤
          ((q : ℝ) ^ α * t R) * N := by
    have heq (n : ℕ) :
        |(((q : ℤ) * u n - (q : ℤ) * uR R (n : ℤ) : ℤ) : ℝ)| ^ α =
          (q : ℝ) ^ α * |((u n - uR R (n : ℤ) : ℤ) : ℝ)| ^ α := by
      rw [← mul_sub, Int.cast_mul, Int.cast_natCast, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg q), Real.mul_rpow (Nat.cast_nonneg q) (abs_nonneg _)]
    simp_rw [heq]
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (hmean R N)
      (Real.rpow_nonneg (Nat.cast_nonneg q) α)).trans_eq (by ring)
  have hb := periodicTraceFilter_mean_le hβ (fun n => (q : ℤ) * u n) hsQ
    (fun n => (q : ℤ) * uR R n) (hperiod R).1 hpQ hα hα1
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) α) htR) hmQ hzero
  letI : NeZero (period R) := ⟨(hperiod R).1.ne'⟩
  rw [finiteMean_zmod_val_eq_sum_range (period R)
    (fun m => ‖((q : ℝ) * periodicTraceFilter hβ (uR R) (m : ℤ) : UnitAddCircle)‖)]
  simp_rw [periodicTraceFilter_int_mul, Int.cast_natCast] at hb
  simpa only [C, mul_assoc, mul_comm, mul_left_comm] using hb

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.periodicTraceFilter_int_mul
#print axioms LambertDigits.Divisors.finiteMean_zmod_val_eq_sum_range
#print axioms LambertDigits.Divisors.field_periodicTraceFilter_means
