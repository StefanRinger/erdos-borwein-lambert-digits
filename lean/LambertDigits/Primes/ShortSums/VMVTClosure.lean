import LambertDigits.Primes.ShortSums.VMVTPrimeStep

/-! The concrete conditioning contract implies the required VMVT. -/
noncomputable section
namespace LambertDigits.Primes.ShortSums

/-- The uniform classical induction, conditional only on the explicit
combinatorial recurrence. Every numerical and small-scale step is discharged. -/
theorem vmvt_iteration_of_recursion (hrec : classicalMomentRecursion) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ k r N : ℕ, 2 ≤ k → 1 ≤ r → r ≤ 10 * k → 1 ≤ N →
      (vinogradovCount (r * k) k N : ℝ) ≤
        (k : ℝ) ^ (A * r * k ^ 2) * (N : ℝ) ^ vmvtExponent k r := by
  obtain ⟨C, hC, hstep⟩ := hrec
  let A := C + 16
  have hA8 : 8 ≤ A := by dsimp [A]; omega
  have hCA : C ≤ A := by dsimp [A]; omega
  refine ⟨A, by omega, ?_⟩
  intro k r
  induction r with
  | zero => intro N hk hr; omega
  | succ r ih =>
    intro N hk hr hrhi hN
    by_cases hr0 : r = 0
    · subst r
      simpa only [Nat.succ_eq_add_one, zero_add, one_mul, mul_one] using
        vmvt_base_bound (A := A) (N := N) (by omega) hk
    have hr1 : 1 ≤ r := by omega
    by_cases hsmall : (N : ℝ) ≤ (k : ℝ) ^ (C * k)
    · exact vmvt_small_bound hk hr hN hCA hsmall
    have hlarge := lt_of_not_ge hsmall
    rcases hstep k (r + 1) N hk (by omega) hrhi hlarge with hcollision | hprime
    · exact vmvt_collision_bound (by omega) hk hr hN hcollision
    obtain ⟨p, hp, hkp, _, hpupper, hpstep⟩ := hprime
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hNthreshold : (k : ℝ) ^ (16 * k) ≤ N :=
      (pow_le_pow_right₀ hkR (Nat.mul_le_mul_right k hC)).trans hlarge.le
    apply vmvt_prime_branch_bound hA8 hk hr1 (by omega) hNthreshold hp.one_le hpupper
    · simpa only [Nat.add_sub_cancel] using hpstep
    · exact ih (N / p + 1) hk hr1 (by omega) (Nat.succ_le_succ (Nat.zero_le (N / p)))

/-- The global contract used by the exponential-sum route follows from
the explicit recurrence; no uncontrolled constant depending on k remains. -/
theorem vinogradov_mean_of_recursion (hrec : classicalMomentRecursion) :
    vinogradovMean := by
  obtain ⟨A, hA, hbound⟩ := vmvt_iteration_of_recursion hrec
  refine ⟨10 * (A : ℝ), by exact_mod_cast (show 0 < 10 * A by omega), ?_⟩
  intro k N hk hN
  have hb := hbound k (10 * k) N hk (by omega) le_rfl hN
  have he : vmvtExponent k (10 * k) ≤
      20 * (k : ℝ) ^ (2 : ℕ) - (k : ℝ) * ((k : ℝ) + 1) / 2 +
        (k : ℝ) ^ (2 : ℕ) / 1000 := by
    have hd := vmvtDefect_ten_mul_le hk
    unfold vmvtExponent
    push_cast
    nlinarith
  have hcoef : (k : ℝ) ^ (A * (10 * k) * k ^ 2) =
      (k : ℝ) ^ ((10 * (A : ℝ)) * (k : ℝ) ^ (3 : ℕ)) := by
    rw [← Real.rpow_natCast (k : ℝ) (A * (10 * k) * k ^ 2)]
    congr 1
    push_cast
    ring
  have harg : 10 * k * k = 10 * k ^ 2 := by ring
  rw [harg, hcoef] at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) he)
    (Real.rpow_nonneg (by positivity) _)

#print axioms vmvt_iteration_of_recursion
#print axioms vinogradov_mean_of_recursion
end LambertDigits.Primes.ShortSums
