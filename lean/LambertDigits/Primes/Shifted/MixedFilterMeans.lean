import LambertDigits.Divisors.PatternIntegrality

/-! # One trace denominator for a sum of two divisor kernels

Field membership is imposed only on the combined value. Neither
summand is assumed to belong to the Pisot field.
-/

noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Divisors
open scoped Classical BigOperators Topology
namespace LambertDigits.Primes.Shifted
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- Fractional triangle inequality for two real summands. -/
theorem abs_add_rpow_le {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (x y : ℝ) :
    |x+y|^α ≤ |x|^α+|y|^α :=
  (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le x y) hα).trans
    (Real.rpow_add_le_add_rpow (abs_nonneg x) (abs_nonneg y) hα hα1)

/-- Completed trace filters add for actual bounded integer inputs. -/
theorem periodicTraceFilter_add {β : ℝ} (hβ : IsPisot β)
    (u v : ℤ → ℤ) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hu : ∀ n, |(u n : ℝ)| ≤ C) (hv : ∀ n, |(v n : ℝ)| ≤ D) (m : ℤ) :
    periodicTraceFilter hβ (fun n=>u n+v n) m =
      periodicTraceFilter hβ u m+periodicTraceFilter hβ v m := by
  have huv (n : ℤ) : |((u n+v n : ℤ) : ℝ)| ≤ C+D := by
    rw [Int.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (hu n) (hv n))
  rw [periodicTraceFilter_eq_tsum hβ _ (add_nonneg hC hD) huv,
    periodicTraceFilter_eq_tsum hβ u hC hu,
    periodicTraceFilter_eq_tsum hβ v hD hv]
  simp_rw [Int.cast_add, mul_add]
  exact (periodicTraceFilter_summable hβ u hC hu m).tsum_add
    (periodicTraceFilter_summable hβ v hD hv m)

/-- Completed trace filters add for any two integer sequences with a
common positive period. -/
theorem periodicTraceFilter_add_periodic {β : ℝ} (hβ : IsPisot β)
    (u v : ℤ → ℤ) {P : ℕ} (hP : 0 < P)
    (hu : Function.Periodic u (P : ℤ)) (hv : Function.Periodic v (P : ℤ)) (m : ℤ) :
    periodicTraceFilter hβ (fun n=>u n+v n) m =
      periodicTraceFilter hβ u m+periodicTraceFilter hβ v m := by
  obtain ⟨C,hC,hCu⟩ := LambertDigits.Normality.Divergence.Converse.periodic_integer_bounded u hP hu
  obtain ⟨D,hD,hDv⟩ := LambertDigits.Normality.Divergence.Converse.periodic_integer_bounded v hP hv
  exact periodicTraceFilter_add hβ u v hC.le hD.le hCu hDv m

/-- Bounded twists of a genuine moment divisor sum have their actual
positive-index power-series sum. -/
theorem twisted_moment_hasSum {β α : ℝ} (hβ : IsPisot β)
    {c : ℕ → ℤ} (hα : 0 < α) (hc : HasLargeDivisorMoment c α)
    (χ : ℤ → ℤ) (hχ : ∀ n, |(χ n : ℝ)| ≤ 1) :
    HasSum (fun n : ℕ => ((χ ((n+1 : ℕ) : ℤ)*fullDivisorSum c (n+1) : ℤ) : ℝ)/β^(n+1))
      (betaSeries β (fun n : ℕ=>χ (n : ℤ)*fullDivisorSum c n)) := by
  obtain ⟨B,hB,e,hbound⟩ := divisor_polynomial_bound hα hc
  have hpoly (n : ℕ) (hn : 0<n) :
      |((χ (n : ℤ)*fullDivisorSum c n : ℤ) : ℝ)| ≤ B*(n : ℝ)^e := by
    rw [Int.cast_mul, abs_mul]
    exact (mul_le_mul (hχ n) (hbound n hn) (abs_nonneg _) (by norm_num)).trans_eq
      (one_mul _)
  exact LambertDigits.Normality.Divergence.hasSum_betaSeries_of_polynomial_bound
    (β := β) (C := B) (e := e) (u := fun n : ℕ=>χ (n : ℤ)*fullDivisorSum c n) hβ.1 hpoly

/-- The combined finite cutoff error retains the sum of the two
whole-tail controls. -/
theorem two_twisted_cutoff_mean {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (c e : ℕ → ℤ) (χ ψ : ℤ → ℤ)
    (hχ : ∀ n, |(χ n : ℝ)| ≤ 1) (hψ : ∀ n, |(ψ n : ℝ)| ≤ 1)
    (t u : ℕ → ℝ)
    (ht : ∀ R N, (∑ n ∈ Icc 1 N, positiveDivisorTail c R n^α) ≤ t R*N)
    (hu : ∀ R N, (∑ n ∈ Icc 1 N, positiveDivisorTail e R n^α) ≤ u R*N)
    (R N : ℕ) :
    (∑ n ∈ Icc 1 N,
      |((χ (n : ℤ)*fullDivisorSum c n+ψ (n : ℤ)*fullDivisorSum e n-
        (χ (n : ℤ)*periodicDivisorCutoff c (R+1) n+
          ψ (n : ℤ)*periodicDivisorCutoff e (R+1) n) : ℤ) : ℝ)|^α) ≤
      (t (R+1)+u (R+1))*N := by
  have hb (b : ℕ → ℤ) (ω : ℤ → ℤ) (hω : ∀ n, |(ω n : ℝ)|≤1)
      (n : ℕ) (hn : 0<n) :
      |((ω (n : ℤ)*(fullDivisorSum b n-periodicDivisorCutoff b (R+1) n) : ℤ) : ℝ)|^α ≤
        positiveDivisorTail b (R+1) n^α := by
    apply Real.rpow_le_rpow (abs_nonneg _) _ hα.le
    rw [Int.cast_mul, abs_mul]
    exact (mul_le_mul (hω n) (abs_cutoff_error_le b (by omega) hn)
      (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  calc
    _ ≤ ∑ n ∈ Icc 1 N,
        (positiveDivisorTail c (R+1) n^α+positiveDivisorTail e (R+1) n^α) := by
      apply sum_le_sum
      intro n hn
      have heq : χ (n : ℤ)*fullDivisorSum c n+ψ (n : ℤ)*fullDivisorSum e n-
          (χ (n : ℤ)*periodicDivisorCutoff c (R+1) n+
            ψ (n : ℤ)*periodicDivisorCutoff e (R+1) n) =
          χ (n : ℤ)*(fullDivisorSum c n-periodicDivisorCutoff c (R+1) n)+
            ψ (n : ℤ)*(fullDivisorSum e n-periodicDivisorCutoff e (R+1) n) := by ring
      rw [heq, Int.cast_add]
      exact (abs_add_rpow_le hα.le hα1 _ _).trans
        (add_le_add (hb c χ hχ n (mem_Icc.mp hn).1) (hb e ψ hψ n (mem_Icc.mp hn).1))
    _ = _ := sum_add_distrib
    _ ≤ t (R+1)*N+u (R+1)*N := add_le_add (ht _ _) (hu _ _)
    _ = _ := by ring

/-- Fibonacci subsums: one field denominator controls the
sum of both periodic kernels. Field membership of either summand is
neither required nor inferred.
-/
theorem two_twisted_field_filter_means {β α : ℝ} (hβ : IsPisot β)
    {c e : ℕ → ℤ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : HasLargeDivisorMoment c α) (he : HasLargeDivisorMoment e α)
    (t u : ℕ → ℝ)
    (ht : ∀ R N, (∑ n ∈ Icc 1 N, positiveDivisorTail c R n^α) ≤ t R*N)
    (hu : ∀ R N, (∑ n ∈ Icc 1 N, positiveDivisorTail e R n^α) ≤ u R*N)
    (χ ψ : ℤ → ℤ) (d : ℕ) (hd : 0<d)
    (hχp : Function.Periodic χ (d : ℤ)) (hψp : Function.Periodic ψ (d : ℤ))
    (hχ : ∀ n, |(χ n : ℝ)|≤1) (hψ : ∀ n, |(ψ n : ℝ)|≤1)
    (hx : betaSeries β (fun n : ℕ=>χ (n : ℤ)*fullDivisorSum c n+ψ (n : ℤ)*fullDivisorSum e n) ∈
      IntermediateField.adjoin ℚ ({β} : Set ℝ)) :
    ∃ q : ℕ, 0<q ∧ ∃ C : ℝ, 0≤C ∧ ∀ R : ℕ,
      letI : NeZero (d*(R+1).factorial) := ⟨(Nat.mul_pos hd (Nat.factorial_pos _)).ne'⟩
      LambertDigits.Thin.finiteMean univ (fun z : ZMod (d*(R+1).factorial) =>
        ‖((q : ℝ)*periodicTraceFilter hβ
          (fun n=>χ n*periodicDivisorCutoff c (R+1) n+
            ψ n*periodicDivisorCutoff e (R+1) n) z.val : UnitAddCircle)‖) ≤
        C*(t (R+1)+u (R+1)) := by
  have hs := hasSum_betaSeries_add (β := β)
    (u := fun n : ℕ => χ (n : ℤ)*fullDivisorSum c n)
    (e := fun n : ℕ => ψ (n : ℤ)*fullDivisorSum e n)
    (twisted_moment_hasSum hβ hα hc χ hχ)
    (twisted_moment_hasSum hβ hα he ψ hψ)
  have hp (R : ℕ) : 0<d*(R+1).factorial ∧
      Function.Periodic (fun n=>χ n*periodicDivisorCutoff c (R+1) n+
        ψ n*periodicDivisorCutoff e (R+1) n) ((d*(R+1).factorial : ℕ) : ℤ) :=
    ⟨Nat.mul_pos hd (Nat.factorial_pos _),
      (twistedDivisorCutoff_periodic c χ hχp R).add (twistedDivisorCutoff_periodic e ψ hψp R)⟩
  exact field_periodicTraceFilter_means hβ
    (fun n : ℕ=>χ (n : ℤ)*fullDivisorSum c n+ψ (n : ℤ)*fullDivisorSum e n)
    hs hx hα hα1
    (fun R n=>χ n*periodicDivisorCutoff c (R+1) n+ψ n*periodicDivisorCutoff e (R+1) n)
    (fun R=>d*(R+1).factorial) hp
    (fun R=>t (R+1)+u (R+1)) (two_twisted_cutoff_mean hα hα1 c e χ ψ hχ hψ t u ht hu)

end LambertDigits.Primes.Shifted
#print axioms LambertDigits.Primes.Shifted.abs_add_rpow_le
#print axioms LambertDigits.Primes.Shifted.periodicTraceFilter_add
#print axioms LambertDigits.Primes.Shifted.periodicTraceFilter_add_periodic
#print axioms LambertDigits.Primes.Shifted.twisted_moment_hasSum
#print axioms LambertDigits.Primes.Shifted.two_twisted_cutoff_mean
#print axioms LambertDigits.Primes.Shifted.two_twisted_field_filter_means
