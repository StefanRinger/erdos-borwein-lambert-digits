import LambertDigits.Foundations.Analytic.PeriodicTransfer
import LambertDigits.Pisot.Transfer.TracePoint
import LambertDigits.Pisot.Parry.Endpoints

/-! # Fractional periodic approximation in every Pisot base

The existing free matrix transfer is applied to the companion trace point.
The all-Pisot digit equivalence includes degree one and the full greedy
expansion convention for signed real values.
-/

noncomputable section
open Filter Finset
open scoped Classical Topology BigOperators

namespace LambertDigits.Divisors
open LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer

/-- `thm:pisot-large-divisors`: the analytic transfer for an arbitrary
polynomially bounded integer sequence with a vanishing fractional periodic
prefix error. The actual scalar series is retained throughout.
-/
theorem betaSeries_fractional_transfer {β : ℝ} (hβ : IsPisot β)
    (u : ℕ → ℤ)
    (hpoly : ∃ C : ℝ, 0 < C ∧ ∃ e : ℕ,
      ∀ n : ℕ, 0 < n → |(u n : ℝ)| ≤ C * (n : ℝ) ^ e)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (uR : ℕ → ℤ → ℤ) (period : ℕ → ℕ)
    (hperiod : ∀ R, 0 < period R ∧ Function.Periodic (uR R) (period R : ℤ))
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0))
    (hmean : ∀ R N : ℕ, (∑ n ∈ Icc 1 N,
      |((u n - uR R (n : ℤ) : ℤ) : ℝ)| ^ α) ≤ t R * (N : ℝ)) :
    MeanPeriodicApproximation
        (torusPowerOrbit β (betaSeries β u) (pisotDegree β)) ∧
      ¬ IsBetaNormal β (betaSeries β u) ∧
      ∀ x : ℝ, IsBetaNormal β (x + betaSeries β u) ↔ IsBetaNormal β x := by
  have htransfer := LambertDigits.Foundations.Analytic.periodicTransfer (pisotDegree_pos hβ)
    (companion_isPisotMatrix hβ) (pisotTraceVector hβ) u hpoly
    hα hα1 uR period hperiod t ht hmean
  have happrox : MeanPeriodicApproximation
      (torusPowerOrbit β (betaSeries β u) (pisotDegree β)) :=
    (matrixOrbit_companion_trace hβ u) ▸ htransfer.1
  have hnot : ¬ HaarGeneric
      (torusPowerOrbit β (betaSeries β u) (pisotDegree β)) :=
    (matrixOrbit_companion_trace hβ u) ▸ htransfer.2.1
  refine ⟨happrox, ?_, ?_⟩
  · intro hn
    exact hnot ((LambertDigits.Pisot.Parry.lemma_9_2_ii hβ (betaSeries β u)).mp hn)
  · intro x
    exact (LambertDigits.Pisot.Parry.lemma_9_2_ii hβ (x + betaSeries β u)).trans
      ((haarGeneric_torusPowerOrbit_add_iff (t := x) hβ happrox).trans
        (LambertDigits.Pisot.Parry.lemma_9_2_ii hβ x).symm)

/-- `thm:pisot-large-divisors`: a periodic integer multiplier
preserves the same fractional approximation criterion. No coprimality or
nonvanishing condition is needed for this analytic conclusion.
-/
theorem twisted_betaSeries_fractional_transfer {β : ℝ} (hβ : IsPisot β)
    (u : ℕ → ℤ)
    (hpoly : ∃ C : ℝ, 0 < C ∧ ∃ e : ℕ,
      ∀ n : ℕ, 0 < n → |(u n : ℝ)| ≤ C * (n : ℝ) ^ e)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (uR : ℕ → ℤ → ℤ) (period : ℕ → ℕ)
    (hperiod : ∀ R, 0 < period R ∧ Function.Periodic (uR R) (period R : ℤ))
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0))
    (hmean : ∀ R N : ℕ, (∑ n ∈ Icc 1 N,
      |((u n - uR R (n : ℤ) : ℤ) : ℝ)| ^ α) ≤ t R * (N : ℝ))
    (χ : ℤ → ℤ) (d : ℕ) (hd : 0 < d)
    (hχ : Function.Periodic χ (d : ℤ)) :
    MeanPeriodicApproximation (torusPowerOrbit β
        (betaSeries β (fun n => χ (n : ℤ) * u n)) (pisotDegree β)) ∧
      ¬ IsBetaNormal β (betaSeries β (fun n => χ (n : ℤ) * u n)) ∧
      ∀ x : ℝ,
        IsBetaNormal β (x + betaSeries β (fun n => χ (n : ℤ) * u n)) ↔
          IsBetaNormal β x := by
  obtain ⟨K, hK, hχbound⟩ :=
    LambertDigits.Normality.Divergence.Converse.periodic_integer_bounded χ hd hχ
  have hpolyχ : ∃ C : ℝ, 0 < C ∧ ∃ e : ℕ,
      ∀ n : ℕ, 0 < n → |((χ (n : ℤ) * u n : ℤ) : ℝ)| ≤ C * (n : ℝ) ^ e := by
    obtain ⟨C, hC, e, hu⟩ := hpoly
    refine ⟨K * C, mul_pos hK hC, e, ?_⟩
    intro n hn
    rw [Int.cast_mul, abs_mul]
    exact (mul_le_mul (hχbound n) (hu n hn) (abs_nonneg _) hK.le).trans
      (le_of_eq (by ring))
  let vR : ℕ → ℤ → ℤ := fun R z => χ z * uR R z
  have hperiodχ : ∀ R, 0 < d * period R ∧
      Function.Periodic (vR R) ((d * period R : ℕ) : ℤ) := by
    intro R
    have hχR : Function.Periodic χ ((d * period R : ℕ) : ℤ) := by
      simpa only [Nat.cast_mul, mul_comm] using hχ.nat_mul (period R)
    have huR : Function.Periodic (uR R) ((d * period R : ℕ) : ℤ) := by
      simpa only [Nat.cast_mul] using (hperiod R).2.nat_mul d
    refine ⟨Nat.mul_pos hd (hperiod R).1, ?_⟩
    intro z
    simp only [vR, hχR z, huR z]
  have htχ : Tendsto (fun R => K ^ α * t R) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul (K ^ α)
  have hmeanχ : ∀ R N : ℕ, (∑ n ∈ Icc 1 N,
      |((χ (n : ℤ) * u n - vR R (n : ℤ) : ℤ) : ℝ)| ^ α) ≤
        (K ^ α * t R) * (N : ℝ) := by
    intro R N
    calc
      _ = ∑ n ∈ Icc 1 N, |(χ (n : ℤ) : ℝ)| ^ α *
          |((u n - uR R (n : ℤ) : ℤ) : ℝ)| ^ α := by
        apply sum_congr rfl
        intro n hn
        change |((χ (n : ℤ) * u n - χ (n : ℤ) * uR R (n : ℤ) : ℤ) : ℝ)| ^ α = _
        rw [← mul_sub, Int.cast_mul, abs_mul,
          Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      _ ≤ ∑ n ∈ Icc 1 N, K ^ α *
          |((u n - uR R (n : ℤ) : ℤ) : ℝ)| ^ α := by
        apply sum_le_sum
        intro n hn
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (abs_nonneg _) (hχbound n) hα.le)
          (Real.rpow_nonneg (abs_nonneg _) _)
      _ = K ^ α * ∑ n ∈ Icc 1 N,
          |((u n - uR R (n : ℤ) : ℤ) : ℝ)| ^ α := by rw [mul_sum]
      _ ≤ K ^ α * (t R * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (hmean R N) (Real.rpow_nonneg hK.le _)
      _ = (K ^ α * t R) * (N : ℝ) := by ring
  exact betaSeries_fractional_transfer hβ (fun n => χ (n : ℤ) * u n)
    hpolyχ hα hα1 vR (fun R => d * period R) hperiodχ
    (fun R => K ^ α * t R) htχ hmeanχ

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.betaSeries_fractional_transfer
#print axioms LambertDigits.Divisors.twisted_betaSeries_fractional_transfer
