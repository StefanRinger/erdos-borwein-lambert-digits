import LambertDigits.Normality.Divergence.Converse.PeriodicTransfer
import LambertDigits.Normality.Divergence.Converse.MatrixPeriodicTransport

/-! The complete free fractional transfer in Lemma.
-/
noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: transfer:periodic-approximation (Lemma A.10), the free
fractional periodic approximation of the actual integral Pisot matrix orbit. -/
alias fractionalPeriodicApproximation :=
  LambertDigits.Normality.Divergence.Converse.matrixOrbit_meanPeriodicApproximation

/-- Paper: transfer:periodic-approximation (Lemma A.10), all three
conclusions, with positive dimension and arbitrary 0 < η ≤ 1 retained. -/
theorem periodicTransfer {q : ℕ} (hq : 0 < q)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v : Fin q → ℤ) (u : ℕ → ℤ)
    (hpoly : ∃ C : ℝ, 0 < C ∧ ∃ e : ℕ,
      ∀ n : ℕ, 0 < n → |(u n : ℝ)| ≤ C * (n : ℝ) ^ e)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (uR : ℕ → ℤ → ℤ) (period : ℕ → ℕ)
    (hperiod : ∀ R, 0 < period R ∧ Function.Periodic (uR R) (period R : ℤ))
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0))
    (hmean : ∀ R N : ℕ, (∑ n ∈ Icc 1 N,
      |((u n - uR R (n : ℤ) : ℤ) : ℝ)| ^ η) ≤ t R * (N : ℝ)) :
    MeanPeriodicApproximation (matrixOrbit A (matrixSeriesPoint A β v u)) ∧
    ¬ HaarGeneric (matrixOrbit A (matrixSeriesPoint A β v u)) ∧
    ∀ x : UnitAddTorus (Fin q),
      (HaarGeneric (matrixOrbit A (x + matrixSeriesPoint A β v u)) ↔
        HaarGeneric (matrixOrbit A x)) := by
  have he := LambertDigits.Normality.Divergence.Converse.matrixOrbit_meanPeriodicApproximation
    hA v u hpoly hη hη1 uR period hperiod t ht hmean
  exact ⟨he, LambertDigits.Normality.Divergence.Converse.not_haarGeneric_matrixOrbit_of_meanPeriodic hq hA he,
    fun x => LambertDigits.Normality.Divergence.Converse.matrixOrbit_haarGeneric_add_iff
      hA x (matrixSeriesPoint A β v u) he⟩

/-- Paper: transfer:periodic-approximation (Lemma A.10), the literal
uniform prefix hypothesis for every real X ≥ 1, without a change of η. -/
theorem periodicTransferRealPrefixes {q : ℕ} (hq : 0 < q)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v : Fin q → ℤ) (u : ℕ → ℤ)
    (hpoly : ∃ C : ℝ, 0 < C ∧ ∃ e : ℕ,
      ∀ n : ℕ, 0 < n → |(u n : ℝ)| ≤ C * (n : ℝ) ^ e)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (uR : ℕ → ℤ → ℤ) (period : ℕ → ℕ)
    (hperiod : ∀ R, 0 < period R ∧ Function.Periodic (uR R) (period R : ℤ))
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0))
    (hmean : ∀ R : ℕ, ∀ X : ℝ, 1 ≤ X →
      (∑ n ∈ Icc 1 ⌊X⌋₊, |((u n - uR R (n : ℤ) : ℤ) : ℝ)| ^ η)
        ≤ t R * X) :
    MeanPeriodicApproximation (matrixOrbit A (matrixSeriesPoint A β v u)) ∧
    ¬ HaarGeneric (matrixOrbit A (matrixSeriesPoint A β v u)) ∧
    ∀ x : UnitAddTorus (Fin q),
      (HaarGeneric (matrixOrbit A (x + matrixSeriesPoint A β v u)) ↔
        HaarGeneric (matrixOrbit A x)) := by
  apply periodicTransfer hq hA v u hpoly hη hη1 uR period hperiod t ht
  intro R N
  by_cases hN : N = 0
  · subst N
    simp
  · simpa only [Nat.floor_natCast] using
      hmean R (N : ℝ) (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hN))

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.fractionalPeriodicApproximation
#print axioms LambertDigits.Foundations.Analytic.periodicTransfer
#print axioms LambertDigits.Foundations.Analytic.periodicTransferRealPrefixes
