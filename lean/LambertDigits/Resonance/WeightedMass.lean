import LambertDigits.Applications.Extensions.GaussianMertens

/-! # Reciprocal prime sums in both classes modulo four -/

noncomputable section
open Filter Finset
open scoped Classical BigOperators
namespace LambertDigits.Resonance.WeightedLambert

open ZeroBlocks

/-- A common positive exponent works on both sides of the prime partition. -/
def twoSidedMass (Q : Set ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℝ in atTop,
    (Real.log (Real.log x)) ^ δ ≤ activePrimeReciprocalSum Q x ∧
    (Real.log (Real.log x)) ^ δ ≤ activePrimeReciprocalSum ({p : ℕ | p.Prime} \ Q) x

private theorem halfMertensLower {Q : Set ℕ} (h : ActiveMertens Q (1 / 2)) :
    ∀ᶠ x : ℝ in atTop, Real.sqrt (Real.log (Real.log x)) ≤ activePrimeReciprocalSum Q x := by
  obtain ⟨C, hC, he⟩ := h
  have ht : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [he, ht.eventually_ge_atTop (4 * C + 16)] with x hx hy
  have h0 : 0 ≤ Real.log (Real.log x) := by linarith
  have hsq := Real.sq_sqrt h0
  have hs := sq_nonneg (Real.sqrt (Real.log (Real.log x)) - 2)
  linarith [(abs_le.mp hx).1]

private theorem mass_mono {P Q : Set ℕ} (h : P ⊆ Q) (x : ℝ) :
    activePrimeReciprocalSum P x ≤ activePrimeReciprocalSum Q x := by
  unfold activePrimeReciprocalSum
  apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  intro p hp
  obtain ⟨hp₀, hP⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp₀, h hP⟩

/-- The reciprocal sum in each odd residue class modulo four eventually exceeds
the square root of the iterated logarithm. -/
theorem modFour_twoSidedMass :
    twoSidedMass {p : ℕ | p.Prime ∧ p % 4 = 1} := by
  obtain ⟨h₁, h₃⟩ := Applications.Extensions.modFourMertensBothClasses
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [halfMertensLower h₁, halfMertensLower h₃] with x hx₁ hx₃
  rw [← Real.sqrt_eq_rpow]
  refine ⟨hx₁, hx₃.trans (mass_mono ?_ x)⟩
  intro p hp
  obtain ⟨hpr, h₃p⟩ := hp
  exact ⟨hpr, fun h₁p => by
    have h₁p' : p % 4 = 1 := h₁p.2
    omega⟩

end LambertDigits.Resonance.WeightedLambert
