import LambertDigits.Foundations.Canonical.LambertDigits.Examples.Poisson.RemainderCost
import LambertDigits.Foundations.Canonical.LambertDigits.Examples.Poisson.Data

/-!
# The remainder entropy of the same joint framework source

The actual remainder variable W is a deterministic projection of the
arithmetic mask record. Its entropy budget is transported by the original
source marginal alone. The coupling of W with the model remains unrestricted.
-/

noncomputable section
open Finset Real Filter
open scoped Classical Topology BigOperators

namespace LambertDigits.Examples.Poisson

set_option backward.isDefEq.respectTransparency false
open LambertDigits.Foundations.Entropy LambertDigits.Foundations.Entropy.ExampleParameters

/-- Ordinary entropy is transported through the original source law. -/
theorem discrete_entropy_bit_source_law {Ω ι α : Type*} [DecidableEq α] {p : Ω → ℝ}
    (hs : Summable p) (source : Ω → ι) (S : LambertDigits.Averages.Sample ι)
    (hquelle : imageMass p source = samplesMass S) (U : ι → α) :
    discreteEntropyBit p (fun ω => U (source ω)) = S.H U := by
  rw [← discrete_entropy_bit_sample S U]
  unfold discreteEntropyBit
  simp_rw [image_mass_concatenation hs source U, hquelle]

/-- Equality of the once-per-offset mask record determines the actual read vector. -/
theorem omega_remainder_vector_determined {Y : ℝ} (s : ℕ) {n m : ℕ}
    (h : LambertDigits.Foundations.Entropy.Remainder.remainderVector (D Y) (primeWindowSet Y) (offsetField Y) s n =
      LambertDigits.Foundations.Entropy.Remainder.remainderVector (D Y) (primeWindowSet Y) (offsetField Y) s m) :
    omegaRemainderVector Y s n = omegaRemainderVector Y s m := by
  funext i
  by_cases hi : i.val ∈ omegaReadOffsets Y s
  · have hmask := omega_read_offsets_subset Y s hi
    have hcoord := congrFun h
      ((readMask (D Y) (offsetField Y) s).equivFin ⟨i.val,hmask⟩)
    have hv : (remainderCount (D Y) (primeWindowSet Y) (n+i.val) : ℤ) =
        (remainderCount (D Y) (primeWindowSet Y) (m+i.val) : ℤ) := by
      simpa only [LambertDigits.Foundations.Entropy.Remainder.remainderVector, readRemainder,
        Equiv.symm_apply_apply] using hcoord
    simp only [omegaRemainderVector, if_pos hi]
    exact_mod_cast hv
  · simp only [omegaRemainderVector, if_neg hi]

/-- Clipping outside the true AP costs nothing, since only source sample points
enter the finite entropy. The mask may contain more offsets than the actual record. -/
theorem omega_w_entropy_bounds (Y : ℝ) (s : Fin (frameworkModulus (D Y)))
    (hC : Nonempty (OmegaCoupling Y s))
    (hS : (residueClassesSample (N Y) (frameworkModulus (D Y)) s).Nonempty) :
    0 ≤ discreteEntropyBit (omegaMass Y s) (omegaW Y s) ∧
    discreteEntropyBit (omegaMass Y s) (omegaW Y s) ≤
      discreteEntropyBit
        (uniformMass (residueClassesSample (N Y) (frameworkModulus (D Y)) s))
        (LambertDigits.Foundations.Entropy.Remainder.remainderVector (D Y) (primeWindowSet Y) (offsetField Y) s.val) := by
  let S := LambertDigits.Averages.Sample.uniformOn
    (residueClassesSample (N Y) (frameworkModulus (D Y)) s) hS
  let U (n : ℕ) : ℕ := (omegaModelCode Y).code (omegaRemainderVector Y s.val
    (if n ∈ residueClassesSample (N Y) (frameworkModulus (D Y)) s then n else 0))
  have hsource : imageMass (omegaMass Y s) (omegaSource Y s) = samplesMass S := by
    rw [omega_source_uniform Y s hC, uniform_mass_eq_sample _ hS]
  have hWfun : omegaW Y s = fun q => U (omegaSource Y s q) := by
    funext q
    rfl
  have hW : discreteEntropyBit (omegaMass Y s) (omegaW Y s) = S.H U := by
    rw [hWfun]
    exact discrete_entropy_bit_source_law (omega_mass_has_sum Y s).summable
      (omegaSource Y s) S hsource U
  rw [hW]
  refine ⟨S.H_nonneg U, ?_⟩
  rw [uniform_mass_eq_sample _ hS, discrete_entropy_bit_sample]
  apply S.H_le_of_determined U
    (LambertDigits.Foundations.Entropy.Remainder.remainderVector (D Y) (primeWindowSet Y) (offsetField Y) s.val)
  intro n hn m hm hrecord
  have hnS : n ∈ residueClassesSample (N Y) (frameworkModulus (D Y)) s := hn
  have hmS : m ∈ residueClassesSample (N Y) (frameworkModulus (D Y)) s := hm
  simp only [U, if_pos hmS, if_pos hnS]
  exact congrArg (omegaModelCode Y).code (omega_remainder_vector_determined s.val hrecord)

/-- The frame's literal W has at most the proven actual-AP mask entropy. -/
theorem omega_remainder_entropy_bounds (Y : ℝ)
    (hC : ∀ s : Fin (frameworkModulus (D Y)), Nonempty (OmegaCoupling Y s))
    (hsize : 4 * (frameworkModulus (D Y) : ℝ) ≤ N Y) :
    0 ≤ (omegaFrameworkScale Y).meanRemainderEntropy ∧
    (omegaFrameworkScale Y).meanRemainderEntropy ≤ RemainderParameters.remainderEntropyCost Y := by
  have hsize2 : 2 * (frameworkModulus (D Y) : ℝ) ≤ N Y := by
    linarith [Nat.cast_nonneg (α := ℝ) (frameworkModulus (D Y))]
  have hs (s : Fin (frameworkModulus (D Y))) := omega_w_entropy_bounds Y s (hC s)
    (LambertDigits.Foundations.Entropy.residue_classes_sample_nonempty (framework_modulus_pos _) hsize2 s)
  constructor
  · change 0 ≤ (∑ s, discreteEntropyBit (omegaMass Y s) (omegaW Y s)) /
      (frameworkModulus (D Y) : ℝ)
    exact div_nonneg (sum_nonneg (fun s _ => (hs s).1)) (Nat.cast_nonneg _)
  · change (∑ s, discreteEntropyBit (omegaMass Y s) (omegaW Y s)) /
      (frameworkModulus (D Y) : ℝ) ≤ _
    unfold RemainderParameters.remainderEntropyCost
    exact div_le_div_of_nonneg_right (sum_le_sum (fun s _ => (hs s).2))
      (Nat.cast_nonneg _)

/-- The concrete frame rest field satisfies the full required normalized limit. -/
theorem omega_remainder_entropy_tendsto :
    Tendsto (fun Y => (omegaFrameworkScale Y).meanRemainderEntropy /
      ((omegaFrameworkScale Y).M * (omegaFrameworkScale Y).ell : ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero' ?_ ?_ RemainderParameters.remainder_entropy_cost_tendsto
  · filter_upwards [omega_coupling_eventually, RemainderParameters.four_framework_modulus_le_n]
      with Y hC hsize
    exact div_nonneg (omega_remainder_entropy_bounds Y hC hsize).1 (by positivity)
  · filter_upwards [omega_coupling_eventually, RemainderParameters.four_framework_modulus_le_n]
      with Y hC hsize
    exact div_le_div_of_nonneg_right (omega_remainder_entropy_bounds Y hC hsize).2
      (by positivity)

set_option pp.proofs false in
#print omega_remainder_vector_determined
set_option pp.proofs false in
#print omega_w_entropy_bounds
set_option pp.proofs false in
#print omega_remainder_entropy_tendsto
#print axioms omega_remainder_vector_determined
#print axioms omega_w_entropy_bounds
#print axioms omega_remainder_entropy_tendsto

end LambertDigits.Examples.Poisson
