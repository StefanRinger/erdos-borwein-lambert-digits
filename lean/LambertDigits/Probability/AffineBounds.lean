import LambertDigits.Probability.AffineCountermodel
import LambertDigits.Probability.CountermodelPrimeSequence
import LambertDigits.Probability.ArrayBounds

/-!
# A concrete array sequence refutes omission of the small square-sum condition

The prime sequence is fixed in advance. Entropy per cell vanishes,
the hypothetical co-degree is one, the first cell moment is one, and
the upper pair bound even holds for each array. Nevertheless the void
fraction tends to zero. The actual conditional square sum per cell
tends to one.
-/
noncomputable section
open scoped BigOperators Classical Topology
open Filter Finset Asymptotics
namespace LambertDigits.Probability

/-- The exact number of cells in the concrete affine array sequence. -/
abbrev affinePrimeCells (n : ℕ) : ℕ := countermodelPrime n * countermodelPrime n

/-- A counterexample sequence with an actual reading field at each array index. -/
def affinePrimeArray (n : ℕ) : ReadField Unit (affinePrimeCells n) (countermodelPrime n) :=
  affineCountermodel (countermodelPrime n)

theorem affine_prime_cells_pos (n : ℕ) : 0 < affinePrimeCells n :=
  Nat.mul_pos (countermodel_prime_pos n) (countermodel_prime_pos n)

theorem affine_prime_cells_tendsto : Tendsto affinePrimeCells atTop atTop :=
  countermodel_prime_square_tendsto

theorem affine_prime_array_geometry (n : ℕ) :
    Geometry (affinePrimeArray n) (affinePrimeCells n) 1 (countermodelPrime n)
      (fun _ _ => countermodelPrime n) :=
  affine_countermodel_geometry (countermodelPrime n)

theorem affine_prime_array_incidence_big_o :
    (fun n => (affinePrimeCells n : ℝ)) =O[atTop]
      (fun n => (affinePrimeCells n : ℝ)) := isBigO_refl _ _

/-- The mean intensity is exactly one at every index. -/
theorem affine_prime_array_b (n : ℕ) : (affinePrimeArray n).b = 1 :=
  affine_countermodel_b (countermodelPrime n)

/-- Every individual cell mean is also exactly one. -/
theorem affine_prime_array_mean_one (n : ℕ) (a : Fin (affinePrimeCells n)) :
    expectation ((affinePrimeArray n).P ()) (fun y => N y a) = 1 :=
  affine_countermodel_mean_one (countermodelPrime n) a

/-- The upper pair bound does not even require a limiting error. -/
theorem affine_prime_array_pairs_le (n : ℕ) :
    (affinePrimeArray n).P2 ≤ (affinePrimeCells n : ℝ) := by
  rw [affinePrimeArray, affine_countermodel_p2]
  change (countermodelPrime n : ℝ) * ((countermodelPrime n : ℝ) - 1) ≤
    ((countermodelPrime n * countermodelPrime n : ℕ) : ℝ)
  rw [Nat.cast_mul]
  nlinarith [Nat.cast_nonneg (countermodelPrime n) (α := ℝ)]

/-- The correct entropy budget c K / J vanishes, with c=1. -/
theorem affine_prime_array_budget_zero :
    Tendsto (fun n => (affinePrimeArray n).Kbar / (affinePrimeCells n : ℝ))
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun n => Real.log (countermodelPrime n : ℝ) / (countermodelPrime n : ℝ))
      atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      countermodel_prime_cast_tendsto
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using h
  have ht : Tendsto (fun n =>
      (Real.log (countermodelPrime n : ℝ) / (countermodelPrime n : ℝ)) *
        (1 - 2 * (1 / (countermodelPrime n : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero, mul_one] using
      hlog.mul ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).mul
          countermodel_prime_inv_zero))
  convert ht using 1
  funext n
  rw [affinePrimeArray, affine_countermodel_kbar]
  unfold affinePrimeCells
  rw [Nat.cast_mul]
  have hq : (countermodelPrime n : ℝ) ≠ 0 := by exact_mod_cast (countermodel_prime_prime n).ne_zero
  field_simp
  <;> ring

/-- The literal little-o budget form; the hypothetical co-degree is exactly one. -/
theorem affine_prime_array_budget_little_o :
    (fun n => (affinePrimeArray n).Kbar) =o[atTop]
      (fun n => (affinePrimeCells n : ℝ)) := by
  apply (isLittleO_iff_tendsto (fun n hn => False.elim
    ((ne_of_gt (Nat.cast_pos.mpr (affine_prime_cells_pos n) :
      (0 : ℝ) < affinePrimeCells n)) hn))).mpr
  exact affine_prime_array_budget_zero

/-- The separate smallness condition fails: S₂/J converges to one. -/
theorem affine_prime_array_s2_one :
    Tendsto (fun n => (affinePrimeArray n).S2 / (affinePrimeCells n : ℝ))
      atTop (𝓝 1) := by
  have ht : Tendsto (fun n =>
      (1 - 2 * (1 / (countermodelPrime n : ℝ))) +
        2 * (1 / (countermodelPrime n : ℝ)) ^ 2) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).mul
          countermodel_prime_inv_zero)).add
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).mul
          (countermodel_prime_inv_zero.pow 2))
  convert ht using 1
  funext n
  rw [affinePrimeArray, affine_countermodel_s2]
  unfold affinePrimeCells
  rw [Nat.cast_mul]
  have hq : (countermodelPrime n : ℝ) ≠ 0 := by exact_mod_cast (countermodel_prime_prime n).ne_zero
  field_simp
  <;> ring

theorem affine_prime_array_s2_non_small :
    ¬ (fun n => (affinePrimeArray n).S2) =o[atTop]
      (fun n => (affinePrimeCells n : ℝ)) := by
  intro h
  have hz : Tendsto (fun n => (affinePrimeArray n).S2 / (affinePrimeCells n : ℝ))
      atTop (𝓝 0) :=
    (isLittleO_iff_tendsto (fun n hn => False.elim
      ((ne_of_gt (Nat.cast_pos.mpr (affine_prime_cells_pos n) :
        (0 : ℝ) < affinePrimeCells n)) hn))).mp h
  have : (1 : ℝ) = 0 := tendsto_nhds_unique affine_prime_array_s2_one hz
  norm_num at this

/-- The normalized pair count also converges exactly to the Poisson target one. -/
theorem affine_prime_array_pairs_one :
    Tendsto (fun n => (affinePrimeArray n).P2 / (affinePrimeCells n : ℝ))
      atTop (𝓝 1) := by
  have ht : Tendsto (fun n => 1 - 1 / (countermodelPrime n : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub
        countermodel_prime_inv_zero
  convert ht using 1
  funext n
  rw [affinePrimeArray, affine_countermodel_p2]
  unfold affinePrimeCells
  rw [Nat.cast_mul]
  have hq : (countermodelPrime n : ℝ) ≠ 0 := by exact_mod_cast (countermodel_prime_prime n).ne_zero
  field_simp
  <;> ring

/-- The void fraction nevertheless tends to zero. -/
theorem affine_prime_array_empty_zero :
    Tendsto (fun n => (affinePrimeArray n).empty) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => 1 / (countermodelPrime n : ℝ) -
      (1 / (countermodelPrime n : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] using
      countermodel_prime_inv_zero.sub (countermodel_prime_inv_zero.pow 2)
  convert ht using 1
  funext n
  rw [affinePrimeArray, affine_countermodel_empty]
  have hq : (countermodelPrime n : ℝ) ≠ 0 := by exact_mod_cast (countermodel_prime_prime n).ne_zero
  field_simp
  <;> ring

/-- The void conclusion with λ=1 is false for this complete array sequence.
All remaining assumptions are established individually above; precisely S₂=o(J) fails. -/
theorem affine_prime_array_refutes_void_without_s2 :
    ¬ Real.exp (-1) ≤ liminf (fun n => (affinePrimeArray n).empty) atTop := by
  rw [affine_prime_array_empty_zero.liminf_eq]
  exact not_le_of_gt (Real.exp_pos _)

#print axioms affine_prime_array_budget_little_o
#print axioms affine_prime_array_s2_non_small
#print axioms affine_prime_array_refutes_void_without_s2

end LambertDigits.Probability
