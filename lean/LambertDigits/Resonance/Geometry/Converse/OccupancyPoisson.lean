import LambertDigits.Resonance.Geometry.Converse.OccupancyMoments

/-!
# Occupancy and reserve bounds under the full actual Poisson law
-/

noncomputable section
open Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

namespace LambertDigits.Resonance.Geometry.Converse

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem poisson_noHit_on_sites {μ : ℝ} (hμ : 0 ≤ μ) (S : Finset ι)
    (E : ι → Set ℕ) :
    weightedEventMass (poissonProductWeight (fun _ : ι => μ))
        {x | ∀ i ∈ S, x i ∉ E i} ≤
      Real.exp (-(∑ i ∈ S, poissonEventMass μ (E i))) := by
  let F : ι → Set ℕ := fun i => if i ∈ S then E i else ∅
  have h := poisson_product_noHit_le_exp (fun _ : ι => hμ) F
  have hevent : {x : ι → ℕ | ∀ i, x i ∉ F i} = {x | ∀ i ∈ S, x i ∉ E i} := by
    ext x
    simp only [Set.mem_setOf_eq]
    constructor
    · intro hx i hi
      simpa only [F, if_pos hi] using hx i
    · intro hx i
      by_cases hi : i ∈ S
      · simpa only [F, if_pos hi] using hx i hi
      · simp only [F, if_neg hi, Set.notMem_empty, not_false_eq_true]
  have hmean : (∑ i : ι, poissonEventMass μ (F i)) =
      ∑ i ∈ S, poissonEventMass μ (E i) := by
    have hf (i : ι) : poissonEventMass μ (F i) =
        if i ∈ S then poissonEventMass μ (E i) else 0 := by
      by_cases hi : i ∈ S <;> simp [F, hi, poissonEventMass]
    simp only [hf]
    exact Fintype.sum_ite_mem S _
  rw [hevent, hmean] at h
  exact h

theorem poisson_reserve_failure {μ τ : ℝ} (hμ : 0 ≤ μ) (hτ : 0 < τ)
    (S : Finset ι) (E : ι → Set ℕ)
    (hmean : 4 * τ ≤ ∑ i ∈ S, poissonEventMass μ (E i)) :
    weightedEventMass (poissonProductWeight (fun _ : ι => μ))
        {x | (((S.filter (fun i => x i ∈ E i)).card : ℝ)) < 2 * τ} ≤
      4 / (∑ i ∈ S, poissonEventMass μ (E i)) := by
  let w := poissonProductWeight (fun _ : ι => μ)
  let A : ι → Set (ι → ℕ) := fun i => {x | x i ∈ E i}
  have hw : ∀ x, 0 ≤ w x := poissonProductWeight_nonneg (fun _ => hμ)
  have hs : HasSum w 1 := hasSum_poissonProductWeight (fun _ => hμ)
  have hm (i : ι) : weightedEventMass w (A i) = poissonEventMass μ (E i) :=
    weightedEventMass_coordinate (fun _ => poissonWeight_nonneg hμ)
      (fun _ => hasSum_poissonWeight hμ) E i
  have hp (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) (hij : i ≠ j) :
      weightedEventMass w (A i ∩ A j) = weightedEventMass w (A i) * weightedEventMass w (A j) := by
    rw [hm, hm]
    exact weightedEventMass_two_coordinates (fun _ => poissonWeight_nonneg hμ)
      (fun _ => hasSum_poissonWeight hμ) E hij
  have hM : 0 < ∑ i ∈ S, weightedEventMass w (A i) := by
    simp only [hm]
    linarith
  have h := eventSites_lower_tail hw hs S A hp hM
  simp only [hm] at h
  apply (weightedEventMass_mono hw hs.summable ?_).trans h
  intro x hx
  change (((S.filter (fun i => x i ∈ E i)).card : ℝ)) < _
  change (((S.filter (fun i => x i ∈ E i)).card : ℝ)) < 2 * τ at hx
  linarith

/-- An exact finite sum formula for an integer height interval shifted
to the nonnegative Poisson counts. -/
theorem poisson_height_interval_mass {μ : ℝ} (offset : ℤ) (J : Finset ℤ)
    (hnonneg : ∀ q ∈ J, 0 ≤ offset + q) :
    poissonEventMass μ {n : ℕ | (n : ℤ) - offset ∈ J} =
      ∑ q ∈ J, integerPoissonWeight μ (offset + q) := by
  let f : ℤ → ℕ := fun q => (offset + q).toNat
  let T := J.image f
  have hinj : Set.InjOn f J := by
    intro q hq r hr heq
    have h := congrArg (fun n : ℕ => (n : ℤ)) heq
    simp only [f, Int.toNat_of_nonneg (hnonneg q hq), Int.toNat_of_nonneg (hnonneg r hr)] at h
    omega
  have hevent : {n : ℕ | (n : ℤ) - offset ∈ J} = (T : Set ℕ) := by
    ext n
    constructor
    · intro hn
      apply mem_image.mpr
      refine ⟨(n : ℤ) - offset, hn, ?_⟩
      dsimp [f]
      rw [show offset + ((n : ℤ) - offset) = (n : ℤ) by ring]
      simp
    · intro hn
      obtain ⟨q, hq, heq⟩ := mem_image.mp hn
      rw [← heq]
      have hc := Int.toNat_of_nonneg (hnonneg q hq)
      change (((offset + q).toNat : ℕ) : ℤ) - offset ∈ J
      rw [hc]
      simpa only [add_sub_cancel_left] using hq
  unfold poissonEventMass
  rw [hevent, tsum_eq_sum (s := T) (fun n hn => Set.indicator_of_notMem hn _)]
  have hsum : (∑ n ∈ T, (T : Set ℕ).indicator (poissonWeight μ) n) =
      ∑ n ∈ T, poissonWeight μ n := by
    apply sum_congr rfl
    intro n hn
    exact Set.indicator_of_mem hn _
  rw [hsum]
  change (∑ n ∈ J.image f, poissonWeight μ n) = _
  rw [sum_image hinj]
  apply sum_congr rfl
  intro q hq
  exact (integerPoissonWeight_of_nonneg (hnonneg q hq)).symm

theorem poisson_height_interval_mass_lower {μ c : ℝ} (offset : ℤ) (J : Finset ℤ)
    (hnonneg : ∀ q ∈ J, 0 ≤ offset + q)
    (hatom : ∀ q ∈ J, c ≤ integerPoissonWeight μ (offset + q)) :
    (J.card : ℝ) * c ≤ poissonEventMass μ {n : ℕ | (n : ℤ) - offset ∈ J} := by
  rw [poisson_height_interval_mass offset J hnonneg]
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hatom

#print axioms poisson_noHit_on_sites
#print axioms poisson_reserve_failure
#print axioms poisson_height_interval_mass

end LambertDigits.Resonance.Geometry.Converse
