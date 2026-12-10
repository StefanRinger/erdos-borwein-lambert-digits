import LambertDigits.Pisot.Transfer.MultiplicativeTruncationMoments

/-!
# The fixed outer shift in the stable half

The operator below is the actual invertible real matrix operator.  Its
expanding eigenvector and stable initial vector are explicit data, not a
normality or entropy assumption.  Both errors come from one common cut.
-/

noncomputable section
open Finset Filter LambertDigits.Digits.Foundation.Resonant
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

theorem common_backward_fractional_moment_le {Ω V : Type*} [NormedAddCommGroup V]
    (S : LambertDigits.Averages.Sample Ω) (u : ℕ → ℤ) (m : Ω → ℕ)
    {K H k : ℕ} {η A B r : ℝ} (hη : 0 ≤ η)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hm : ∀ ω ∈ S.s, m ω ≤ K)
    (hmoment : ∀ j : ℕ, j < K →
      ∑ ω ∈ S.s, S.w ω *
        |zeroExtendedCoefficient (fun n => (u n : ℝ)) ((m ω : ℤ) - j)| ^ η ≤ A)
    (b : ℕ → V) (hkernel : ∀ j, ‖b (k + j)‖ ^ η ≤ B * r ^ j) :
    (∑ ω ∈ S.s, S.w ω *
      ∑ j ∈ (range (m ω)).filter (fun j => H < j),
        |(u (m ω - j) : ℝ)| ^ η * ‖b (k + j)‖ ^ η) ≤
      A * B * (r ^ (H + 1) / (1 - r)) := by
  let U := (range K).filter (fun j => H < j)
  let z : Ω → ℕ → ℝ := fun ω j =>
    |zeroExtendedCoefficient (fun n => (u n : ℝ)) ((m ω : ℤ) - j)| ^ η
  have hpoint (ω : Ω) (hω : ω ∈ S.s) :
      (∑ j ∈ (range (m ω)).filter (fun j => H < j),
        |(u (m ω - j) : ℝ)| ^ η * ‖b (k + j)‖ ^ η) ≤
      ∑ j ∈ U, z ω j * (B * r ^ j) := by
    calc
      _ ≤ ∑ j ∈ (range (m ω)).filter (fun j => H < j), z ω j * (B * r ^ j) := by
        apply sum_le_sum
        intro j hj
        have hjm : j < m ω := mem_range.mp (mem_filter.mp hj).1
        dsimp [z]
        rw [zeroExtendedCoefficient_sub _ hjm]
        exact mul_le_mul_of_nonneg_left (hkernel j) (Real.rpow_nonneg (abs_nonneg _) _)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun j hj => mem_filter.mpr
          ⟨mem_range.mpr ((mem_range.mp (mem_filter.mp hj).1).trans_le (hm ω hω)),
            (mem_filter.mp hj).2⟩)
        (fun j _ _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (mul_nonneg hB (pow_nonneg hr0 _)))
  calc
    _ ≤ ∑ ω ∈ S.s, S.w ω * ∑ j ∈ U, z ω j * (B * r ^ j) :=
      sum_le_sum (fun ω hω => mul_le_mul_of_nonneg_left (hpoint ω hω) (S.w_nonneg ω hω))
    _ = ∑ j ∈ U, (∑ ω ∈ S.s, S.w ω * z ω j) * (B * r ^ j) := by
      simp only [mul_sum, sum_mul, mul_assoc]
      rw [sum_comm]
    _ ≤ ∑ j ∈ U, A * (B * r ^ j) := by
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right
        (hmoment j (mem_range.mp (mem_filter.mp hj).1)) (mul_nonneg hB (pow_nonneg hr0 _))
    _ = A * B * ∑ j ∈ U, r ^ j := by simp only [mul_assoc, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_geometric_filtered_le hr0 hr1 K H)
      (mul_nonneg hA hB)

theorem equiv_iteratedTruncationError_eq {q : ℕ}
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ)) {β : ℝ} {v : Fin q → ℝ}
    (hv : E v = β • v) (w : Fin q → ℝ) (u : ℕ → ℤ) (m L H k : ℕ) :
    (E ^ k) (bilateralTruncationError β u v (fun j => (E ^ j) w) m L H) =
      (β ^ k * (bilateralForwardScalar β u m - bilateralForwardCut β u m L)) • v -
      ∑ j ∈ (range m).filter (fun j => H < j), (u (m - j) : ℝ) • (E ^ (k + j)) w := by
  rw [bilateralTruncationError_eq, map_sub, map_smul,
    LambertDigits.Pisot.Geometry.linearEquiv_pow_apply_of_eq_smul E hv, smul_smul,
    mul_comm (bilateralForwardScalar β u m - bilateralForwardCut β u m L), map_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [map_smul, pow_add, LinearEquiv.mul_apply]

theorem equiv_iteratedTruncationError_norm_le {q : ℕ}
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ)) {β : ℝ} (hβ : 0 ≤ β) {v : Fin q → ℝ}
    (hv : E v = β • v) (w : Fin q → ℝ) (u : ℕ → ℤ) (m L H k : ℕ) :
    ‖(E ^ k) (bilateralTruncationError β u v (fun j => (E ^ j) w) m L H)‖ ≤
      β ^ k * |bilateralForwardScalar β u m - bilateralForwardCut β u m L| * ‖v‖ +
      ∑ j ∈ (range m).filter (fun j => H < j), |(u (m - j) : ℝ)| * ‖(E ^ (k + j)) w‖ := by
  rw [equiv_iteratedTruncationError_eq E hv]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ _)]
  · exact (norm_sum_le _ _).trans (by simp only [norm_smul, Real.norm_eq_abs]; rfl)

theorem equiv_iteratedTruncationError_rpow_le {q : ℕ}
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ)) {β η : ℝ}
    (hβ : 0 ≤ β) (hη : 0 < η) (hη1 : η ≤ 1) {v : Fin q → ℝ}
    (hv : E v = β • v) (w : Fin q → ℝ) (u : ℕ → ℤ) (m L H k : ℕ) :
    ‖(E ^ k) (bilateralTruncationError β u v (fun j => (E ^ j) w) m L H)‖ ^ η ≤
      (β ^ k * |bilateralForwardScalar β u m - bilateralForwardCut β u m L|) ^ η * ‖v‖ ^ η +
      ∑ j ∈ (range m).filter (fun j => H < j),
        |(u (m - j) : ℝ)| ^ η * ‖(E ^ (k + j)) w‖ ^ η := by
  have hscalar : 0 ≤ β ^ k * |bilateralForwardScalar β u m - bilateralForwardCut β u m L| := by
    positivity
  have hsum : 0 ≤ ∑ j ∈ (range m).filter (fun j => H < j),
      |(u (m - j) : ℝ)| * ‖(E ^ (k + j)) w‖ := by positivity
  apply (Real.rpow_le_rpow (norm_nonneg _)
    (equiv_iteratedTruncationError_norm_le E hβ hv w u m L H k) hη.le).trans
  apply (Real.rpow_add_le_add_rpow (mul_nonneg hscalar (norm_nonneg _)) hsum hη.le hη1).trans
  rw [Real.mul_rpow hscalar (norm_nonneg _)]
  apply add_le_add le_rfl
  have hh := finite_sum_rpow_le ((range m).filter (fun j => H < j))
    (fun j => |(u (m - j) : ℝ)| * ‖(E ^ (k + j)) w‖)
    (fun j => by positivity) hη hη1
  simpa only [Real.mul_rpow (abs_nonneg _) (norm_nonneg _)] using hh

theorem stable_iterate_rpow_decay {V : Type*} [NormedAddCommGroup V]
    (b : ℕ → V) {η B ρ : ℝ} (hη : 0 ≤ η)
    (hB : 0 ≤ B) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hdecay : ∀ j, ‖b j‖ ≤ B * ρ ^ j) (k j : ℕ) :
    ‖b (k + j)‖ ^ η ≤ B ^ η * (ρ ^ η) ^ j := by
  have hbound : ‖b (k + j)‖ ≤ B * ρ ^ j :=
    (hdecay (k + j)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hρ0 hρ1 (Nat.le_add_left j k)) hB)
  have hh := Real.rpow_le_rpow (norm_nonneg _) hbound hη
  rw [Real.mul_rpow hB (pow_nonneg hρ0 _),
    ← Real.rpow_natCast_mul hρ0 j η, mul_comm (j : ℝ) η,
    Real.rpow_mul_natCast hρ0 η j] at hh
  exact hh

/-- The complete common-cut fractional norm estimate, valid for every
invertible real matrix with the displayed expanding and stable vectors. -/
theorem equiv_commonTruncation_fractional_moment_le {Ω : Type*}
    (S : LambertDigits.Averages.Sample Ω) {q : ℕ}
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ)) {β α η C A B ρ : ℝ} {e : ℕ}
    (hβ : 1 < β) (hη : 0 < η) (hη1 : η ≤ 1)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {v : Fin q → ℝ} (hv : E v = β • v) (w : Fin q → ℝ)
    (u : ℕ → ℤ)
    (hs : HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) α)
    (hbound : ∀ n : ℕ, 0 < n → |(u n : ℝ)| ^ η ≤ C * (n : ℝ) ^ e)
    (m : Ω → ℕ) {K ell k : ℕ} (hm : ∀ ω ∈ S.s, m ω ≤ K)
    (hplus : ∀ j : ℕ, j < K →
      ∑ ω ∈ S.s, S.w ω * |(u (m ω + j + 1) : ℝ)| ^ η ≤ A)
    (hminus : ∀ j : ℕ, j < K →
      ∑ ω ∈ S.s, S.w ω *
        |zeroExtendedCoefficient (fun n => (u n : ℝ)) ((m ω : ℤ) - j)| ^ η ≤ A)
    (hdecay : ∀ j, ‖(E ^ j) w‖ ≤ B * ρ ^ j)
    (hk : k ≤ ell) (hK : 2 * ell ≤ K) (H : ℕ) :
    (∑ ω ∈ S.s, S.w ω *
      ‖(E ^ k) (bilateralTruncationError β u v (fun j => (E ^ j) w)
        (m ω) (ell + H) H)‖ ^ η) ≤
      ‖v‖ ^ η *
        (A * ((β ^ η)⁻¹) ^ (H + 1) / (1 - (β ^ η)⁻¹) +
          ((2 : ℝ) ^ e * C * (β ^ η)⁻¹) *
            natTail (fun j : ℕ => ((j : ℝ) + 1) ^ e * (Real.sqrt ((β ^ η)⁻¹)) ^ j) K) +
      A * B ^ η * ((ρ ^ η) ^ (H + 1) / (1 - ρ ^ η)) := by
  have hρp : ρ ^ η < 1 := Real.rpow_lt_one hρ0.le hρ1 hη
  have hforward := common_forward_fractional_moment_le S hβ hη hη1 hC hA u hs hbound
    m hm hplus hk hK H
  have hbackward := common_backward_fractional_moment_le S u m hη.le hA
    (Real.rpow_nonneg hB η) (Real.rpow_nonneg hρ0.le η) hρp hm hminus
    (fun j => (E ^ j) w) (stable_iterate_rpow_decay (fun j => (E ^ j) w)
      hη.le hB hρ0.le hρ1.le hdecay k) (H := H)
  calc
    _ ≤ ∑ ω ∈ S.s, S.w ω *
        ((β ^ k * |bilateralForwardScalar β u (m ω) - bilateralForwardCut β u (m ω) (ell + H)|) ^ η *
          ‖v‖ ^ η + ∑ j ∈ (range (m ω)).filter (fun j => H < j),
            |(u (m ω - j) : ℝ)| ^ η * ‖(E ^ (k + j)) w‖ ^ η) :=
      sum_le_sum (fun ω hω => mul_le_mul_of_nonneg_left
        (equiv_iteratedTruncationError_rpow_le E (by linarith) hη hη1 hv w u
          (m ω) (ell + H) H k) (S.w_nonneg ω hω))
    _ = ‖v‖ ^ η *
        (∑ ω ∈ S.s, S.w ω * (β ^ k *
          |bilateralForwardScalar β u (m ω) - bilateralForwardCut β u (m ω) (ell + H)|) ^ η) +
        ∑ ω ∈ S.s, S.w ω * ∑ j ∈ (range (m ω)).filter (fun j => H < j),
          |(u (m ω - j) : ℝ)| ^ η * ‖(E ^ (k + j)) w‖ ^ η := by
      simp only [mul_add, sum_add_distrib, mul_sum]
      congr 1
      apply sum_congr rfl
      intro ω _
      ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left hforward (Real.rpow_nonneg (norm_nonneg _) η)) hbackward

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.equiv_commonTruncation_fractional_moment_le
