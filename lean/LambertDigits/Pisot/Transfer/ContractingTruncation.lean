import LambertDigits.Pisot.Transfer.TruncationMoments

/-! # The contracting half of the common bilateral error -/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

theorem sum_geometric_filtered_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (K H : ℕ) :
    (∑ j ∈ (range K).filter (fun j => H < j), ρ ^ j) ≤ ρ ^ (H + 1) / (1 - ρ) := by
  have hnorm : ‖ρ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hρ0]; exact hρ1
  have hs := summable_natTail_terms (summable_geometric_of_norm_lt_one hnorm) (H + 1)
  have hle := hs.sum_le_tsum (range K) (fun j _ => by split_ifs <;> positivity)
  rw [← natTail_geometric hnorm (H + 1)]
  simpa only [sum_filter, Nat.succ_le_iff, natTail] using hle

/-- The stable moment uses signed zero-extended coefficients. All nonzero
backward terms lie in the same finite moment window. -/
theorem common_backward_moment_le {Ω : Type*} {V : Type*}
    [NormedAddCommGroup V] (S : LambertDigits.Averages.Sample Ω)
    (u : ℕ → ℤ) (m : Ω → ℕ) {K H k : ℕ} {A B ρ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hm : ∀ ω ∈ S.s, m ω ≤ K)
    (hmoment : ∀ j : ℕ, j < K →
      ∑ ω ∈ S.s, S.w ω *
        |zeroExtendedCoefficient (fun n => (u n : ℝ)) ((m ω : ℤ) - j)| ≤ A)
    (b : ℕ → V) (hkernel : ∀ j, ‖b (k + j)‖ ≤ B * ρ ^ j) :
    (∑ ω ∈ S.s, S.w ω *
      ∑ j ∈ (range (m ω)).filter (fun j => H < j), |(u (m ω - j) : ℝ)| * ‖b (k + j)‖) ≤
      A * B * (ρ ^ (H + 1) / (1 - ρ)) := by
  let U := (range K).filter (fun j => H < j)
  let z : Ω → ℕ → ℝ := fun ω j =>
    |zeroExtendedCoefficient (fun n => (u n : ℝ)) ((m ω : ℤ) - j)|
  have hpoint (ω : Ω) (hω : ω ∈ S.s) :
      (∑ j ∈ (range (m ω)).filter (fun j => H < j), |(u (m ω - j) : ℝ)| * ‖b (k + j)‖) ≤
      ∑ j ∈ U, z ω j * (B * ρ ^ j) := by
    calc
      _ ≤ ∑ j ∈ (range (m ω)).filter (fun j => H < j), z ω j * (B * ρ ^ j) := by
        apply sum_le_sum
        intro j hj
        have hjm : j < m ω := mem_range.mp (mem_filter.mp hj).1
        dsimp [z]
        rw [zeroExtendedCoefficient_sub _ hjm]
        exact mul_le_mul_of_nonneg_left (hkernel j) (abs_nonneg _)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun j hj => mem_filter.mpr
          ⟨mem_range.mpr ((mem_range.mp (mem_filter.mp hj).1).trans_le (hm ω hω)),
            (mem_filter.mp hj).2⟩)
        (fun j _ _ => mul_nonneg (abs_nonneg _) (mul_nonneg hB (pow_nonneg hρ0 _)))
  calc
    _ ≤ ∑ ω ∈ S.s, S.w ω * ∑ j ∈ U, z ω j * (B * ρ ^ j) :=
      sum_le_sum (fun ω hω => mul_le_mul_of_nonneg_left (hpoint ω hω) (S.w_nonneg ω hω))
    _ = ∑ j ∈ U, (∑ ω ∈ S.s, S.w ω * z ω j) * (B * ρ ^ j) := by
      simp only [mul_sum, sum_mul, mul_assoc]
      rw [sum_comm]
    _ ≤ ∑ j ∈ U, A * (B * ρ ^ j) := by
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right
        (hmoment j (mem_range.mp (mem_filter.mp hj).1)) (mul_nonneg hB (pow_nonneg hρ0 _))
    _ = A * B * ∑ j ∈ U, ρ ^ j := by simp only [mul_assoc, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_geometric_filtered_le hρ0 hρ1 K H)
      (mul_nonneg hA hB)

theorem pisot_stable_iterate_decay {β B ρ : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (hB : 0 ≤ B) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hdecay : ∀ j, ‖LambertDigits.Pisot.Geometry.pisotStableSums hβ j‖ ≤ B * ρ ^ j) (k j : ℕ) :
    ‖LambertDigits.Pisot.Geometry.pisotStableSums hβ (k + j)‖ ≤ B * ρ ^ j := by
  exact (hdecay (k + j)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hρ0 hρ1 (Nat.le_add_left j k)) hB)

/-- Actual matrix iterates of the one common difference, measured on any
finite arithmetic source with its original coefficient moments. -/
theorem pisot_commonTruncation_moment_le {Ω : Type*} (S : LambertDigits.Averages.Sample Ω)
    {β α C A B ρ : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (u : ℕ → ℤ)
    (hs : HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) α)
    (hbound : ∀ n : ℕ, 1 ≤ n → |(u n : ℝ)| ≤ C * n)
    (m : Ω → ℕ) {K ell k : ℕ} (hm : ∀ ω ∈ S.s, m ω ≤ K)
    (hplus : ∀ j : ℕ, j < K →
      ∑ ω ∈ S.s, S.w ω * |(u (m ω + j + 1) : ℝ)| ≤ A)
    (hminus : ∀ j : ℕ, j < K →
      ∑ ω ∈ S.s, S.w ω *
        |zeroExtendedCoefficient (fun n => (u n : ℝ)) ((m ω : ℤ) - j)| ≤ A)
    (hdecay : ∀ j, ‖LambertDigits.Pisot.Geometry.pisotStableSums hβ j‖ ≤ B * ρ ^ j)
    (hk : k ≤ ell) (hK : 2 * ell ≤ K) (H : ℕ) :
    (∑ ω ∈ S.s, S.w ω *
      ‖(pisotRealEquiv hβ ^ k) (bilateralTruncationError β u
        (LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β) (LambertDigits.Pisot.Geometry.pisotStableSums hβ)
        (m ω) (ell + H) H)‖) ≤
      ‖LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β‖ *
        (A * (β⁻¹) ^ (H + 1) / (1 - β⁻¹) +
        (2 * C * β⁻¹) * natTail (fun j : ℕ => ((j : ℝ) + 1) * (Real.sqrt (β⁻¹)) ^ j) K) +
      A * B * (ρ ^ (H + 1) / (1 - ρ)) := by
  have hforward := common_forward_moment_le S hβ.1 hC hA u hs hbound m hm hplus hk hK H
  have hbackward := common_backward_moment_le S u m hA hB hρ0 hρ1 hm hminus
    (LambertDigits.Pisot.Geometry.pisotStableSums hβ) (pisot_stable_iterate_decay hβ hB hρ0 hρ1.le hdecay k)
    (H := H)
  calc
    _ ≤ ∑ ω ∈ S.s, S.w ω *
        (β ^ k * |bilateralForwardScalar β u (m ω) - bilateralForwardCut β u (m ω) (ell + H)| *
          ‖LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β‖ +
          ∑ j ∈ (range (m ω)).filter (fun j => H < j),
            |(u (m ω - j) : ℝ)| * ‖LambertDigits.Pisot.Geometry.pisotStableSums hβ (k + j)‖) :=
      sum_le_sum (fun ω hω => mul_le_mul_of_nonneg_left
        (pisot_iteratedTruncationError_norm_le hβ u (m ω) (ell + H) H k) (S.w_nonneg ω hω))
    _ = ‖LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β‖ *
        (∑ ω ∈ S.s, S.w ω * (β ^ k *
          |bilateralForwardScalar β u (m ω) - bilateralForwardCut β u (m ω) (ell + H)|)) +
        ∑ ω ∈ S.s, S.w ω * ∑ j ∈ (range (m ω)).filter (fun j => H < j),
          |(u (m ω - j) : ℝ)| * ‖LambertDigits.Pisot.Geometry.pisotStableSums hβ (k + j)‖ := by
      simp only [mul_add, sum_add_distrib, mul_sum]
      congr 1
      apply sum_congr rfl
      intro ω _
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hforward (norm_nonneg _)) hbackward

theorem coordinateL1_le_dim_norm {q : ℕ} (x : Fin q → ℝ) :
    (∑ i : Fin q, |x i|) ≤ (q : ℝ) * ‖x‖ := by
  calc
    _ ≤ ∑ i : Fin q, ‖x‖ := sum_le_sum (fun i _ => by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i)
    _ = _ := by simp

#print axioms common_backward_moment_le
#print axioms pisot_commonTruncation_moment_le

end LambertDigits.Pisot.Transfer
