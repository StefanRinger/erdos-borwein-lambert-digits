import LambertDigits.Pisot.Transfer.GeometricTruncation

/-! # Expected tails of the common bilateral point -/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

theorem bilateralForwardScalar_sub_cut {β α : ℝ} (hβ : β ≠ 0)
    (u : ℕ → ℤ)
    (hs : HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) α) (m L : ℕ) :
    bilateralForwardScalar β u m - bilateralForwardCut β u m L =
      natTail (fun j : ℕ => (u (m + j + 1) : ℝ) / β ^ (j + 1)) L := by
  have hsum := summable_bilateralForwardScalar_of_hasSum hβ u hs m
  rw [natTail_eq_shift hsum]
  exact (eq_sub_of_add_eq' (hsum.sum_add_tsum_nat_add L)).symm

theorem abs_natTail_le {f : ℕ → ℝ} (hf : Summable f) (L : ℕ) :
    |natTail f L| ≤ natTail (fun j => |f j|) L := by
  have h := norm_tsum_le_tsum_norm (summable_natTail_terms hf L).norm
  simpa only [natTail, Real.norm_eq_abs, apply_ite abs, abs_zero] using h

/-- Finite-source Fubini for an absolute scalar tail, retaining the exact
weights of the original sample. -/
theorem weighted_abs_natTail_le {Ω : Type*} (S : LambertDigits.Averages.Sample Ω)
    (f : Ω → ℕ → ℝ) (hf : ∀ ω ∈ S.s, Summable (f ω)) (L : ℕ) :
    ∑ ω ∈ S.s, S.w ω * |natTail (f ω) L| ≤
      natTail (fun j => ∑ ω ∈ S.s, S.w ω * |f ω j|) L := by
  calc
    _ ≤ ∑ ω ∈ S.s, S.w ω * natTail (fun j => |f ω j|) L :=
      sum_le_sum (fun ω hω => mul_le_mul_of_nonneg_left
        (abs_natTail_le (hf ω hω) L) (S.w_nonneg ω hω))
    _ = ∑ ω ∈ S.s, ∑' j : ℕ, S.w ω * (if L ≤ j then |f ω j| else 0) := by
      apply sum_congr rfl
      intro ω _
      exact (tsum_mul_left).symm
    _ = ∑' j : ℕ, ∑ ω ∈ S.s, S.w ω * (if L ≤ j then |f ω j| else 0) := by
      apply (Summable.tsum_finsetSum _).symm
      intro ω hω
      have hnorm : Summable (fun j => |f ω j|) := by
        simpa only [Real.norm_eq_abs] using (hf ω hω).norm
      exact (summable_natTail_terms hnorm L).mul_left (S.w ω)
    _ = _ := by
      apply tsum_congr
      intro j
      by_cases hj : L ≤ j <;> simp [hj]

theorem amplified_near_geometric_le {β A : ℝ} (hβ : 1 < β) (hA : 0 ≤ A)
    {k ell : ℕ} (hk : k ≤ ell) (H : ℕ) :
    β ^ k * (A * β⁻¹ * ((β⁻¹) ^ (ell + H) / (1 - β⁻¹))) ≤
      A * (β⁻¹) ^ (H + 1) / (1 - β⁻¹) := by
  have hβ0 : 0 < β := by linarith
  have hr1 : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hgeom : β ^ k * (β⁻¹) ^ (ell + H + 1) ≤ (β⁻¹) ^ (H + 1) := by
    calc
      _ ≤ β ^ ell * (β⁻¹) ^ (ell + H + 1) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hβ.le hk) (by positivity)
      _ = _ := by
        rw [show ell + H + 1 = ell + (H + 1) by omega, pow_add, ← mul_assoc,
          inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hβ0.ne'), one_mul]
  calc
    _ = A * (β ^ k * (β⁻¹) ^ (ell + H + 1)) / (1 - β⁻¹) := by
      rw [pow_succ]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgeom hA) (by linarith)

/-- The expanding part of the common truncation. The only tail outside the
source moment window is bounded by a fixed summable square-root kernel. -/
theorem common_forward_moment_le {Ω : Type*} (S : LambertDigits.Averages.Sample Ω)
    {β α C A : ℝ} (hβ : 1 < β) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (u : ℕ → ℤ)
    (hs : HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) α)
    (hbound : ∀ n : ℕ, 1 ≤ n → |(u n : ℝ)| ≤ C * n)
    (m : Ω → ℕ) {K ell k : ℕ} (hm : ∀ ω ∈ S.s, m ω ≤ K)
    (hmoment : ∀ j : ℕ, j < K →
      ∑ ω ∈ S.s, S.w ω * |(u (m ω + j + 1) : ℝ)| ≤ A)
    (hk : k ≤ ell) (hK : 2 * ell ≤ K) (H : ℕ) :
    ∑ ω ∈ S.s, S.w ω *
      (β ^ k * |bilateralForwardScalar β u (m ω) - bilateralForwardCut β u (m ω) (ell + H)|) ≤
      A * (β⁻¹) ^ (H + 1) / (1 - β⁻¹) +
      (2 * C * β⁻¹) * natTail (fun j : ℕ => ((j : ℝ) + 1) * (Real.sqrt (β⁻¹)) ^ j) K := by
  have hβ0 : 0 < β := by linarith
  have hr0 : 0 < β⁻¹ := inv_pos.mpr hβ0
  have hr1 : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hrnorm : ‖β⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hr0]
    exact hr1
  let F : Ω → ℕ → ℝ := fun ω j => (u (m ω + j + 1) : ℝ) / β ^ (j + 1)
  let G : ℕ → ℝ := fun j => ∑ ω ∈ S.s, S.w ω * |F ω j|
  have hF (ω : Ω) : Summable (F ω) :=
    summable_bilateralForwardScalar_of_hasSum hβ0.ne' u hs (m ω)
  have hG : Summable G := by
    apply summable_sum
    intro ω _
    simpa only [Real.norm_eq_abs] using (hF ω).norm.mul_left (S.w ω)
  have hGform (j : ℕ) : G j =
      (∑ ω ∈ S.s, S.w ω * |(u (m ω + j + 1) : ℝ)|) * (β⁻¹) ^ (j + 1) := by
    unfold G
    rw [sum_mul]
    apply sum_congr rfl
    intro ω _
    change S.w ω * |(u (m ω + j + 1) : ℝ) / β ^ (j + 1)| =
      (S.w ω * |(u (m ω + j + 1) : ℝ)|) * (β⁻¹) ^ (j + 1)
    rw [abs_div, abs_of_pos (pow_pos hβ0 _), div_eq_mul_inv, inv_pow]
    ring
  have hnear (j : ℕ) (hj : j < K) : G j ≤ (A * β⁻¹) * (β⁻¹) ^ j := by
    rw [hGform]
    calc
      _ ≤ A * (β⁻¹) ^ (j + 1) :=
        mul_le_mul_of_nonneg_right (hmoment j hj) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  have hfar (j : ℕ) (hj : K ≤ j) :
      G j ≤ (2 * C * β⁻¹) * (((j : ℝ) + 1) * (β⁻¹) ^ j) := by
    have hMj : (∑ ω ∈ S.s, S.w ω * |(u (m ω + j + 1) : ℝ)|) ≤ 2 * C * ((j : ℝ) + 1) := by
      calc
        _ ≤ ∑ ω ∈ S.s, S.w ω * (2 * C * ((j : ℝ) + 1)) := by
          apply sum_le_sum
          intro ω hω
          apply mul_le_mul_of_nonneg_left _ (S.w_nonneg ω hω)
          calc
            _ ≤ C * (m ω + j + 1 : ℕ) := hbound _ (by omega)
            _ ≤ _ := by
              have hmj : (m ω : ℝ) ≤ j := by exact_mod_cast (hm ω hω).trans hj
              push_cast
              nlinarith
        _ = _ := by rw [← sum_mul, S.sum_w, one_mul]
    rw [hGform]
    calc
      _ ≤ (2 * C * ((j : ℝ) + 1)) * (β⁻¹) ^ (j + 1) :=
        mul_le_mul_of_nonneg_right hMj (by positivity)
      _ = _ := by rw [pow_succ]; ring
  have htail := natTail_near_far_le hG
    ((summable_linear_geometric hrnorm).mul_left (2 * C * β⁻¹)) hrnorm hr0.le
    (mul_nonneg hA hr0.le) (fun j => by positivity) hnear hfar (L := ell + H)
  rw [natTail_mul_left] at htail
  have habs := weighted_abs_natTail_le S F (fun ω _ => hF ω) (ell + H)
  have hstart : (∑ ω ∈ S.s, S.w ω *
      (β ^ k * |bilateralForwardScalar β u (m ω) - bilateralForwardCut β u (m ω) (ell + H)|)) ≤
      β ^ k * natTail G (ell + H) := by
    calc
      _ = β ^ k * ∑ ω ∈ S.s, S.w ω * |natTail (F ω) (ell + H)| := by
        rw [mul_sum]
        apply sum_congr rfl
        intro ω _
        rw [bilateralForwardScalar_sub_cut hβ0.ne' u hs]
        dsimp [F]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left habs (pow_nonneg hβ0.le _)
  apply hstart.trans
  calc
    _ ≤ β ^ k * ((A * β⁻¹) * ((β⁻¹) ^ (ell + H) / (1 - β⁻¹)) +
        (2 * C * β⁻¹) * natTail (fun j : ℕ => ((j : ℝ) + 1) * (β⁻¹) ^ j) K) :=
      mul_le_mul_of_nonneg_left htail (pow_nonneg hβ0.le _)
    _ = β ^ k * ((A * β⁻¹) * ((β⁻¹) ^ (ell + H) / (1 - β⁻¹))) +
        (2 * C * β⁻¹) * (β ^ k * natTail (fun j : ℕ => ((j : ℝ) + 1) * (β⁻¹) ^ j) K) := by ring
    _ ≤ _ := add_le_add (amplified_near_geometric_le hβ hA hk H)
      (mul_le_mul_of_nonneg_left (by
        simpa only [inv_inv] using amplified_linear_tail_le hr0 hr1
          ((Nat.mul_le_mul_left 2 hk).trans hK)) (by positivity))

#print axioms common_forward_moment_le

end LambertDigits.Pisot.Transfer
